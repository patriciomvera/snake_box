import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s37069 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 8191075029336124031002) (lf 90117)) (node (lf 123705863905425) (lf 139646433280011) (lf 123705863905425) (lf 123705863905425)) (node (lf 13624713411) (lf 100063611781174) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214430625952) (lf 1103492969312894996) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 221195) (lf 1143997876691730443) (lf 7305676355290286866468) (lf 221195)) (node (lf 828759099600830600) (lf 963853889986805784) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058124478226456714) (lf 8265105220901695832128) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1712305) (lf 828743704423596040) (lf 1712305) (lf 1712305))) (node (node (lf 12013707411) (lf 1053942377423388726) (lf 13289062470) (lf 12013707411)) (node (lf 1450157) (lf 7822338316140471222316) (lf 1450157) (lf 1450157)) (node (lf 1008921229322190992) (lf 8043735291414593568844) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105569) (lf 82472767504396) (lf 2105569) (lf 2105569))) (node (node (lf 88520954912905) (lf 963886877550231636) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639129) (lf 981883680853655604) (lf 12416639129) (lf 12416639129)) (node (lf 990912328639266970) (lf 117655798054998) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391797) (lf 7305649324896429572116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597575) (lf 3473779) (lf 12349292570) (lf 1597575)) (node (lf 12013838499) (lf 8633850929201975492632) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 963870382527004726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219142) (lf 1103490771363348516) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046280383705464964) (lf 1053936877918584839) (lf 909828290939273254) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 1143997876692353048) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 1053947873035321408) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 7305631303900850290696) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190675) (lf 981890277923356683) (lf 130854635290686) (lf 99516071190675)) (node (lf 1499315) (lf 9371900847131911159852) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 9371927886321861476428) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 6272631652368769122316) (lf 3227913) (lf 3227913))) (node (node (lf 2214813717) (lf 1008923973335646294) (lf 2214813717) (lf 2214813717)) (node (lf 35738356211743) (lf 8265096207105371308084) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701903) (lf 1144034160576069722) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506497) (lf 107762072190996) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3441023) (lf 8191093047033168429088) (lf 2483200005)) (node (lf 12148056227) (lf 8264961083723387158552) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 100063612010550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207784521898) (lf 2007224) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1695903) (lf 954862082686615563) (lf 96768432144426) (lf 1695903)) (node (lf 3288719399) (lf 7084369473998944649260) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1008922871206674504) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 93467615510536) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 116557292929096) (lf 130855843250256) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 1008900882584829996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 8634040113371674230868) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 936849886958714892) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 1053962166686400523) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 8634058110177997701172) (lf 12819292335) (lf 12819292335)) (node (lf 122610245099727) (lf 139646433280100) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162443) (lf 6272631657866327261206) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122439) (lf 810731505138958360) (lf 1071957877122252832) (lf 1122439)) (node (lf 819750800901554310) (lf 83569595187224) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 1144019866924679232) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538181550126) (lf 16443490398) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456909) (lf 1053941278180196404) (lf 107763951239216) (lf 11879456909)) (node (lf 16040583343) (lf 8043645201829859950636) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125297862) (lf 119854821228616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1720444884563640382) (lf 108860778528776) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7896026205551422750854) (lf 9329115208) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 8633895980591412068404) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 1053958868151615572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326245) (lf 7453178241490100633620) (lf 3326245) (lf 3326245))) (node (node (lf 4362346527) (lf 123154631426144) (lf 4362346527) (lf 4362346527)) (node (lf 106115691323553) (lf 9371999930721760002100) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818464) (lf 16442785800) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490135) (lf 7305793441184017317910) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3441003) (lf 7305658335394219212826) (lf 155659)) (node (lf 1008894837821472912) (lf 1144042956669141003) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161600707) (lf 918834386253217846) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 1103512760522489876) (lf 6913024067) (lf 6913024067))) (node (node (lf 1269899) (lf 94567060275244) (lf 12349374500) (lf 1269899)) (node (lf 10994736874783047434250) (lf 981868288362102808) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535388921925) (lf 963875881427320896) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 7305586267904576503816) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 100063611633675) (lf 13557497930) (lf 12013756563)) (node (lf 12953460881) (lf 918828888695078956) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 954875279242330188) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 7305604284502109274124) (lf 3187075) (lf 3187075))) (node (node (lf 720660063086346376) (lf 1008922874092453972) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526425) (lf 98964100153396) (lf 12953526425) (lf 12953526425)) (node (lf 14832853197) (lf 1144031961552830550) (lf 14832853197) (lf 14832853197)) (node (lf 3522869) (lf 6494019607249497178132) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3408249) (lf 7674737332057157451802) (lf 1335443)) (node (lf 15235080355) (lf 7084360455804573614104) (lf 15235080355) (lf 15235080355)) (node (lf 116561924366530) (lf 8265123229802647207990) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449960523) (lf 1103478676869480486) (lf 7449960523) (lf 7449960523))) (node (node (lf 81605370723245044590002182) (lf 94566053412875) (lf 7305766428382346068006) (lf 81605370723245044590002182)) (node (lf 3288702989) (lf 6715425585324827770924) (lf 3288702989) (lf 3288702989)) (node (lf 114912724033677) (lf 105561170165824) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 6272631650169745866760) (lf 2007253) (lf 2007253))) (node (node (lf 117108257235077) (lf 105562445217856) (lf 111063828348996) (lf 117108257235077)) (node (lf 1466515) (lf 963864885103083564) (lf 1466515) (lf 1466515)) (node (lf 1531270608053633044) (lf 9371954907919625748556) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 8191102043237306908684) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888104259596) (lf 117657073123414) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 11732417495893667069982) (lf 954862085102796852) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825364451407) (lf 9371999951612480929882) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178821) (lf 111060607123476) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 100064618266635) (lf 7305676353091263610912) (lf 11074084997)) (node (lf 12148056197) (lf 864774696171208728) (lf 12148056197) (lf 12148056197)) (node (lf 963883583311200390) (lf 1144014369366786102) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 876589) (lf 16443228222) (lf 876589) (lf 876589))) (node (node (lf 1140957193) (lf 981883680853491723) (lf 7674728333653995716650) (lf 1140957193)) (node (lf 4228243499) (lf 7896026213243641315372) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 116556286296136) (lf 7449731143) (lf 7449731143)) (node (lf 139654554370230) (lf 96766150443016) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 84023517546408279848181766) (lf 117657073008712) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 30239992635415) (lf 94566053871660) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 8634058127770183745620) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195163) (lf 104463000387596) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 1144034160575987719) (lf 10805829787) (lf 10805829787)) (node (lf 17114325151) (lf 1008905279423381556) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 128650914381926) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440973) (lf 7305658333195195957270) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122313) (lf 954846692946640920) (lf 7674728328156437577760) (lf 1122313)) (node (lf 1368229) (lf 918817893578801176) (lf 1368229) (lf 1368229)) (node (lf 99740291233316286277107722) (lf 918839883811356736) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 17114718415) (lf 5903588682303826657288) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940553) (lf 1144013270459334708) (lf 114361021104176) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 8633941012189639344172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 1053965465221333064) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310388959) (lf 122054918258696) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143619768329) (lf 954875280248963148) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 7527136372163099492404) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 1144030862041350228) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 6125039689778361270292) (lf 3260711) (lf 3260711))) (node (node (lf 4362346521) (lf 9328967780) (lf 4362346521) (lf 4362346521)) (node (lf 869299194036617376) (lf 7822284278442500816950) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025212113) (lf 1103490769752735756) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490139) (lf 108861718052886) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244399) (lf 828755800259641370) (lf 77978150488493595035746308)) (node (lf 1008911880453030032) (lf 7084324427007554584600) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8338874188302428700867) (lf 9371864823832450269238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128658095751330) (lf 1103489671583268896) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 5167751181) (lf 954857684640038919) (lf 107763145932836) (lf 5167751181)) (node (lf 129204227498147) (lf 1008889886126374936) (lf 129204227498147) (lf 129204227498147)) (node (lf 5167996941) (lf 8634058116775067467840) (lf 5167996941) (lf 5167996941)) (node (lf 1666396739890462770) (lf 6125012661583527231496) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3556941843) (lf 918839886160166976) (lf 15973417070) (lf 3556941843)) (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 963882477154910284) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 8191048000041778364428) (lf 3293443) (lf 3293443))) (node (node (lf 828750302635262088) (lf 116557293076564) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12013887643) (lf 8043699249423435006004) (lf 12013887643) (lf 12013887643)) (node (lf 1008927827197329612) (lf 1008926170010091610) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211583) (lf 96766955749396) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1089541) (lf 3506553) (lf 114359544709146) (lf 1089541)) (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 116561924366468) (lf 981884782378696758) (lf 116561924366468) (lf 116561924366468)) (node (lf 13355938164155175485482) (lf 1103492970520854566) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433745) (lf 819754097288069172) (lf 107763280150566) (lf 1433745)) (node (lf 95119232770189) (lf 7822230229749414133804) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 963882476215304264) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 7674584199774221926408) (lf 8121147495) (lf 8121147495))) (node (node (lf 954846693886673028) (lf 1053947875249963072) (lf 111063962566726) (lf 954846693886673028)) (node (lf 169328347856916) (lf 8265123224305089069100) (lf 169328347856916) (lf 169328347856916)) (node (lf 1098999269653364884) (lf 1144026463994675276) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211535) (lf 93467883945996) (lf 3211535) (lf 3211535))) (node (node (lf 156132798791692) (lf 117657073139798) (lf 156132798791692) (lf 156132798791692)) (node (lf 12953575599) (lf 963869283015376948) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195735) (lf 123153356193888) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227975) (lf 6272586621870053474326) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 119855827861515) (lf 7305703374689027883040) (lf 11074183301)) (node (lf 30239724199971) (lf 864774698050256920) (lf 30239724199971) (lf 30239724199971)) (node (lf 963883583311200390) (lf 918839882200711232) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639368545190641708) (lf 1103512763743715396) (lf 1639368545190641708) (lf 1639368545190641708))) (node (node (lf 2214731785) (lf 1008905281906409524) (lf 122057199960106) (lf 2214731785)) (node (lf 11879702699) (lf 819749697026965548) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 117654455763016) (lf 14966989007) (lf 14966989007)) (node (lf 3080313) (lf 12349145096) (lf 3080313) (lf 3080313))) (node (node (lf 118208171548823) (lf 9060515912) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512784544503578662) (lf 1053936878858616876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116066455) (lf 1008922871609426004) (lf 135804116066455) (lf 135804116066455)) (node (lf 3440925) (lf 122055186694156) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 123152013983755) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 98962892423220) (lf 1581121) (lf 1581121)) (node (lf 8265145767599913156766) (lf 1103469878763061256) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375445) (lf 7305703369191469744150) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205138888510980100) (lf 1008889888475185176) (lf 108862389141536) (lf 9740205138888510980100)) (node (lf 1450149) (lf 954846690597830680) (lf 1450149) (lf 1450149)) (node (lf 120410282221763) (lf 8043735284817523802176) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144045712696787118) (lf 828739306377019400) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7674638256168252833928) (lf 963870384875814966) (lf 12752191550) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 954857684640268332) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 128649974808648) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153061708850118878) (lf 7305577262904345001996) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1261025489527685128) (lf 1008918473160097803) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076626847213796245654) (lf 8265006135112823734324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 981902374564741206) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195179) (lf 7231844334202947633172) (lf 3195179) (lf 3195179))) (node (node (lf 6510092321) (lf 8053882891) (lf 6510092321) (lf 6510092321)) (node (lf 1153027619828400288) (lf 8633941017687197483062) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345490593) (lf 1103469879568367636) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375457) (lf 130851950936086) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 7453277323980437848090) (lf 1335429)) (node (lf 2886000675) (lf 7895981166252251250712) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 8634031089679745056822) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365607) (lf 16442982432) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112711552868493) (lf 94564711235591) (lf 122056797306916) (lf 112711552868493)) (node (lf 15771984035) (lf 9371954879332323426328) (lf 15771984035) (lf 15771984035)) (node (lf 12248998395249496195084) (lf 8634085138372831739968) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007219) (lf 84671522357256) (lf 2007219) (lf 2007219))) (node (node (lf 46732801155093) (lf 963875882433953856) (lf 7674737351848366751806) (lf 46732801155093)) (node (lf 12282405043) (lf 954857685714108460) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 9371909871923351961676) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 7453205258689818394636) (lf 3547567) (lf 3547567))) (node (node (lf 10671579283) (lf 1053958870366240852) (lf 10671579283) (lf 10671579283)) (node (lf 11946770586) (lf 8633995059783214399540) (lf 11946770586) (lf 11946770586)) (node (lf 69825498701915) (lf 9371954915616207143002) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 1071957876316946452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 828752502127362080) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 810731503863889944) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47834058006599) (lf 1008906380142968886) (lf 47834058006599) (lf 47834058006599)) (node (lf 129207851638955) (lf 1103492971191943216) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302663) (lf 98965375221812) (lf 114360350015526) (lf 1302663)) (node (lf 95119165653132) (lf 810742497637990444) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436465227) (lf 112157031759944) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 7674593206973476683784) (lf 8523800663) (lf 8523800663))) (node (node (lf 954862087250813060) (lf 1144019867529101376) (lf 130855172161606) (lf 954862087250813060)) (node (lf 99517816152213) (lf 9371927868729675431980) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 9371999943915899535436) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 96766418878476) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 1144031962157006934) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 9371909858729212428340) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202833862871) (lf 1053965466160939104) (lf 140202833862871) (lf 140202833862871)) (node (lf 3408201) (lf 8781343815899115896854) (lf 3408201) (lf 3408201)))) (node (node (node (lf 73735) (lf 128651921014795) (lf 909828290536620064) (lf 73735)) (node (lf 10847144907794593103878) (lf 918817891968155672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 105559827742784) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833839) (lf 1103512763877933126) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436088337) (lf 98965375451188) (lf 999900284157935664) (lf 5436088337)) (node (lf 12819226795) (lf 864785691287486508) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 1144031961552699464) (lf 16040714443) (lf 16040714443)) (node (lf 17181868252) (lf 8191210127429340741640) (lf 17181868252) (lf 17181868252))) (node (node (lf 6715326495144419672198) (lf 6845693963) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 819754093060210740) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 116555078467668) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178789) (lf 82473304375316) (lf 3178789) (lf 3178789))) (node (node (lf 14966579351) (lf 1053965467167572064) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 1053941275965571124) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9371950412022486253726) (lf 1103489669972656136) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3539285) (lf 936849887629803542) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10268844169) (lf 1053925884748972056) (lf 122056528871456) (lf 10268844169)) (node (lf 12416589961) (lf 9371900836136794882072) (lf 12416589961) (lf 12416589961)) (node (lf 129206509461699) (lf 8634031095177303195712) (lf 129206509461699) (lf 129206509461699)) (node (lf 17248936145) (lf 76974940848136) (lf 17248936145) (lf 17248936145))) (node (node (lf 3422740499) (lf 100064887078966) (lf 13154844740) (lf 3422740499)) (node (lf 1450159) (lf 94564711465004) (lf 1450159) (lf 1450159)) (node (lf 15101206733) (lf 139646433280072) (lf 15101206733) (lf 15101206733)) (node (lf 1148553160883421374) (lf 6051207673089068548108) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715094462613) (lf 112157031759883) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 9371810779537410097204) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 8634085150467459645526) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244337) (lf 87970862596116) (lf 3244337) (lf 3244337))) (node (node (lf 106113677910169) (lf 128649974824971) (lf 106113677910169) (lf 106113677910169)) (node (lf 5033746499) (lf 963870381587365942) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714698912) (lf 134702523645972) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3514795) (lf 7305631313796454940698) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 7305649328194964455450) (lf 155653)) (node (lf 123708011454617) (lf 128651921129578) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161584323) (lf 7822338321638029361206) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1103496267847827476) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 810742494416699403) (lf 7453250307880231714852) (lf 352267)) (node (lf 1400875) (lf 963853891194765336) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 963875880085143616) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17248690353) (lf 7231790284410349322248) (lf 17248690353) (lf 17248690353))) (node (node (lf 14161191059) (lf 1053942375476805643) (lf 999907981276201030) (lf 14161191059)) (node (lf 106114751766673) (lf 7896125292435443646508) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 8265096220299510841420) (lf 1728595) (lf 1728595)) (node (lf 2105537) (lf 6125012663782550487052) (lf 2105537) (lf 2105537))) (node (node (lf 101715631349909) (lf 981901273039798283) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 1008905279020531764) (lf 12953526453) (lf 12953526453)) (node (lf 999919527894007962) (lf 1144031961552814166) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424565) (lf 8191093040436098662420) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3506547) (lf 104463939911706) (lf 1204363)) (node (lf 15235063971) (lf 774702706844860440) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 963870382661222454) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 1103492970386636836) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 918828891648401546) (lf 1053936877918584843) (lf 936849888703545382) (lf 918828891648401546)) (node (lf 24741897609229) (lf 1053925883742339096) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 105561170149440) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 7674566185375712411656) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235091) (lf 1008911876090232843) (lf 108864805060676) (lf 117108257235091)) (node (lf 12282388643) (lf 8043744281021662281772) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647172) (lf 1008918473428697164) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260681) (lf 828752500785184780) (lf 3260681) (lf 3260681))) (node (node (lf 2214813709) (lf 117654455762951) (lf 2214813709) (lf 2214813709)) (node (lf 69823350956087) (lf 954862083760619572) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701855) (lf 119854821326938) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522881) (lf 8191237155624174780436) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 7231871362397781671968) (lf 4630683653)) (node (lf 99517413499043) (lf 819738701776470040) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 1144014369366769718) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071985919098699946) (lf 1103489673596534846) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695919) (lf 954862086377865268) (lf 882806693443436586) (lf 1695919)) (node (lf 4228259887) (lf 819749695013699628) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 116554944118856) (lf 6375989323) (lf 6375989323)) (node (lf 17114783959) (lf 7231916385199915925512) (lf 17114783959) (lf 17114783959))) (node (node (lf 47832446984211) (lf 116553870278667) (lf 130856782774366) (lf 47832446984211)) (node (lf 1098977826827436180) (lf 9371954890327439704108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12618104422856248672326) (lf 963886876543598676) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326231) (lf 12349177868) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 119855828107354) (lf 4228112407) (lf 4228112407)) (node (lf 12819292319) (lf 981883682867068980) (lf 12819292319) (lf 12819292319)) (node (lf 140202699612375) (lf 128650914381924) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195211) (lf 6493992586751244533782) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 819738704125280280) (lf 7305766425083811184672) (lf 1237127)) (node (lf 11879637157) (lf 1053925882802536472) (lf 11879637157) (lf 11879637157)) (node (lf 58829174300739) (lf 7822338327135587500096) (lf 58829174300739) (lf 58829174300739)) (node (lf 17114718443) (lf 16443621486) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026940557) (lf 98965107179572) (lf 7674737344151785357360) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 8265006130714777223212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1144034160575987784) (lf 1712209) (lf 1712209)) (node (lf 1720444884563509310) (lf 7674755336560062316552) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1253401) (lf 139646433034247) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 819754096281436212) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224275530) (lf 116556286443604) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 7674539170375017906196) (lf 3162407) (lf 3162407))) (node (node (lf 6509830175) (lf 1144037459715145824) (lf 6509830175) (lf 6509830175)) (node (lf 106115288670369) (lf 1144013269855305780) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 1103512759717183496) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359067) (lf 107762206408726) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 7674593216869081333786) (lf 548875)) (node (lf 1008911880453079192) (lf 139647037456504) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15235342531) (lf 918834386387435574) (lf 15235342531) (lf 15235342531)) (node (lf 7181459523) (lf 16442900502) (lf 7181459523) (lf 7181459523))) (node (node (lf 1400971) (lf 918828887084204039) (lf 7305766427282834440228) (lf 1400971)) (node (lf 11745468587) (lf 8634058094784834912280) (lf 11745468587) (lf 11745468587)) (node (lf 5436448843) (lf 9371909865326282195008) (lf 5436448843) (lf 5436448843)) (node (lf 974899) (lf 82472499068936) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 100064887242806) (lf 13960151120) (lf 14161240211)) (node (lf 1581233) (lf 918828888829296684) (lf 1581233) (lf 1581233)) (node (lf 5839151171) (lf 9371900864724097204300) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 7453178237092054122508) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278484) (lf 116554944118791) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 864792845495992472) (lf 1144013269854912564) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305045) (lf 1053959968602800214) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 7231889370199221420052) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3424633) (lf 108861986488346) (lf 1597587)) (node (lf 12013887651) (lf 810731500642664472) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 981884781036519478) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181459531) (lf 1103486373450989606) (lf 7181459531) (lf 7181459531))) (node (node (lf 1187979) (lf 94567329103916) (lf 8191210143922015158310) (lf 1187979)) (node (lf 3020201997) (lf 7084360466799689891884) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301325) (lf 1053947873974894656) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007221) (lf 6493992579054663139336) (lf 2007221) (lf 2007221))) (node (node (lf 117110136316053) (lf 105562176798784) (lf 114362363281476) (lf 117110136316053)) (node (lf 1482805) (lf 8634040091381441675308) (lf 1482805) (lf 1482805)) (node (lf 186922681532436) (lf 112157031956556) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244301) (lf 828755799320117260) (lf 3244301) (lf 3244301))) (node (node (lf 156132798840852) (lf 117654589980679) (lf 156132798840852) (lf 156132798840852)) (node (lf 11732696719620923834398) (lf 9371900851529957670964) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825364451359) (lf 1144034160576233562) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227973) (lf 114359142055956) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 105562176487435) (lf 93469226123296) (lf 10000375941)) (node (lf 99517413499013) (lf 7822284261949826400280) (lf 99517413499013) (lf 99517413499013)) (node (lf 113263053914246) (lf 1053942376416755766) (lf 113263053914246) (lf 113263053914246)) (node (lf 827469) (lf 1103490773510832196) (lf 827469) (lf 827469))) (node (node (lf 2214731789) (lf 981883684142137396) (lf 7453376411968333201450) (lf 2214731789)) (node (lf 4228243495) (lf 8043600165833586163756) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1144030862041055304) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 882806691161735176) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546408279781031942) (lf 119855827861576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 1144008871808630828) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 981901275053113428) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244315) (lf 107761535320076) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 1144034161180262490) (lf 10805829783) (lf 10805829783)) (node (lf 140200551833775) (lf 8634085131775761973300) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699579599) (lf 139646433427558) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178833) (lf 91269531746326) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40133852209157) (lf 954846693215076376) (lf 107762877497376) (lf 40133852209157)) (node (lf 1450151) (lf 8633995044390051610648) (lf 1450151) (lf 1450151)) (node (lf 113813212455107) (lf 8633995066380284166208) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718383) (lf 6051162634893771505672) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 864791193073483830) (lf 122057602613296) (lf 11879587985)) (node (lf 1369121227842879504) (lf 864785694508711980) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750395921) (lf 123153356161096) (lf 53331750395921) (lf 53331750395921)) (node (lf 140204310388927) (lf 130851011411976) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143619751945) (lf 954875276826345483) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 7822284277342989189172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 981902373222563926) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309863) (lf 6493974571253223391252) (lf 3309863) (lf 3309863))) (node (node (lf 6509830169) (lf 128651921014884) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231119024) (lf 8043645207327418089526) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025212065) (lf 1103492968776024076) (lf 123710025212065) (lf 123710025212065)) (node (lf 3539291) (lf 111060741341206) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 7453250302382673575962) (lf 1106053)) (node (lf 1335331) (lf 774702703623634968) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8043735279319965663286) (lf 1613893) (lf 1613893)) (node (lf 6778806309) (lf 1103490771094913056) (lf 6778806309) (lf 6778806309))) (node (node (lf 81000834017446539126980612) (lf 954857684640038923) (lf 7674737337554715590692) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 1008889886260592664) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 981890279936835648) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 6272586614173472079880) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122323) (lf 918839882200645643) (lf 7305793463174249873470) (lf 46732801122323)) (node (lf 3691421747) (lf 7896161321232462676012) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 963882477289128012) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 8781343810401557757964) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 116555078336523) (lf 1269787) (lf 1269787)) (node (lf 12752142506) (lf 8265060178308352278580) (lf 12752142506) (lf 12752142506)) (node (lf 1826911) (lf 1008926170144309338) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 855785094202769428) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3539321) (lf 8781587012478017601562) (lf 872488965)) (node (lf 55528894275619) (lf 810731502521712664) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 9371927874227233570870) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 16443031590) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695889) (lf 864790093561856052) (lf 7453376409769309945894) (lf 1695889)) (node (lf 97318390243469) (lf 7896017206044386557996) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 981896874993221704) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147479) (lf 90169080578056) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087250813074) (lf 105562176946240) (lf 8781560015069509140550) (lf 954862087250813074)) (node (lf 1387137825643986964) (lf 981879283478380588) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098995421161226388) (lf 112158239932492) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 828759097855049740) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 1053959969609433174) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 963869283149594676) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862875) (lf 1144037459110953056) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260743) (lf 7305604289999667413014) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 123154362793995) (lf 96767761055776) (lf 13221666949)) (node (lf 56628540137507) (lf 8633941001194523066392) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453701) (lf 954868679756546112) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1103492972668338246) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 98962757812231) (lf 882806693846089776) (lf 3288473609)) (node (lf 12819243183) (lf 8633895976193365557292) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 117654589980744) (lf 16040730831) (lf 16040730831)) (node (lf 2105589) (lf 999900281473581064) (lf 2105589) (lf 2105589))) (node (node (lf 118209782161559) (lf 6711476235) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503578646) (lf 9371999926323713490988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553951430) (lf 8634085149367948017748) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3490077) (lf 5903633724897170210836) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 123154631262304) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 1053941275965554740) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918371161194654) (lf 1103472077786349576) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3391829) (lf 96767089967126) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205143286557491204) (lf 83571944226840) (lf 8191246169420499304480) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 954846690732048408) (lf 12416491657) (lf 12416491657)) (node (lf 129206375243971) (lf 8265096213702441074752) (lf 129206375243971) (lf 129206375243971)) (node (lf 2105583) (lf 7231754255613330292744) (lf 2105583) (lf 2105583))) (node (node (lf 1204243) (lf 981884783385329718) (lf 891820490707484740) (lf 1204243)) (node (lf 106114751783085) (lf 963864884029227052) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 8053882952) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153061708850118846) (lf 7453151215494289850380) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1261025489527668744) (lf 112156897542151) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653869361651826838) (lf 864790091213045812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 9371927891819419615318) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 7305631310497920057364) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293657) (lf 9329115236) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 864791192066850870) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 1103472078591655956) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408225) (lf 6125039693076896153626) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 96767358402586) (lf 1597573)) (node (lf 3422871587) (lf 8043555118842196099096) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 954863184614424630) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 1103512761327796256) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552835717) (lf 94564711235595) (lf 7305703377987562766374) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 83569729634328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 1008911877701107776) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 8781343808202534502408) (lf 2023651) (lf 2023651))) (node (node (lf 3556941829) (lf 963875879145439243) (lf 108864402407486) (lf 3556941829)) (node (lf 1482931) (lf 954857685848326188) (lf 1482931) (lf 1482931)) (node (lf 14698569923) (lf 981896875664425036) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 7674566187574735667212) (lf 3383707) (lf 3383707))) (node (node (lf 14698143899) (lf 116556286296075) (lf 14698143899) (lf 14698143899)) (node (lf 104465551409306) (lf 918833288083767348) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690001999) (lf 119853613351002) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375425) (lf 104463537258516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 7231862355198526914592) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 9371756720948718764056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151028807) (lf 9371954895824997842998) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857656139978) (lf 16443113520) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433735) (lf 918833285130780683) (lf 122056931524646) (lf 1433735)) (node (lf 96768634421388) (lf 8633886968994110799916) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465223) (lf 1053954470104891464) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 91268592222216) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 1144019867797536832) (lf 122059347443786) (lf 1237015)) (node (lf 101716973625493) (lf 1008900881242652716) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 1144026463994839116) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162391) (lf 882806691430170636) (lf 3162391) (lf 3162391))) (node (node (lf 6375612447) (lf 119853479051275) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117047) (lf 8265123228703135580212) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025162911) (lf 9371999954911015813216) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424585) (lf 828750302432985110) (lf 3424585) (lf 3424585)))) (node (node (node (lf 188423) (lf 9060679691) (lf 936849888300892192) (lf 188423)) (node (lf 88859811120685952352403462) (lf 954846689523990552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477224663142154308) (lf 105559961960512) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 69826438291535) (lf 16443326538) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 98965107032116) (lf 7305766433879904206896) (lf 5436219409)) (node (lf 16040452267) (lf 7527136367765052981292) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 1008926169741606984) (lf 14966972615) (lf 14966972615)) (node (lf 2089087) (lf 7453367386077380771848) (lf 2089087) (lf 2089087))) (node (node (lf 7895918115861830975622) (lf 128649974579207) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 7527091336166825705524) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553853078) (lf 1053958868151599188) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195173) (lf 828747003763834900) (lf 3195173) (lf 3195173))) (node (node (lf 14966841503) (lf 1053965465221333003) (lf 14966841503) (lf 14966841503)) (node (lf 175926222913568) (lf 98964100399156) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 1103490769484300296) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 12349259798) (lf 3359063) (lf 3359063)))) (node (node (node (lf 684626317392527492) (lf 83571944390680) (lf 130852622024736) (lf 684626317392527492)) (node (lf 1515697) (lf 8043744270026546003992) (lf 1515697) (lf 1515697)) (node (lf 129207314768067) (lf 954868682172563520) (lf 129207314768067) (lf 129207314768067)) (node (lf 17248936113) (lf 8190984947447971807240) (lf 17248936113) (lf 17248936113))) (node (node (lf 5570224147) (lf 100064618659894) (lf 999906881764573252) (lf 5570224147)) (node (lf 12953460911) (lf 1053936877918814252) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556881) (lf 128650914381896) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105599) (lf 6272568601973985820684) (lf 2105599) (lf 2105599))) (node (node (lf 88520954929289) (lf 1053954470104891403) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107974297) (lf 918833285130944564) (lf 101717107974297) (lf 101717107974297)) (node (lf 999920078253867210) (lf 1008923972329013334) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309873) (lf 8191075026037589147668) (lf 3309873) (lf 3309873))) (node (node (lf 123705863954585) (lf 9060679782) (lf 123705863954585) (lf 123705863954585)) (node (lf 6644359235) (lf 100062269603894) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214564941984) (lf 1103486372243030036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3539297) (lf 7453205266386399789082) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 6272640667264605274138) (lf 286725)) (node (lf 123708011454609) (lf 128650914381835) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 8043699250522946633782) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 16442884116) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 864785690750451723) (lf 93469494558756) (lf 614411)) (node (lf 10994466657705893576714) (lf 9371909843336049639448) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634058124478159274122) (lf 963875880219361344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753461969072) (lf 81372987424776) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 10403111059) (lf 1053942377691824182) (lf 1071965575314260038) (lf 10403111059)) (node (lf 12953460909) (lf 8043699245025388494892) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 954875277900152908) (lf 5839167571) (lf 5839167571)) (node (lf 17248821441) (lf 6272586616372495335436) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094446217) (lf 1008922873824018516) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288703129) (lf 98962757976116) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305051) (lf 1053959967663243350) (lf 15101305051) (lf 15101305051)) (node (lf 3473717) (lf 7231871355800711905300) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3252619) (lf 7305793443383040573466) (lf 1335435)) (node (lf 11476983971) (lf 9371720692151699734552) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 8634040096878999814198) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238163494748198) (lf 16443015204) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 918828891447050372) (lf 94566053412871) (lf 12349390886) (lf 918828891447050372)) (node (lf 26941055082509) (lf 9371999915328597213208) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 1144019866924908608) (lf 121509793849485) (lf 121509793849485)) (node (lf 1728691) (lf 87970057289736) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 105562176782400) (lf 8191246189211708604484) (lf 117110136283283)) (node (lf 12282388627) (lf 8265105209906579554348) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647124) (lf 8634085144969901506636) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293449) (lf 90169349013516) (lf 3293449) (lf 3293449))) (node (node (lf 1812111373) (lf 117656804687958) (lf 1812111373) (lf 1812111373)) (node (lf 69823350956079) (lf 954862083894837300) (lf 69823350956079) (lf 69823350956079)) (node (lf 52232909938767) (lf 1144034160576086106) (lf 52232909938767) (lf 52232909938767)) (node (lf 3547567) (lf 8781532965983954173972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 7305658338692754096160) (lf 9463472261)) (node (lf 12148121765) (lf 8633895965198249279512) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 1053942375477198902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876645) (lf 1103490773108179006) (lf 876645) (lf 876645))) (node (node (lf 7600842271574581133446) (lf 963869285364187188) (lf 909828291207708714) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 7527091331768779194412) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 116555078336584) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 7305703361494888349704) (lf 17114783927) (lf 17114783927))) (node (node (lf 84022336846697872777953286) (lf 116557561364552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296204436) (lf 94564845912108) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12618104422856248672278) (lf 8265123246295321624660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3408153) (lf 999900281742016524) (lf 3408153) (lf 3408153))) (node (node (lf 6375596055) (lf 119854821228555) (lf 6375596055) (lf 6375596055)) (node (lf 17114325175) (lf 9371927873127721943092) (lf 17114325175) (lf 17114325175)) (node (lf 122610245099679) (lf 1144042956669141092) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244363) (lf 7305649325995941199894) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 864774700399067160) (lf 8191210140623480274976) (lf 1368199)) (node (lf 12416508069) (lf 83570937364504) (lf 12416508069) (lf 12416508069)) (node (lf 99739700883462732043010058) (lf 7896125303430559924288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 5460866824533992112136) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 98964099989515) (lf 108863462883376) (lf 10805715081)) (node (lf 1450033) (lf 864785693166534700) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 123152013983816) (lf 53331750412365) (lf 53331750412365)) (node (lf 141304358953199) (lf 111059801817096) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 18143619768341) (lf 139647037456456) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 9371765743541136310324) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275482) (lf 1053958869091172436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 84672327663636) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293663) (lf 9060532324) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197695665) (lf 864791188845625398) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457250336) (lf 1103463281961631756) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391835) (lf 7453376400973216923670) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3342701) (lf 8191102050933888303130) (lf 286739)) (node (lf 1008911880453079184) (lf 139646433427467) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 8633995060882726027318) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 1103472079396962336) (lf 15772442819) (lf 15772442819))) (node (node (lf 1663115) (lf 918828887084204043) (lf 7305793448880598712356) (lf 1663115)) (node (lf 129204361732267) (lf 981868289704280088) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 8265123235300205346880) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 8191029983444245594120) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 1144014369970962486) (lf 999913478834339920) (lf 7748434236364146507923)) (node (lf 1450129) (lf 8633995055385167888428) (lf 1450129) (lf 1450129)) (node (lf 14430150867) (lf 8043744298613848326220) (lf 14430150867) (lf 14430150867)) (node (lf 3227907) (lf 7674539165976971395084) (lf 3227907) (lf 3227907))) (node (node (lf 828746454143238280) (lf 116557293060180) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819259563) (lf 7822338320538517733428) (lf 12819259563) (lf 12819259563)) (node (lf 15101305037) (lf 9371999949413457674326) (lf 15101305037) (lf 15101305037)) (node (lf 3522871) (lf 7453250299084138692628) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3449251) (lf 8191246166121964421146) (lf 1597603)) (node (lf 15235113123) (lf 7527082313574408159256) (lf 15235113123) (lf 15235113123)) (node (lf 112163408068740) (lf 981884781170737206) (lf 112163408068740) (lf 112163408068740)) (node (lf 61030076801099) (lf 1103489671985922086) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187975) (lf 1144008871808172039) (lf 7305793449980110340134) (lf 1187975)) (node (lf 97318390292645) (lf 810742495758942252) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 9371999937318829768768) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 7231862342004387381256) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 105559961894923) (lf 122058944790596) (lf 117110136283269)) (node (lf 29140480991253) (lf 963864886311043116) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 1053954470105088076) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 7305676342096147333132) (lf 3293453) (lf 3293453))) (node (node (lf 156132798840844) (lf 117656804704342) (lf 156132798840844) (lf 156132798840844)) (node (lf 11732696719070564040734) (lf 8043744285419708792884) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105784551419033653416149022) (lf 123152148234336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162439) (lf 122055723565076) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 116557292929035) (lf 828759099197227040) (lf 11074117765)) (node (lf 810742502000967812) (lf 8043645190834743672856) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117661100425350) (lf 9371999931821271629878) (lf 117661100425350) (lf 117661100425350)) (node (lf 827437) (lf 1103492972534120516) (lf 827437) (lf 827437))) (node (node (lf 3288473613) (lf 1008905279020367879) (lf 7674737340853250474026) (lf 3288473613)) (node (lf 7449468967) (lf 8264961094718503436332) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 981902372551442504) (lf 14027448523) (lf 14027448523)) (node (lf 25233924214) (lf 891813890416492552) (lf 25233924214) (lf 25233924214))) (node (node (lf 100615582834835) (lf 123154362794056) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 94566053888044) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 9371927890719907987540) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375389) (lf 7674737324360576057356) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 123152013983751) (lf 12819112095) (lf 12819112095)) (node (lf 140200551833759) (lf 1008905280631341108) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699579551) (lf 1144042956669255786) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244369) (lf 6494019608349008805910) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9739988966106397196292) (lf 963853892201398296) (lf 8191237162221244547104) (lf 9739988966106397196292)) (node (lf 1515687) (lf 918817894920978456) (lf 1515687) (lf 1515687)) (node (lf 120410416455883) (lf 918839885153534016) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485263) (lf 6272523563778688778248) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027071633) (lf 100064618414134) (lf 130853695766576) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 9371810775139363586092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 1144037459110920264) (lf 53331750363153) (lf 53331750363153)) (node (lf 140204310257855) (lf 8781650052977196253192) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1261025489527685140) (lf 963882476215304203) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361651925158) (lf 7896071253637961613364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350219) (lf 981902373356781654) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326247) (lf 828750302298767380) (lf 3326247) (lf 3326247))) (node (node (lf 4362346513) (lf 128649974808587) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231119008) (lf 8265006136212335362102) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345490641) (lf 16442818572) (lf 141302345490641) (lf 141302345490641)) (node (lf 3318163) (lf 114359276273686) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 828759098794573850) (lf 1138821)) (node (lf 2617548835) (lf 7527046284777389129752) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 8265096208204882935862) (lf 55530236715075) (lf 55530236715075)) (node (lf 6778560549) (lf 1103492970118201376) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 981879282806915079) (lf 108862657576996) (lf 95117487743109)) (node (lf 11745452195) (lf 8634085116382599184408) (lf 11745452195) (lf 11745452195)) (node (lf 5436448781) (lf 9371927879724791709760) (lf 5436448781) (lf 5436448781)) (node (lf 2007267) (lf 7305604282303086018568) (lf 2007267) (lf 2007267))) (node (node (lf 3556974613) (lf 954868683179196480) (lf 107764890763326) (lf 3556974613)) (node (lf 3557187619) (lf 8043735273822407524396) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 8634040108973627719756) (lf 14698602707) (lf 14698602707)) (node (lf 3449251) (lf 828750301761896460) (lf 3449251) (lf 3449251))) (node (node (lf 6107160603) (lf 1053958870097805396) (lf 6107160603) (lf 6107160603)) (node (lf 12752142490) (lf 918833286741590068) (lf 12752142490) (lf 12752142490)) (node (lf 53332690034775) (lf 8634085152666482901082) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 12349243412) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 122056126218266) (lf 1409359877)) (node (lf 55528894341157) (lf 810731502655930392) (lf 55528894341157) (lf 55528894341157)) (node (lf 47833655337027) (lf 1008906378800791606) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411962027) (lf 1103489672657010736) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302667) (lf 864790088797028363) (lf 7674737338654227218470) (lf 1302667)) (node (lf 96768634470564) (lf 8043591158634331406380) (lf 96768634470564) (lf 96768634470564)) (node (lf 990904631520952460) (lf 1008918473160097864) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230218758660702340) (lf 105561169854475) (lf 114362497499206) (lf 7822230218758660702340)) (node (lf 169328347742228) (lf 8634058105779951190060) (lf 169328347742228) (lf 169328347742228)) (node (lf 9003002017000365523092) (lf 1144026463994691660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 7305703363693911605260) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 117656804851798) (lf 2214846491) (lf 2214846491)) (node (lf 17114341567) (lf 8634040095779488186420) (lf 17114341567) (lf 17114341567)) (node (lf 123710025195679) (lf 1053965465221382240) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293511) (lf 7453178242589612261398) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 9060515851) (lf 882806692772347936) (lf 13221798021)) (node (lf 56628540203047) (lf 864774699392434200) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 963875879145504832) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 1103496271203270726) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957257) (lf 98965107015732) (lf 936849889374634032) (lf 5435957257)) (node (lf 16040468655) (lf 819749698234925100) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1053959967663112264) (lf 13893198023) (lf 13893198023)) (node (lf 2105565) (lf 1071957875511640072) (lf 2105565) (lf 2105565))) (node (node (lf 118209782145171) (lf 9328951368) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 1144008871808794668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999917328870719638) (lf 1008922872817385556) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3522845) (lf 828744804740546580) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 123154362843232) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 98964100382772) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161129118) (lf 1103478674856214536) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424597) (lf 891813891356016662) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9731907717) (lf 83571944243224) (lf 114359947362336) (lf 9731907717)) (node (lf 1515685) (lf 8634031073187070640152) (lf 1515685) (lf 1515685)) (node (lf 129207314784459) (lf 954868680830386240) (lf 129207314784459) (lf 129207314784459)) (node (lf 1958097) (lf 7453115184498247565320) (lf 1958097) (lf 1958097))) (node (node (lf 1543675923) (lf 100062269456391) (lf 909834889216999492) (lf 1543675923)) (node (lf 11879702701) (lf 981879282807144492) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 139646433263688) (lf 14027448525) (lf 14027448525)) (node (lf 1153061708849987774) (lf 81373255860236) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 88520954929301) (lf 112156897542155) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653868811560468630) (lf 8633941016587685855284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1008923970986836054) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178801) (lf 7453205263087864905748) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293649) (lf 139647037456484) (lf 53330676293649) (lf 53330676293649)) (node (lf 4765294659) (lf 9371810780636921724982) (lf 4765294659) (lf 4765294659)) (node (lf 141302345375905) (lf 1103473178103300116) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440993) (lf 6272613645666841002010) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 855785094605422618) (lf 1204359)) (node (lf 6644097059) (lf 8264916047727113371672) (lf 6644097059) (lf 6644097059)) (node (lf 55530236715013) (lf 9371900852629469298742) (lf 55530236715013) (lf 55530236715013)) (node (lf 61029808136231) (lf 1103473179177041956) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 774698310208405636) (lf 94567328940076) (lf 882806693175001126) (lf 774698310208405636)) (node (lf 1417261) (lf 1053925882802765848) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 9371954901322555981888) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023635) (lf 828750301493461000) (lf 2023635) (lf 2023635))) (node (node (lf 5704425477) (lf 963875882702389312) (lf 111063425695806) (lf 5704425477)) (node (lf 12148170915) (lf 8634031084182186917932) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 8634058123372137234508) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 87970325725196) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 1144030862645379156) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 9371864822732938641460) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 1053962166686482522) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408193) (lf 7453367392674450538516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 7305649331493499338784) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 7084369463003828371480) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 100062404050998) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139946) (lf 1103512762401538096) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695879) (lf 918833289358835764) (lf 130853024677926) (lf 1695879)) (node (lf 1433647) (lf 810742498980167724) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 112158239719496) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 6494019600652427411464) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238247673875) (lf 112159246352456) (lf 130855440597066) (lf 30238247673875)) (node (lf 1098979476296319140) (lf 1008900881376870444) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232641470487) (lf 963886875201421396) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227927) (lf 891813890684928012) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 119855827959898) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117039) (lf 981883681524891700) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862863) (lf 1144037459111116896) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457353) (lf 7305631311597431685142) (lf 3457353) (lf 3457353)))) (node (node (node (lf 319495) (lf 774702707851493400) (lf 12349341728) (lf 319495)) (node (lf 12282290339) (lf 981868287690866712) (lf 12282290339) (lf 12282290339)) (node (lf 1477220814650114056) (lf 1053947873035092032) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826438291503) (lf 1103512764146368586) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 98962892029963) (lf 7305793455477668479024) (lf 9731940489)) (node (lf 12819226791) (lf 7822284272944942678060) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 119853479051336) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 7674728314962298044424) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7896026202252887867526) (lf 128651921014856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 8264961099116549947444) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 116556286427220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227941) (lf 7231817312605183361044) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627843104918) (lf 123154362990688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389105) (lf 1144013269855158324) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 1103492968507588616) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408215) (lf 999900282413105174) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 83570936971275) (lf 8781650066171335786528) (lf 1138699)) (node (lf 1450121) (lf 8265105198911463276568) (lf 1450121) (lf 1450121)) (node (lf 8043708269824413548682) (lf 9371900858127027437632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105553) (lf 5682263782215928414216) (lf 2105553) (lf 2105553))) (node (node (lf 10134659219) (lf 100062403674123) (lf 1071964475802632260) (lf 10134659219)) (node (lf 12953460909) (lf 94566053642284) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 1144042956669141064) (lf 14027432081) (lf 14027432081)) (node (lf 17249067233) (lf 6493929530858903093260) (lf 17249067233) (lf 17249067233))) (node (node (lf 101715631349911) (lf 112158239719435) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526455) (lf 954862082686779444) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867162) (lf 117654590095446) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326257) (lf 6272631656766815633428) (lf 3326257) (lf 3326257))) (node (node (lf 123708011454623) (lf 8053899275) (lf 123708011454623) (lf 123708011454623)) (node (lf 97322144410151951708749891) (lf 100062403821622) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9445746397716005126304) (lf 1103489670777962516) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375461) (lf 7674566195271317061658) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 7231871359099246788634) (lf 548869)) (node (lf 864779649745617040) (lf 1144042957273284714) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13624729795) (lf 8265060179407863906358) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 1103503964429336596) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155211) (lf 94562832187399) (lf 96768029491236) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 8265123213309972791320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 8634040102376557953088) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 828744803935240200) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 100064618807350) (lf 936859785516154954) (lf 14161207443)) (node (lf 11879686289) (lf 8265060173910305767468) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 8634031101774372962380) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 828747003226963980) (lf 3162371) (lf 3162371))) (node (node (lf 6789122479188201341064) (lf 1008922871206674443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 1053941275965325364) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 117655798071382) (lf 14832853205) (lf 14832853205)) (node (lf 3506485) (lf 91269397528596) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3375481) (lf 7453376403172240179226) (lf 1597579)) (node (lf 12013854883) (lf 6715425574329711493144) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 963870383869182006) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 1103512761596231716) (lf 1925227) (lf 1925227))) (node (node (lf 253963) (lf 94567060668460) (lf 999900283486847014) (lf 253963)) (node (lf 3288703013) (lf 1143997876692516888) (lf 3288703013) (lf 3288703013)) (node (lf 121510062301381) (lf 1053947873035337792) (lf 121510062301381) (lf 121510062301381)) (node (lf 1108019663920054450) (lf 8191075019440519381000) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 99516071190661) (lf 105559827677195) (lf 8781541999571487998020) (lf 99516071190661)) (node (lf 1466531) (lf 963864884968865836) (lf 1466531) (lf 1466531)) (node (lf 1531270608053633044) (lf 1008918474770874444) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 7305658327697637818380) (lf 3178765) (lf 3178765))) (node (node (lf 2214764557) (lf 117654455762955) (lf 2214764557) (lf 2214764557)) (node (lf 69823350956063) (lf 8634031088580233429044) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451415) (lf 1053962167626055770) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457347) (lf 108861583835156) (lf 3457347) (lf 3457347)))) (node (node (node (lf 10000343173) (lf 83571943604235) (lf 91270202834976) (lf 10000343173)) (node (lf 11611185285) (lf 819738703118647320) (lf 11611185285) (lf 11611185285)) (node (lf 118211393151171) (lf 100063612026934) (lf 118211393151171) (lf 118211393151171)) (node (lf 876621) (lf 1103492972131467326) (lf 876621) (lf 876621))) (node (node (lf 1187857) (lf 981883683873701940) (lf 12349423658) (lf 1187857)) (node (lf 3154468903) (lf 7822239236948668891180) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1053958868151468104) (lf 6375989319) (lf 6375989319)) (node (lf 16577650871) (lf 7674638242969750470664) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517438318590189256710) (lf 117656804573256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 1053936877919043628) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 981901273710936148) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3490073) (lf 7305766414088694906892) (lf 3490073) (lf 3490073))) (node (node (lf 6375858207) (lf 119856096542810) (lf 6375858207) (lf 6375858207)) (node (lf 17114325167) (lf 1008905279289163828) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612367) (lf 139646433427556) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293515) (lf 90170020102166) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1630343) (lf 83571943997464) (lf 7305793446681575456800) (lf 1630343)) (node (lf 11208532105) (lf 1143997876692123672) (lf 11208532105) (lf 11208532105)) (node (lf 99740291179273090748661770) (lf 8265060184905422045248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 5682227753418909384712) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456905) (lf 98965375615028) (lf 111062486171696) (lf 11879456905)) (node (lf 35737416605713) (lf 864785693300752428) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 123152148201544) (lf 53331750412361) (lf 53331750412361)) (node (lf 141304358887615) (lf 114358336749576) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 13745439023113) (lf 139647305891912) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 864790089333997620) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 9371999948313946046548) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 6051252713483388846100) (lf 3227943) (lf 3227943))) (node (node (lf 2214797329) (lf 6845923339) (lf 2214797329) (lf 2214797329)) (node (lf 141300197695649) (lf 7527136373262611120182) (lf 141300197695649) (lf 141300197695649)) (node (lf 193520556703776) (lf 1103473177566429196) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440987) (lf 7674737329858134196246) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3162479) (lf 6494019610548032061466) (lf 548899)) (node (lf 8265006124671624741008) (lf 6641602569237720039448) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15235375299) (lf 918834387595395126) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 1103473178908606496) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 918828891312324652) (lf 7674728330355460833316) (lf 1155085)) (node (lf 11611234467) (lf 9371927857734559154200) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 981890278594658368) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 5903651732698609958920) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 105562176553024) (lf 14899675230) (lf 1220629)) (node (lf 12953460881) (lf 918828890037256236) (lf 12953460881) (lf 12953460881)) (node (lf 14698586323) (lf 8265105227498765598796) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 84671790792716) (lf 3252619) (lf 3252619))) (node (node (lf 828750302635278472) (lf 116554944118795) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819194011) (lf 7896125296833490157620) (lf 12819194011) (lf 12819194011)) (node (lf 14832804045) (lf 1144031961552978006) (lf 14832804045) (lf 14832804045)) (node (lf 3162431) (lf 7231916391796985692180) (lf 3162431) (lf 3162431)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 8781541976481743814682) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 8043591147639215128600) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561454579844) (lf 8634058111277509328950) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076604459) (lf 1103490771497566246) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 1144008871808172043) (lf 7674728331454972461094) (lf 1302673)) (node (lf 97318390292621) (lf 7527082324569524437036) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769924) (lf 954875276826345544) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523817079) (lf 7305649318299359805448) (lf 8523817079) (lf 8523817079))) (node (node (lf 810731505810817156) (lf 1053947874981527616) (lf 130855037943876) (lf 810731505810817156)) (node (lf 169328347856932) (lf 9371909854331165917228) (lf 169328347856932) (lf 169328347856932)) (node (lf 1098999269653364932) (lf 112158239916108) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162383) (lf 7453250294686092181516) (lf 3162383) (lf 3162383))) (node (node (lf 156132396138508) (lf 117654589980683) (lf 156132396138508) (lf 156132396138508)) (node (lf 12953575607) (lf 8265105214304626065460) (lf 12953575607) (lf 12953575607)) (node (lf 105785658228184424395685918) (lf 1053965465221365856) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211591) (lf 6125012669280108625942) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 117656804573195) (lf 7231916398394055458848) (lf 13221601413)) (node (lf 1368103) (lf 8265006119719660945432) (lf 1368103) (lf 1368103)) (node (lf 117661570228358) (lf 1144014369366933558) (lf 117661570228358) (lf 117661570228358)) (node (lf 630829) (lf 16443277380) (lf 630829) (lf 630829))) (node (node (lf 5435957261) (lf 1008905279020367883) (lf 108863060230186) (lf 5435957261)) (node (lf 7449600047) (lf 819749696892747820) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 1008923970718318664) (lf 14027448519) (lf 14027448519)) (node (lf 25233924214) (lf 936849886690279432) (lf 25233924214) (lf 25233924214))) (node (node (lf 100615985504407) (lf 6711476231) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437260579116744491030) (lf 1144008871808647212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068439) (lf 1008922871475208276) (lf 135804653068439) (lf 135804653068439)) (node (lf 3391773) (lf 108861046964236) (lf 3391773) (lf 3391773))) (node (node (lf 14966595743) (lf 123154362826848) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588483047582) (lf 9371954894725486215220) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161194702) (lf 1103463281693196296) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3342673) (lf 7453250300183650320406) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 981868290710913048) (lf 7674737335355692335136) (lf 79791760533807327459983364)) (node (lf 1368201) (lf 9371864807339775852568) (lf 1368201) (lf 1368201)) (node (lf 129206509478091) (lf 9371864829330008408128) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485231) (lf 6493884492663606050824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14027202705) (lf 954863185621057590) (lf 909831590682116158) (lf 14027202705)) (node (lf 1369129474381430800) (lf 918828887084433452) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12396576851988690042896) (lf 6845923400) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140203773386943) (lf 828743704692031500) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1261021641035644936) (lf 981896874993221643) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 8043645206227906461748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350171) (lf 8634058128869695373398) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162411) (lf 7010483405318030360596) (lf 3162411) (lf 3162411))) (node (node (lf 6509830161) (lf 9060679780) (lf 6509830161) (lf 6509830161)) (node (lf 1153027620231053472) (lf 864791190724673590) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025113761) (lf 1103512759985618956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342687) (lf 122055857782806) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 7305703371390492999706) (lf 1204357)) (node (lf 2885984291) (lf 7822194189957278826520) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 954863183272247350) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 1103496268653133856) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112709673787525) (lf 981879282806915083) (lf 114360215797796) (lf 112709673787525)) (node (lf 15772016811) (lf 1008889887468552216) (lf 15772016811) (lf 15772016811)) (node (lf 5167947789) (lf 1008911876358930496) (lf 5167947789) (lf 5167947789)) (node (lf 2007251) (lf 7453178234893030866952) (lf 2007251) (lf 2007251))) (node (node (lf 5704458261) (lf 954868679756480523) (lf 7453376422963449479230) (lf 5704458261)) (node (lf 3557187603) (lf 8265096202707324796972) (lf 3557187603) (lf 3557187603)) (node (lf 14430134467) (lf 963882478497087564) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 7305631306099873546252) (lf 3514795) (lf 3514795))) (node (node (lf 10404368998033136959498) (lf 1053958868151468043) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752076954) (lf 918833286875807796) (lf 12752076954) (lf 12752076954)) (node (lf 53332690034767) (lf 1008926171352268890) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309887) (lf 999900282278887444) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 8781650062872800903194) (lf 2483101701)) (node (lf 55528894275589) (lf 8633886957998994522136) (lf 55528894275589) (lf 55528894275589)) (node (lf 56629748359235) (lf 8634085132875273601078) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411765419) (lf 1103490772168654896) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 98965106786356) (lf 108862791794726) (lf 1695883)) (node (lf 96768634470540) (lf 8264952087519248678956) (lf 96768634470540) (lf 96768634470540)) (node (lf 990906280989720716) (lf 112156897542216) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800679) (lf 7305658325498614562824) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087049461892) (lf 105562445381696) (lf 122059079008326) (lf 954862087049461892)) (node (lf 101716973740181) (lf 981879284820557868) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653250196) (lf 1053954471044661324) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293455) (lf 7674638245168773726220) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 117655797940235) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 963869284357554228) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025162959) (lf 123153356210272) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342663) (lf 84672461881366) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 9060532235) (lf 891813892027105312) (lf 1105927)) (node (lf 10846928735012479320070) (lf 9371810764144247308312) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 981890277923422272) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833871) (lf 16443293766) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288604689) (lf 98962757812235) (lf 12349472816) (lf 3288604689)) (node (lf 11745452199) (lf 9371765739143089799212) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 117655797940296) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 104462731952136) (lf 2007261) (lf 2007261))) (node (node (lf 118209782210711) (lf 9060532296) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503480342) (lf 7084369478396991160372) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568553951382) (lf 9371954912317672259668) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277089) (lf 7231799298206673846292) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 123152148201483) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 1144013269855141940) (lf 175926223028256) (lf 175926223028256)) (node (lf 9371954918370892693662) (lf 1103486371437723656) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3490133) (lf 909828289865531414) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10268778629) (lf 83569729011723) (lf 8191291205416773091360) (lf 10268778629)) (node (lf 1351817) (lf 954846691940007960) (lf 1351817) (lf 1351817)) (node (lf 120410416439491) (lf 954868680964603968) (lf 120410416439491) (lf 120410416439491)) (node (lf 1958065) (lf 7674476113383164837896) (lf 1958065) (lf 1958065))) (node (node (lf 1812127763) (lf 100062269456395) (lf 936856486981271620) (lf 1812127763)) (node (lf 12953460911) (lf 1008900880974020652) (lf 12953460911) (lf 12953460911)) (node (lf 15101206735) (lf 8053899336) (lf 15101206735) (lf 15101206735)) (node (lf 1153061708313116862) (lf 5682272791614206427148) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 84122774184073) (lf 112159514984524) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 864790092555223092) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245001371) (lf 1008923971121053782) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 7674566191972782178324) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919787536) (lf 139646433263627) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 918834384642572342) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564942032) (lf 1103478675661520916) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490145) (lf 828750302701420570) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 891813891624452122) (lf 1335431)) (node (lf 11476967587) (lf 774702705502683160) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 8265105215404137693238) (lf 55531042086981) (lf 55531042086981)) (node (lf 65427854647335) (lf 1103478676735262756) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 918813498284261508) (lf 94564845453323) (lf 891813892429758502) (lf 918813498284261508)) (node (lf 26941055131685) (lf 83570937593880) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 105559962189888) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 7231844327605877866504) (lf 2023603) (lf 2023603))) (node (node (lf 5704687637) (lf 981890280943468608) (lf 114361960628286) (lf 5704687637)) (node (lf 12148170899) (lf 954857687056285740) (lf 12148170899) (lf 12148170899)) (node (lf 8043744303020015894674) (lf 981896877006602316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211529) (lf 8191075021639542636556) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 981902375571374166) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356211759) (lf 8043735278220454035508) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690001951) (lf 119854821310554) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440961) (lf 7674728321559367811092) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3408255) (lf 90170691190816) (lf 4630618117)) (node (lf 11611185315) (lf 819738699897421848) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 1053942375477182518) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857655943338) (lf 134702926594110) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1433759) (lf 954862086109429812) (lf 7305703380186586021930) (lf 1433759)) (node (lf 3288719403) (lf 9371756731943835041836) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1144026463994478664) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 7674611221371986198536) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 116553870278663) (lf 122059750096976) (lf 30238650343447)) (node (lf 1098979476296319124) (lf 8634085127377715462188) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 47834326425623) (lf 963886875335639124) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 909828289194442764) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 119853613269003) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117023) (lf 981883681659109428) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862815) (lf 8053899364) (lf 140202833862815) (lf 140202833862815)) (node (lf 3490121) (lf 87970996813846) (lf 3490121) (lf 3490121)))) (node (node (node (lf 581639) (lf 810731504870522904) (lf 999900283084193824) (lf 581639)) (node (lf 12282355879) (lf 1008889885857742872) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 105561169920064) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 16443375696) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715085) (lf 1053941277911760948) (lf 7674728336952530599984) (lf 10805715085)) (node (lf 16040452263) (lf 7896071249239915102252) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1053962166686400584) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640414) (lf 107761266884616) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7896026205551489900678) (lf 9060679752) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505339063) (lf 819754094939258932) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 1144030862041186388) (lf 1794139) (lf 1794139)) (node (lf 3309861) (lf 7305604288900155785236) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 123153356161035) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 1053941276905127988) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818512) (lf 1103496267042521096) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424599) (lf 8191210135125922136086) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106507) (lf 1143997877296545816) (lf 7305658340891777351716) (lf 106507)) (node (lf 1515657) (lf 963853889852588056) (lf 1515657) (lf 1515657)) (node (lf 8634004080183119200394) (lf 8043744292016778559552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105521) (lf 5903624711100845686792) (lf 2105521) (lf 2105521))) (node (node (lf 10403094675) (lf 1053942375476805639) (lf 936857586492899398) (lf 10403094675)) (node (lf 11879686289) (lf 1144008871808401452) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 139646433427528) (lf 15101206673) (lf 15101206673)) (node (lf 17249067201) (lf 7305586270103599759372) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715094462601) (lf 1144026463994478603) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 963869282075738164) (lf 106115288719513) (lf 106115288719513)) (node (lf 999920078253801626) (lf 1053959967663226966) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375413) (lf 6493992585651732906004) (lf 3375413) (lf 3375413))) (node (node (lf 106113677861009) (lf 9329115238) (lf 106113677861009) (lf 106113677861009)) (node (lf 13356277955) (lf 1053942375476953142) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564843680) (lf 1103490770289606676) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391845) (lf 87971265249306) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p37069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb438e472f81521f2c39742f985f20312958c38106d91c2602c8708a55f36a46ca8d6f8b3a35ba956c7af0f8720dc3e152ab81160b440624481811a1202954c30701894a9e0758208a46302a491881468f630b84338473381521cbc3998835104a1c743d892a7087d12160468484a54b06fc04092a4a54f001c038400d86960032952c0f70696498294ed29d09094a8e01980928e6f02a439b87ed102a19823b9c7210ee54a7e25c805907f24a7a950c059253f115c220529d8042031290ad21501514a6e27e80c4a5330b6c33847398e7202a294bc05902d2051a94ac72f015148469088258a527060c09847958f2a02a240ec839103a1a42396c72d0ed54a3e02c928ea5231c843bc528f806e01b291dc16901a20b04006521d87a60bba006c05924761fb43b58257001a001490e523b80b21c943a0923a8f2b1cd44098794a443004405492210e151eae41287aaa51b03f493147b78f321eda926d24d01511cc639880a8a5171c8439552898a1216542b2521f8b2a36ca142c08305091cb63f6872c8567021c07082b3243d4a1e415879ea50b4a0c51b8117174d4a0e08a811f14e91c463f68710a503141c90647178e2e1f5a93fd1ab0bc149f641f87e590721f92415c82d105549ee39b80a88fa720e43e9527984ea0ad293bc26306d949d68ff832ea41f13e434247638d7216743714709a41e1c243b1527386160fba938c30b07d549be3268ca0a4db09b41ba526b81be48aa41dc83d1076480a934c4df0ba9499e263923ca45b0374916478d815e02d43c65265818219c2931c06303ae0d740ac476f906a1dba3b3c8250ecd1c864128720a4bb017492e526180b602a4918814a8e131c243ba82ee9023100425b470f8ece1c3c408865ea4bf0cbc91bd1ff0d991ca691b87288ee31dc491bd23705d546460239190a4bb00d4036525ba4021b3292cc0d72479495e41b8728a4ab45543fe5253858a48f2928c8370ee148fe02e923ea49f021c071809ca49b1cbc41a8726a497033415282eaa45b021c022809c8e271d8c3b587090e261c743da922ca4931ccc054522da45a01c2923c8250f6149163b587ed0f69490e3bd82eaa483135c2ec523f8432096291ec0a90e5e1c243ba82eaa47701b40018144a4731ca491bc8370eed48d626680c4a46748c4054522fa45e02a239ec8250e7948c639e88250e6548be39a918f02891dee389877aa45b001c220522b810e1e3239dc8350e7548a602d803701a205a4913c06d22b302a48ac871ca43348643b15225837a0512911c8350ec51d2641b87488f5b20d43d65221906e1cc290ad2150e6d487e026809c8ed303f40ac473f8e7e204c3b4521d828a01b490dc73b243320d438e521786160fc28c1c08d2305485612b92138e261daa403c839100d48463b580a90e261cda907c21904ad456641a872e8f1b012c04e47198d5e4562114c7190f19089e11382290d4d483629287d70d9e1c5e38b88308e371c6c41d520b83d617822f1c4950bc548260a98370a40f1ac43655205821e0622901c6af0dc5480619891ff90521e0641c8780a3fb20a436751f58d5647d238ac82b0e2a1e7c1ea471b8e36209c36751fb85ca0f523e5c7090f9613ba8fcc0ed041947de35e843d0a8547d618c833ea3e7043c19851f18d1e0cc28f7c6af0d9d47b68c3802ea3d71aa40878530a3d3178428287f523cf1f5429251e58fee1c5c8f1c7a107ad47862838564a3bf1aec37151dd83e60f5a3c5c83d0f15476e3e988390fe547660f883d6a3af14242b247838f060f5c38a879ea3ab20ec41e877ea3a70c4c19851d18d520c6c095833ea39f162436c51cd887a44e28e5c14106a5207e40f8690a39313f434247d5905a1f523f1c7e3107a1d323a3c7170e8d471e41e87e2a38b1f8c41e8826a3871f443edc83d0fb547061ca8397064e0a6a8dfc751237b20b43c151bb861e0bee17d80c4a37300a40158610a36f08b416d829aa36b1b040a08544a3670b5c14d51b18b1211d425751af8d9646b62ef91ab905620b43fa51a98a0a148a8d3c017005610aa8d2cf4b054a43828d1c221043e0e628d0c3950732467e045821f05b20a6a8cec3b50729466e36a858b041608240e683eaa2df101c8b744d5811a13542038484a3331aac1c1833ca32f03f4097478f85d61d8c41a877487570b0c17683ab0eea20d43c751958dfe1b628c9c0b3018208228c5d17b23161562225c0670895464603080e5030201ea8c7c8130e7d463618d833ca317073c8bd86c30ba9462605b80bd005d461e11082230d4d15562aa918580ce1354225444980ce1354224518389ae12128c0c4df0189147e081851ea2ff1634259517d8d361a842ab517b839e17428bcc5990bc50cee0c1833b027145de0ba917581fa04c28b9c58d096d45c6056821181720832105c211015e082a8b7c08d09aa11f22adc55b0d3a15522fac5f50be61b628b6c5ed0bd21b628b5c1cf040e082438285eb0db145a68b38554a2c302342009160a2cf133c2e9c06707fe112a2e7c5d30182173a8b2c1cf0bde458e26885d4a2c3126c266847ca2bf133c22447ff90721ffa8aec58d0db1456e2308568a2b31b343709157904e455641e883aa2a71acc367410b8216067a8a8c6b50d9d453e2888513005d4536367868b065d452e11282d704c145262ca91478a12158a8a2c43d08b5) (ReplayFast.packedGroup 6 0x20404285930b6616e44df89af0a1215aa9abc11f035d4d563b589d726a2020404293390ace15a44c985930a0614244d786c30aa617dc9a9d1670a5d4d4604080850b0a162c9a8476b8ed6279a9a8c9bf2672264a44fc30507dd1dae44f876b01020214325864512f227e42c4858f0cc626fc4c986f326721fac3aa9343076a24b244fc9e70c8a19344fc889f0cc60a4c36c86950c794d3e149863ca69b471c99c534b85260e4a9a4c21f05354d1e4158808a68b0bf41f548fda67a1d423b5c9fd0d8a23f4040807f0ed624b48a888290e9e4d029a1c08100fe4d060f881ac8ed71b0c4d789fd0d8a1ab4349869f01020ed43b589bf267f4a2443bd33d0fcd1dae47e89af010a46741c986d90ae2066c0ce914b0b0e05844c985050ed61b3c41487d30a4a045c08f8877070a237299ec82b0d9d4cee26884ff01894ce62838568a66f021426287f8a66b021c06f80c4a66716242c05331809e027a997c481090a10048b952a381da4a8a3d7d2570f5d3cde06a80c901a63cda996c44126571f2c03852b5839e03b495a5329a4f61e5c1d45327a1ca4c9622a90e0a64716142c6819f002e027a022c045013d4c8604485bd0b66031498fc01d033d4c762e0931b8a2a15ea2bac575021517fe2ff86d50bf14c660bc8158a62f070c1a58144a59f0b1c10c8ef3259e1c7298ac5150b0a16c42bd5313832205623d3c3ff0f4d490e067803f0926024a90ad2430e8106fe040805d059606fc90a4f198c1e3c62988c6110d4d4c3e2dc85f6a61b102c20486a6a617011c03d50ef8b1a12ba41bc83704b11dae3b590eea613133c225480b90161f9c2b153078b7a1bf4982c6690de1486610a928f2432095a981c319067948ae070922aa603018c0eb80c4a5ff1b0c37e85b90de94bf60ec81588cf719ec36c52fb8cc618fa387c70f247d1a0e34186d8a5f30324019806ca5ef030c28052f58dfe1bca979c58f0db14bc61e792ef86420e62976c3b301894ade16981db256d46060ed9180a5d704c409c810106794ba61fa843ea5cf199406252e581fa0582966c403085d1e9e26d92cc87fb0ff43d3518185c24602971c4db08a14b8689e84cb22754b7e2c7853084b71cfc12d52dd899e140296dc67d0db14b66016842ca5af0c6c194812ea5ab1904307824ca5a7060c10352d184324b3e3b78288a59b153422852cba30e0932964c72100e14b1e26e85d2a58b1c343bf52bd87ea1102952c29d01394a8e2f7820ca5431b0c378529783ae4a5607e8158a51b1bbc17083ce8fc31f8434840a181c612a4050526187fe10ba926c12f00520932922d2430e4948ee0768208a45316341064403880a100c353521d80da486c912477185c21b9c1e742878dfa1b0c2dc86f0842f0afc14f82170ee20a1a908c7f70bbd46160768500907b141c20b852286e70df4107436b86d61a7c1b94839853a121c0504837a48a110241ac04501ba01ea0a5c1c70295169600d85a4905b01fc926482580ba4842384c2c10e111c4e02f8712904706dc9144821880e461240fc2c32439206e16592a4903306dc95e4817836e4a5a40ac1b72475204e25d92a0901f01fc951433b80a20cea038c05900e101b602c806c80e70164039406f80b201ba12bc05d04ad024e03f8092850f020c14341978102065a220c05f0881119e0428466887f017c21f444580be1112221c05f0885096e02e825a828f016c0a3414980b605220a2c05b02891196042846488d30214234428981060a22405c82d103d1f7e41687de8f7720b43dd474f90721d3a008c82500211d76412875c8ff320d494a4707906a1c1a3e0c835101d1e9641a87c08f471e943d147898f4a1e223aac7a50ea91fde3fc87f68fd31fe43f447e18ff21f823ebc7f90fad1efe3fc87be8ea71fe43a943fd90320ff2402c8191015200e40c88048f7b20643de470d907a1c323ccc83d100519463cc8650901b1e6440b47ef8f321fba3e7c7990f9d1fb63f688148ebf1fb43af475790261d5a385c8370e151d6e41b875a8d23208c34847a790421a42386c81b0d211946406865087fb1e9c1fe40118e1a0042385c70b00211c1e3838010a44b03dc02d9224a36f022c8db51b3811646ca8afc06722bd11f6046847c814b021c05240a1810e02821a0c6ab06810d0e355834288ff023423f4483811a120a130c06504c10a6e045829a8a631aa4298415980c605620afc06302bd05860318160813f021c04f409d810e0272051c08701450576031815c82b7018c0ad45378d5214da299c6a90a6514be354852e8a6b1aa429a433f8d560cfa1a2c6ab06890cf6355833c82170224085419f8112067a226c0670899113e033844ea4bb05e4946518d8d564632224c4070891452e032914a9eeb018c0e5817d02b11da60e5806302ea1da278cc60d005d3bce069925c8f2b1e540d181a11de51e5678c81a51ee916a6066805d042a0a943c782568b4b00b4126414b8b4a49840a585a90e821e5c1d645a58b4e16943ca83ac88a3019c22852c3839e17623c9c73d0f254b062ea85d7257f14542c050a18cc63f5e37d86f68f2f1fb43cb476ba1420d2c7eb471184ae0044388876aa57b03d40b28144a5770534086407b80c201ea95cc0db2479096602e8258a4cb13443424735817e4992054c73501514ade07792b589a20312959c5411a19493692680928f97)) (q (ReplayFast.packedGroup 6 0x3a1e28a85589d033d547dd8e8100c601840b28e869f77018c7aa80611d393d567dd816902d63d527ddcf6d02ce3eeaa2fc0bd015a473c280545d817202b41044e8d80c60184746834b1db1516e9c887f0a8b31b8c908d2111085515e1d191df07aa51563d18844a8a71e041985451a37a1fd2a0ec3b507dd22fe45f941ca89f019403183c506420dd2a26c87510ce10f4436544b80ca018c18c83708fc31af43f091f6a8931f6c3f8544780ca018c1dd836aa88b1b1c986544385822092389c71304b1510635086a5045d50fe1908394a87b0854964c2cd04b11f3696487cc8f57006c0108027005a453c29944218972122423284210f561f12a1dc4dd08954c1637d9304a873128ca1bc40108f950d636286f28f8f119c32f87ed0f8d50ce02d81c524f550c606f809ca85f145ca16c40f0d4d50ae2c4846d26391c3e30e862f0e1d50a60f99361a6c21b42a13c3d70a4a1f563ea879ea84b4cd4997542389b218cc207847ea6a716e437e85f70a1a4d4c2a95421a842045408f8a70a84328cc08b8ba2a83f018c030820303115076434811f10bd22fe08b8115117d506e2b294198fc606b2a0bc50d282b1b1c35354138e0a1b62a08c6c70aad4fd6344868b27e94fa636283bb27d1503e0e693aaa81b1b1c2a9540b863e04941a151058b32158a87ec3a307ad3b5687e8ed508aa4412a04c245068915163ed8544a80f045c9c753fb8b1a4feaa02c20307e150060468087004e0054a0054038d221f5c29149778c9e25da7adc6530dc13bbe7b68f5b03463bba9fcc58527f1223e44e888ea80310bc25a489d8c9622729ffc313022a0cc29fec389070604ba9fdc08d010e13e425953f9811a02242d9857e92ef19344bb53f788c2158a9f6c5070a49230e04680890b0e4fb2435c8c310c2047c43548c3822e045446151cb8d82472a8e1c6c10282045c2a291c30a494fd629293f386624fc63c487d8a7df021c04582b6a7db143c2c053eb810e022c15c53e98dfe1bd29f3c301056d4f8e043808b27c54f96046808b25f54f8e17e82b69e93091415c42298d6a08a21a9cf9b034a3d22114c3530d9e08a441953e18d561b629efc5b90bf54f762cc85649e1b069c0d08f0ca7b7198c34253d9834a3c729ebc6c30de94f5690d8144a7a7054c286852f0aae1564155c4db0ba508b63c082ab066908ae115822d0d4d4f46353822d07314f3e8a493cd8b2a4f2e3f287f30bc14f2602e82150e0d4f1e26283f90c3a111207bc0f724614f1606680d71cd14f0e10a8238a783049c1a253bf8c4e0a6a9dec6b70dc14eee07593b9839a03129dbc0eb039e03129dad0f908b2442a9d9c4dd089d45361eb879d0f3e1e04415914ca763012403d4b4d9b7e19345a6483b9076209a1abc06306ad4ebe9d580c501120e629d6d36122a149f693e856486af019c2ad434f869e1a2c1ab5399819e00f49cc53ab81160b6406253a981a601b29d3c79d07ad48c602d92308ee71dcc14253a585424e8e10c8284a7430154017539f8dfa1bc29cec3032737026415b5399891a0a943948092a72f07440828160a467136c2274149836e48cc0a45395a37a1e7a9c9c3af06420e4a9c8d1550dbd4e3e28285248ffb1e643fe53518a0a4d429aac5e10fee210a9a8c7630a4a1f54420521785fa0fc2500c245067927f60958385067d27e62c586d893cf162c29749d78d5e4a0209cc5150af904ce09c8017026526fe3a787f289330b641e74431893227f2214c429003610c24c9c5990bc125e62c3850f0a61237623a93148933126450088dd125b20a48f748dd8fca279c24c8a0101020214325897911ba4d442c4921713ad23764f387e526aa02149c789bf13f24e444c9892d0db21aac700811f11b924b63a7892ca7231d3c35486d9125b1c0438189d7268624b29c7c49914020204042933923ce264c9b989d6a71b0c6c1cc456b8b4e15aa9c5c50527131f4c29153878a1e14d29c2c38506894e0e0a993818d8e15729bfc6c706dd4df62868532a6f716742f0537986260e8c1a953778b164dd62868530a6e71aa49b553718d8e054c1b7536f85260e629b6c5930af94dae38086d893f31914325897908ea27e29b3c39d07294d7e2c484750af54d6636381530aad4d5624c8a010d5e1b3c414874f021e020403f81aea553166443b8566a42f26fc8f3c5990acd3cbe04080852672141c788d1e70fcd3bde3819216935f1c0c36c49598fe61fd43e9882b0a4a1a2436747c983e6179a24cc6fb09311dae287857a89331dac4eb87c90b7212644d7485785ea4aa224cc4990fce20ac8a989fc8f9312643f3876b13ae1f242c6897910ae1bc4356933d13f9215e331864713f11f2624c87eb0eaa1dac4eb808100fe06b40ef85fa8933020404284990a061f242b489be8f931dac4eb935909321a7437886630cd219ac37a935110ae01f4040808500fe020c28d85150a3a11444d787c90afe11fc27c85fd039a4cd40628f111e1208042a0815b1ded1f2634e86f10cd219ac37a857903a6031427f838f0bfa4cd47974499a6be264c3b589d726b24d4442b807d010a01fc9aa89bf0afa4d9c27184f709fe13e44ac8979082e12643e487d5235226bc36186f50de2074c9b4c66b01894d9e3b589d726a24d642fb53658d664d8e3679361a50e0f5a9afc76b13ae4d449aec6a90db14d6e27c85f6a6b3) (q (ReplayFast.packedGroup 6 0x209c8aa86df0c3a21d2065c61f1f7641dc05e85ef0172019c032806300c2015c0108ee11d163aec75281b7272239e403f80cb29063b7c1fa86810cea3b24a328eeb0582132492487310e721cdc92387c3101a1b6c222865f0a72189c2ec847f0abe3b942478464a72302b4009809ea0ef13e430f50698d6a419e91b91d29dc7008400986a9085d39de771848f1ced3d96362944e9d1f416c22b905693ab419c22b9068930b41dc22b90728c3f3a3c09e89851eca115c9e389d5017a02b4032843d0c3e268485c947328c2140424d867513c61a6c31d90bd0caa27627b2c9851d1e04f403280611d76275430fc9dd087a187c30e89a10d9651cc413939113c5261609e8061130a3d94a3b94911dbd3d9609e89dd1d1e11544c28f650da14f1e22a845700ca42c49e3885a9d1f04f4033948b1d1e261489194918836273a747c06700c23b84a4580bd017202b403391372246116489a85010b1e14bc2868e8ea91704f442981bd0172019c03180612916521c7709101226e3fa413a80d5212a09ec87282c11f1641c4a3481b7102a208c438800d068e12fc1c4911b251a44e2a45c021002610bca41948b094e523e35492daa91b1e048e9548b80ce44d2a43c06700ca42da7b2c8290fa614aa0dec067037a3e9a317c4a9013d06f690884551eca513431781bca89b115c7d54f65a422115422b8f651f5a3eac03180610bde3d647bc818902d251327b2cfad26ee16c47d58021002617bc7d08f79085612a498f8ef503463d929e3c61d13a9087610e821b0e194b46365870d104d48460308e848caf273c32289d8827b176c32b806700c204f477050cfa7c204ba7d2c6a10d3615627c2c01d002604c209ec657027a19d40a4806500c23bac75d861d1f091efe3df88309f3b07c4499413d8292018477340f98582015c398927b28861c2c909861f0c3603e407d82570e1a04f441386cb10f5195e0a494870cad39a63e1876493f709ec87447bb84b20d1c8a046578cae11540a48021002627ec21e87bb136a216c217947328c2282c35692110dbd216e8958675225d1eee22a80bd015a019430e8e33217242c4a4485008caf522c3dd8149017202b403391350cea1a0489c90e5290e27ec13a90950cae4f1c8384657806e019c03290b710b6034c16680631fd205a4411887b00da195c1c3871d14064b447348293219d3e3e1c381369f17060ca2e4f85a90e27ea7aec78106691eeea4581491eba1eea7c0c58f26e91eee7c0948713de177c3fa87bb0c2a116a7c0c0671f013d760a484550c5e06f47d5462f8042004c354842f1bf906f605e80ad0a021a0433e867529123e947c780d3037a3e7424e86d8837b01947c2861d059a13240318f57017a02b42808487017602e402b801d003e02141fc87c70c4e18bc7c5829b053a48f4a2f81bd033e3d72a45c149017a02b40338e412202442c22a850121f2522625392daa90f46b4368481b88aa43da0a4c067103605248804f8184ea3e02a42d4851ff2069478b5485834e0684784546b8ba225e421753c7830608220a4c149017a02e49e3946b0ba2206c03384592246520c2c485d71cae51faa41c021002610b2a40c58928ff1bec36c4149a78e05240b1945d28d151f60b48f5885db019c0318fbd02ce3dca0a4d3c708b2206c033802100260524176947d085e448aa3ec0bd00ce018c030850d28d606244bc918a85db116440d84e709da21ec3688829105e20c43ff88030fee178443982ed10e9217635786de85db211c033806300ae1ac430286250c42185c94782cd0c9a1c74392882310ba1fe43bd830103ca0bb47e8547b88ea18ea0a4d3c708b2206c27384ed28f621ec3688829104e20c43e991550fee1784087852b10d214e4033806500c63fa485b947328c221fc35686c702921b8aa3dc0670042004c0c1912320e210bc0338065216e018c7f48539017602e4a3994610d8e05241c483cf22354f1e40d8eed80c2019c7704e8f8a1e1742746c3df041d206e22b80bd0172018474786fb1036175c774481b89d2139c22b8e8f0e0619cc37d947b10363a3403280611d753a3628a85390abe018474685771dd63a1c7724e8d817602e4033806300c23bb42ae861d0d8e0f3c74688faa55b49fc3684e8787f24f1c9568464903713b427384571d1e1c0c37d80611dd202e405e85d70a7202ec032806300c23a2c75d8e871d321b1c40d83cf1dad51ee05e80b900c217547744e8f88a6115c0308e8f1dbd51e61fc846481ef06f407b531f81724c7aa3bc021002610ba747c021002610bc05e80b90d5251ac74794731cfa174239bc06500c23aec02b8eeb28ca0b3439b547584f61a12a39c6c328c13a3e35480bd0172175473ec5870db1052602b834b059621240a44e69914e238c11a89ee9ccf1e041974e659cce39fc73281a31cf9399e7338e69034a3a3a733c1a70342399a740c0b9015a058c1078e80a8e343cc766532d801e0014996546f8b124f82740c06300c23a0209ec13f027a4882879c45708b243ca3d6c71d0f5a10faa36c457220551ae03380611dd2115c89b546980ce018c22b8fe902d241c2a33d28f0e3a09543fc546580ce0184775861d1dc1450605c806700c63fb489a834b0c3a447c94691409d0f02f405c806700c6175c74385d4a8c73f1c7598169207d518603380630a1a15627ddc0611dd1) (ReplayFast.packedGroup 6 0x1c7c39d925704ea3d3c01080130566121c21642b380ce024c0d28eb305420acc801838f21010ff603380631fd10d3605680130c5d0b1e0e281448567019c0318fc5211603d498b400d801a3bb403382c705650bb61018383117d0b1e0338e5704f60b1c1ef8067017202b42fa820902c64c9c069806700ca018c7f490b722360b04a2742c780ce395c2fa91708567448c22c9134843302e40569228801b019c0069057043209ec828421980d6019c031800d1f7a03d40329045021e3bb41768ef305821c743b7873b262e418c10c8f17290a0e3c9d29048843301ac776800d00ce043c1768065208a3bcc392877b0582034c0dec0ad002642520a4c5db029100364398eed00d605ac06880ad00ce01940318013034e06840de90b51fce3d3481481b7013a0a7400682b3055e424c866928f042a0b1c3b9400d80c6019c7f38065216a438c8128ef3001a1c7488c876f071e4e8c86641bd80d6069c776816b01a2019c056806500c6015c0098459201206f47ea8fc91dfe3f8404f809d09460a7413d8fe51fa2409404284b91de61c7439287f90ef6078417441bd80d63bb422c9009034e019c0568065002606f484f8f27215a027c04e827b0946426c859808509720864815838f20fe42a41618822843309ec93c41bd836e01ac07a8eed08b240240d3816b01a200d40338057037a3cf413d8f35204a3bcc40a800d0e3a1c7c1a683491e8e1cec1c788171e5a020c96782190ff2142c231860b07f9214e2c484b2837b21cc776806b1caa409c81280ad0026027c05c801d033e16240db845902d6034403384a30aee06f486e91250db220542ee84bd001a0d1c80f91132922214a813d025015a004c04f80b9003a067c2c481b702d6034403384af1dc61b64813901f097e12e43399132a04f020c04290cb071e003488b502580ce0b0416582c721b60e3c85f501f836e05ac068803500ae489a804c1a102d6034403380ad00ca018c02b8013290a402480f8fb3204a027c0db84a3204e09ec04284b9202e3bcc160915890e701ac05e80b9015a019c00e88730a02491c94992db0b12067ca42529380ce069c6f45247817a02b4280806709565192908c4ab25b5425695282ea90e701ac7768873034e019c7a7487382d6019c0568013013e12a489180ad0026027c254858d021e018c03081890a6e21a420d8872829317740a4502b815a004c158809c8433020c10c870a9f1f1b1c1ba4f8b86ae26d2751c0210026162c92347bf8d961efc22e4ea19d3e3a8c2298ea09eaf0d2c40a4eb3854a024a746c7010bf9392e7ab81691ee117e6160923c87cb0f9436c413d842a095a07cc7d90f120cd2065c69f0ab901ae035939101f101ae0358021003a004c065858d0b1610ac09e8137070e04c2065c0f900d602f40568501094e032c09ec06700c23a147d384551f41032e03580f9017a02b428086d50dae517c98f84ab0b1e129c27180cb0b260d5c0318061003a004c7c58f85026e0e1409e85f90a823a2c22a8fe28bf326844c089b51232256421bc1f10bcd04f6033902b20e103e603580cb0b26019c00e80130e46484407c8f8b027a3bb489a907108b251a42ee912310e214b47c7413d8b2603e47c5859306ae0194031813d08ae42e47f6907502d2000c4fd40f9803a004c2ff858b252501ae065859306ae019403180611c964cdc391921100d63bb42638ec91dce3a2c75d80db05821504427827528663acc909821504ae0d1c1a58ed701f252442fb40f9817202b409e81831d1901ae391806b00ce521c2c98063226a43947f484bd058209d484a80f91f1641c42ee8853104503e605c80ad0bee17e438292d280d71c8c2c9835700ca018c263845721723fb48748275038a15040698003212e213c0b1806b042a510c21b80f8a66f513499b5491817602e438286fd079d5136033944d28cb395c96d502ba056068c7a7544d88aa08e496d4003898e015c0e28541109e034c16087f924621c74001806ca723032c33a859306ae019c032806322023f6c85291110a8218744d653378196164c1ab806700c601847708e8b0a8201840328ebb0cea51944d6521180ce484483bd44d1f4d395613d87229c9709ec3dcc6810e47019c83b91010c3f115c88541bd9caa1164725413d8b260d5c03180611d4a3b9c74585dd0a822682065c1bd0c3e032c09e845708aa1ee4391513184f643e23dcd391225a17a48954723819604f430f845526d608e67718e4e827b06f430f80cb0e0204f403391351cae116489193910db104f6065806300ce3fa430f94910bde41c40b480d1220204f411c9123007201b403180671fd217bc83881b702d2034403290b7017a02ec05c80ad00ae008438e87230eae07dc1e8827b21ca0b0440a83d3068e446c1e7928d0b664c8489c902b266e068c8988f4f093e11f211cc06300ce3fa430f80cb292217bc838816901a2019485b910109c6104c13a845b212a1ee401b8215251e1e0438f875b04f6439440a91d3054e08e29e9c6c727a54876019921ca923019c89b45ed88ae522c2f689fb2215522e887827b21d517c637e8705017602e403185f10bda41d47f68815068e0d2c1e7911ea89f070c00640cb8c3e06f4033806101963b840308de11dce114c76f939126d520ee41d91eea7230084009852d248f1634215507780c23b42232c6af23de)))) (q (q (ReplayFast.packedGroup 6 0x162c29846618d7a1acc35c8dca8c5f2e1408f8cc28c1737046be8d591b5a2f442f8c11f26a117b610a82cb04ad011606e80448b5f143c2be42ed8d5e0bb22d6c3ff22bd118e3818684885708948d9435989ae15dc2ea434d8c1a11cc31d4259806a4ea20e0c0fd06b24c620a4c293056902a63ad876480d7013c04e401f8c0a4b42006c61d2591000e05e80ad00ca018c035800d003e000c0a4803508aa115c7e58fe31fda0d3413d8f011fa6032405485010cea121c7f8861d04ea3f1c759872d287902a60318003001a01ac00f814908ae3fb422a8fe3069a3c040548fef0bde0702054c063029211547f184571fda0d3478080a90383069c7df40a98292018c22a8fe31d46382ca0980b9015a081c031806502923f2c22a8fe304ea3f1c10a859306ae115c7f6827b1fa60b041a68f010192043c2158feb07f21304042803500ae058c779871d0ff202a40e08979263e3eda0a4c06300c23a2a089c72b0eba08ea054c0572446096421e8149109e1c1c1c38113015110ee2c785348873141c29142ed8e361b7a159c3a3107508e638a86d0843315dc0cf41c5836e035c918414b8df61bc20a4c981087a2642054c8c5087a236a001c06b01ea007c006810f00ca02a422b81670292000c85c814b283e09ec87480d31de60b0438e873b244609d484b9219042a0d1c12c8251228244fa0a5c149001a02a422b8455000644ac7518065217201ac0b3801f029644fc0e2860113f6019485c816701ea034c77982c10e3a1cec9118275262e425c88f9219042a0f7c3dd41c5801a115c2f885ec800700340a4806b01ea02a40b38061021e018c00181890296071422a823922d907de0d381a11e1d0716006845500d6043c896842b069a08620a5c5930a820d5c436400382920034054806b02ce03d408785ef06ae000c215834d029621b42a08218800705242f7835700d602a40b3800d08aa0194858912d2262000c992414b80d6043c0a4941f0bde0d5c0ef85db001a02a40b380f500ae10ac1a68219038a131c2a0825103ee213c48c87430fde1b442d685af10661e8c1eb83db07460e94069814a843300340358035003e019485d8f512276522c03f83f91de61c749e48275213107de2a089b4829300340a481f70b2615047c541f7801a05244ee80a900d6059c22b80f5003e043c032806300c221ec0c481df0bca1fec3d181f721720e24499827b21d23bcc38e873b262e0f5a0fbc455047202f4056850125b6019410c84a707be0dfc85891150696241a0a4c00d0152115411c80bd015a07dc280814929124f1a0a4c1f700d602a40b3800d08ae115407a80650d02052499290b110b63bcc16084c90c3a1c7439d87c104a24c5c41d86608293003405486d110621fdc05e80ad03ee14040358457021e02e41a684a728ee25e49ba85d1029215047a881a70bc908460ef85e683ef01ac054800d08ae1154087912b03ee51dc05dc06300ce156c05e80b9017507de00680a908ae1154895806b021e02f405c8021002605242a0946b227d052603580a902ce003422b810f00c601844d0886d0da2062441881df0fee179a05dc97928e61752054c06b001a043c031806105da08440c480a9087621d2054c2ed00c201ac0878063042206244238ea500ca3aec00f800d05660d1c1a58ed701520184035810f00c60624752800d1dce114c0a48edf10e23a8ca488600815306dc03280611d7603d405e80b900ae09ec76482c101ae02a491887570a7215047dd80bb0cea175c36d8736817702ec05c80ad00c2176c0fb83d103420f3c9908e988567211c0db806101ea015c305922f01ae118a108c061001a084477384531dbe10e475182b28873007c006821100d603d417680611dce12ec21c91708c1701940308ebb0582118e13d8ec8887301940308ebb00ae0f8c1ef8ec91dae0b0406d834b038648bc423837f1091084617680611bc2019475d801f001a01ac05e80ad08721404108870307be3b5ca2e86d906960dfc1c2858f11de047c4584211815a01ac00682ed042210e607a80b9015a018400e80130bb617bc77481c5098e150412887430fde16b42af819f1d3206942b08e791dca127c04f42ed80c2007c006806b017202b40b181651d4a10e476f84531dce081c087945d0be614dc176443980c201ac0b28ea502c602e4056820900d6007c03081651d4a3784751843907ce1b6221cc06100d6058c0b28ea507fb02e40568206856701846f0936a803f01ac030801f037a059c76841bd80c63f6a00fc0611da2007c06980c9001a115c22a87b921aa434c1a68f32803f01ac01a806d0e46007c0de80631fb60184006806b021e018c0c6945d0bde0d5c887854110d906f638e873b0e3e01ac01a800d021e0194031806100ae061c42382b320ba3f6c852842b103206dc07a910909820fe40de42b380c201ac0878063030e211c38e873b0e3e003422b803500ca015c82d8fd9214620640db80f5028e10d421c81bd837a1c2a128c1c50a82051a0dec2510ff1007e006845500ca427422b90f70e4a1dec38e87c1244602ec0338061003e19d43408ed521a6132430e82c505d648fc32f829d277e430a006c0672202019c13d90e5001a01ac77680d307fa059c159948705823bcc392877b037910ae0108013093645844bc842a85670ff40b380d3006a019ca438ef30e3a) (ReplayFast.packedGroup 6 0x2f7a923c4b7241a138c8bc8be09ea715e4242802b033e07240e881b3071e0e440c9801b026e103c206913308be0a74047849f094a46dc9068e8d1ea63f2c36986a70d5a48c63229229247e357c6a792311a8d48fe9ab87510e9a20ac8e393390d9e367a914cc97194a31d49148c8e9ea748349178f531a92354c6b39231a6821f8c8f34f53a45e4d5c7a9874d269a3652917cc99195a31e46489229a3ce1f8c9ab520d8df6480637a91c38d261b628dbcfcb0df61c048afd1b71fa219145de8b7317ae457c5e351b7974e2f045ba8bcb17c2457e28381f10b32506a8acc645178d44ce145808d0e060c148988485004200ac200913322b20aec8af849d08c646cc1da9298a3671c0c182827507d5457e4d784b70d3213f49768394a2b30c14898808d0132129406289af0766450634c8394a2670e3c0cf81c907dd44c627a84d908c5430e28290c28ee71dcc0c7512580a20aea88cd1ab0da115e62bc89a4a22f191469e51138c0e195431850db9f2e36c2869cf971b8d43366c18d81023e1abc90650cb823e4e3a864c41b23513e9e17e82ba9b1b047c6c64f97823e430a653cca718ba047c21e8fa6934b16242be851d0d4a1a5c2818139072a1b647cb8701134936366c68dcd21871acc90649a5851e0a2c4d250bf990e17c465650979aa631e46b28d4123b21acc3cfd33d0f3d3f8e08f85250fb21e8c3c491d923a62fc23eaccab1b1607c408f83d70faa4e3a4d2c7030df611b404684710b123f8c1ce89a5275e0f0c8518645216634f46ae8d5f1a9e425c60b50b39f3242cc61a89b31b6142ce08f93510a4a427461050a98be236027cccca51b8e36cc7cc8c42a147428c6a98d671aca350484b8c18a147281c8518db9136630da851c11f26a21494612909d8fb21e248e9509b8be2362a503cdcd189a26ce189811f240245424d2c39d000626cc3228965131a191432b85f1134926ce4ec8a07132a17c44d9509997962dd45ef8b611f3307c49d64f978b1215f434b86d90d4a0e54147828b0a3a04e42368471011a1c0c38086fb1fc63e5c04684710b123f8c1ce846d0c8a3e6400980c507862f1c5eb8bd517622d7c84bc763108220ac8a84f99811a1f1c0174f97873a237c5e58ba716ea2f845da802f281e07c49a8859d013640040d28f1e8af3422c2bc4f939f263e6436e8f96a1171c048455095a37a0cc2703ce071bf61b747044fe3815a02647f1508b8b124d6a840c1c9018940a618284629fc3015415d4ee384620cd24f5cdaf19d2047c20d8fa08af30a3c0ce857913d611b4238808d1dc6195c7f04ee3851e06742bc89eb0b1211b4238808d096e195c7c58ee3005d15e64f590290af141fe1bf836aa05319f48144fe19f163f84017506383d62942828ca9f0c8a2a8a814c589096e11b42389028a09303e4295504580062502815c06300c2062445f85dca0530234217801300aa0bfc7c5502783e206aa812c11f0bb9408e63a901f8c8a31e2804c1f120f926fe08f89bea007191466a49bf83e2179c4df81aa9fff047c0f88df09fd7047c0f88f6c9fcf047c0f88f789fcb03fc09b4de5839208322bcc9eb0af216242368471011a0a740ce838f051e1b6434986f51bca3e2c7f1c02f1edf3dbc7f0c0ef048e0aea7b7c4b71dc7015417fc2ff0575379634984870026018c03381370aba3b8c24d87c71fc23dbc033806500c2015c6f2811f1c0e37ec6fe8df51bfe373c0e3803f0596131c064882c9bcb047c6f24ee39dc612da7f0c995140e26cc08f859d1c0d27ae2c4846d08e20234251849f013602644f586571f153f666a786451aa53e2e145819b018927ae4f58f8a9fab19548e64fcb9f961b627e8cba30c8a2e9a7c5c08d033a0a3c01789951edf19144c645dd9ef23eac2ee8fac93d70abc1588f8b033a27aa7b3d1f10a4927ae09b8fd1071e023438186fb13d53d4e08f81f11eee3dec7a98f6b1ede12f402d8e7f85864ae24f5c29d0516066c062820d1cfe19144f54e7f80ce018402b892513ea27bc08f81f112b23dbc73f8f730bc23dac0e383a501a6499a4f5c92f13d6047c0f88f670c2a3dc27e8c6d9071e3f2e34986f51f934a643424fc78006257432289509f1706747c54b658d5e1ad45b24fc596ea3ef63228b729f6f000c45b4f8b811a1f1c147802e91ab20ac8f747c791aa191446f470f898a1f1a15fc2bf0e1d3d560ec931288430fdc2104f4d8a2a4d627a3c0db05dd1c2606987088e471acc3914eb3807a3aca79ac6a9282d3cb601b93c29e4f0b4c9dd4f178a0a470a2b5c6fd27bd0b26284856a850b0b24142481f81ae207a1acc1d506b108660ea821881774ddc05d4eff8e06485a779c58d28013bb636193529d7f034c9e24ea38746477a72ac1db251927ee071809e93bb073c951481980b62062407c0c9101d1fee37f87fa93430c6c1c9489d8c9e22722bac1d50ae924ce31a91b691b7433486484551d7d21ce216852e8e27187438948718afa1a941cc485b89be0b6c062484fa37e0cc2424c69f0725211e190836c902f50343b447fb877650d23f7c6c325e91f069a386ce8f771a941b847b986360e523b9c15f25ca06423aec0e301451c4e99687128eb7137c0ed86ef0ba91d5e36185150b86154a39bc5c302711cb637e86f48e57014409b47238a0a151a1a9c353204507de0fb93d91ffd1c7e7aa8ed08e37)) (q (ReplayFast.packedGroup 6 0x44fc229912ca01335ac6be8599201141ce6d08d831b821654839509b99a233bc67a859d20131954804507383e210f48395097805e0ca4836c5190d4d177626c846b09ea030405980bd0602177207cc0f90a513f563228b849f8b4c1437d91c28bbb44cc14784d5011a117c34286d30df61c041069041096e026c2ee802e9d4f169c32a91429b530e7441d4d8d9b1a36a45c48bb71faa2f6a6d4c6af0d961c6441486550fca2ecc8a48bbe9b1b2f149518bb8930b1954176460b97822dd45e58be1170e16640f889851d4d1776194808f051e0a2c3088da9072a0e741e790d31f8a35bc32285dd0c16043c84d8d5d217e357a6b7d0971b1a35bc6ca8db91fa342a46bc4fc59fa23f14964906ca1a714640aa9380a17f195438c506d97822f2c5e98be1170e16640f8841b20d936a60c9810b0d4e1ab48af92311b52354c6b38d65251a35226d4d3570ea21d3441591c72672369c8f78da8a13741f484d8db11b2235d4854c5a71075426e8549351107616646b5507d9b42360c28390d29b1b36a42838d8ca09342fc64c45dd8bba35746a78d472632357a2eec5dd021a140c28c90cd21a6436c2ce883b215117760a694210bba36c46c889d71b6535be84d883b0b3235ba820c4a30576408e02a842e8f0b0c043c24f97a5a636e24dfc1f123a64e541ed47858af2121400d89bf005604dc200840f081a008489984d5011a1e1415892791e3e082c7cb8fe70daa1274923868504ee09d494c818d02c240061e2943e9fcf12142008021096e13f4a07907c9f2f3dec27e84b70daa1b5c34292990d861a9c1c686f49ef70a2c062940f0396032c1ca4f1f856249e4242801b046200ac09b8401004244cc145808d1f2e031492384b7222e410482490230c8a4bd432284850056006c09b8fe71a8e357c0f885991e3e40040d28f7aa047408c99083c326254c86a1f9312a093445c65393211aa636bc674811f08364122990d11720fa0e741e1914d1ace359498c8d48a29b453450353198b3220ea8a6c1f1023e45347bd92d38b32369a83ec3950d324b6a820c08d0516121401080c5248e49e4200913308be410483e52478daa1274342929907921bd48e2c69f07294106899808d0516121401080c524f2410488bc3c9241941f65d38bc116ea2f2c5e9850703e2201483e84b70daa1a1494c83c927ad41f627185e7170e1fcc20d93889f2f13f413b80f08f0b15e4242801b137e00ac09b8401081a0084899828b09aa023422f82bb011e127c04c84a5018a45043c281df281e072c1ca943f241a0c4434f855d100a3dc43228f831f2e353a7c1c645109e351c9e791169ee33e0c42792d2900b3dac7b892c916de4f3c5b6478588be15e426a9133090a0084200802b003604dc4df82bb093e1294046828b013203148a081b30506121c0ee839d07920f0c7d191c52632191483e8d4f1b6630d408f91d30f0a20148898daca0fb41f46a38d5f248e305a98fc64517dd47167c191c51aa636bc6ca8db91b7630dc08f85070d5e0c4c8e9877f0e1a18146da51c5a38a359c60c8d49248f47642cc879b22aa3a8a8e2c48720fb452c7b44fa39f4641067de904122b141962839151238a4412820c1f10c8a2ef45eb929917a2166432a907c9f472f045ba8bcb17a62f842cc81f12082185483641dd872a50fc90681dd062204ec9238fa32632191483292f59a9e36446d992f51b6141967f38d471abe419460b5319a0464c4e08f864517de41a46514fa39f063e8c6a98d951b7236ec97ac11f13ad3e8e7f38d67183241946a44f8398f232b464c8ca11922047c2cc8f830c2a3e8a923d2e51f7a191492352e597822dd45e58b6120ca2f828a0c7011d1a1b64a079140a5a7359c60c83a3212d3e5e6c88db11aea141c7cb484f823e213c0d852cf8c8a323c9e78c829ee34b245b84f6b97822f2c9e78bb49ed3047c0f88f7b1ee63dc47b58f691eee12f402f845305824aa606d872ea48f2f5c5ea8b5f074608a24dfc301137d3d4e3cf83da937f15e4242802b033e07240e8838f0722064c8998f530bcb0aec92389bf0bc9292e2828f9693d74ed476849bfa4f21214015801b026e1004207840d08be27ac3228a4b09c6127490689bf1a9e35746a38d5f251b1abc95449bf937e364499c8f118a0e047c78852818d5e21da525c4b70dae1a9c13b82750d5a061ca108a4b0bba353a525c5dd1b224a046d849eba4f21214015801b026e103c20689eb093a292c34992daa04b191463a4feb8c8a325a525c6a71c3237b40d38e0493d709dc13a81870e3e292c8128a4e8bcb491c15d84850056067c0e481d1071e0e440c9913324f208c4242802b003604dc200840f081a135422f89eb09c612749068ca71fd635246a98d6703e216648f385e5238e1fc27f5cca7137e365408f9339066a46f43f34ca7993232846568c791922317408f859908363e8a4f5c4b70daa1b5c34286a704ee09d494c81870d864a0c65389eb0bba354a4f5cfeb13d5329e63c8ca7190d491e242838f0722064c899928d248d41962cc81f107464192964c645177a2f1c9518bb0a51b4a3415d52a383e24f3a949c11725014a36015819f0392074400d813704ee09d432281870e3e28ca923d279090a1004207840d08be2e9c5e08b7517964ce43f387e510561fcc923527989f24cba923c1f1248e1b5c35386ad0d96) (q (ReplayFast.packedGroup 6 0xe740e981d707321a7c2ae904921461a2428387d51b290b2688b887101821214200840d09aa117c1c9839706221a6434f819303a227642ae84b70592023c91781f1109d182e2ee8195222e0774438845f0f0a0e741e1860b21311e1688b887108be0e4c1cb832128364b94305d1590c8a2ef45ea8bd720ca2d7a0cac1dd0bba21c426a845f090e26941cb8399073a0c4434c832106521b644ec87710df60f3c05880c305ea0b741068485056a0adc20082310e56023c13a8277032a3f6430586451abe35643c28cc28c17352463c8d67198e16640f88e8f1da506563058195130a19146c88db11b5a141c99249859b2a281c6dc8daf1b6a141c357801e832b26143228f99194e35bc91f92470102367c0ca8f689adf1abc35b8dbe994f3c446474985a29a329a305c60b22b219144c249a583ba177443884d50326067ca0d802b065212141c980c31f8a0e741e790d31349282650486451a9d282681286451a8e4a8c69e49d18c8a36c24d2c45f03ba1354015848509ea13644d28d6f13a20c0401590410c8a3a9a4e8c301056e023c3229228934b35e48ac8d791b1a4022438c703060a0adc89884a50db2121434c802b0732195e1c985e583a6067a2eec1dd0b1221c42ee85e5262626940098fe527ce127c4e8865693b3127c34182b693a345c481549a5811a0774236858910e2066c0ce84711009265618992748af3215c2bc898d85c21a1242cc08f2681215642b802f1023026c15b480590ae0ad415b809b047e00ba2f2c58908da26bc1828699056e0e4c24f83b10ce240a22eec58908da077404691170df648341e386d9076a1a5c2be857900263f949ad91710f8e1774322898d139e3ffc49245dda2e226544978fff13b115e642b939b018907760ee84f90af2077484593470b1a17748a08099265d15e60ee908b268e16341458e8d0bba0724a1241dd90aa07742bc84cd093e127418082bb1fce3c7a2bcc85503ba1334242802b033e072424f91330bc907764d288550af220142ee81dd090a02644084805810201fc2528f0e83bb269442c8855268e0a2c2bc808100fe023422f85dd06021214062840d081e100488b84b705623f2436981dd073a0e340e683c30d4e3e8c356923113b63f8c4cb41dd890a00ac00d8137268e023414580c5222e10040ee8395062250fc242802b003604dc200840d268e135403f808d08be077c7bd88051ee219147c189d0934b21544d286d5141200ac2428f6f89b242a2504c9a5094a216442a941b033e179618081d101820e3c1c88579010217924d2c85510b20e3c1c88579010201fc22f85dd241a1214206840f080212dc15791b71f961b4c35386ad2462276c4e08a091e22265a42cd13310ab26940ce858908da11c41478579011a21540178f8b01363dba42ac8550c8a216240bc8170ab5426e36186a69fa307c40f48a909f8f426c3674f6ba3fe1b426bccf6b16e915562c786a90db21c04147808d1f8e4d1ca0f914f0b1e3f1c145828f1af244cc35486d90df6507c2aa93470b1e023422f852f0a621004242802f016603040918fd1041a19149678db31aea364464b8a910b4e07a483c52cfa89a4b3c0f890790b325032967d063259d51366b58da1191e07c42ce9078a88707c483c45559f8e507c2c786a90db21bec8998d79051e4d1c2c7808d0a5e14c42aa84010416048c017541f8b1e006c213809b27b3121427a84b69fa31354015832921a612141ca8a8b81820f3a2aad34709aa163c046845f0a5e14c424d84270802121401780b3065203f4091807b072a15541ce93d91516507ca218fd11b75510e0f893cf1d4a41d4838845719a9507e64c8a53190e07ac9e74a8b99223654a148a8aa7b332ac6d38dcd1b7207c42cc9078a35717848d586ca9af30a3c7e39347011a4f648a78d7890ef023443b852e9af33f1c1478d78a8370724106819f016600ac24254178b3a35aaa06cd83279e36829efc1f127954f1e0f493c29af3163c6bc852e9ed73dac5e54d79a7b24d1c2c7808d10ef10049e3802e859336e46bc8d951b761acc43b82c89ed707c47b553d9802e006c7eac19f018212125c3cfd5170d4f5e1be836aa78f03fc2984fc78b1e143c2be846d08e202347e380eea78b000c4af490f8006243a9e1c3a327594efe001895ca24b043c81340ef833a0a3c287858f1f1600bc04c8427096e14d40779124a77703040ac53b58056006c09a5391a72235921a8c39d06a10cce1898332a7531a3c2b4534780424d1a9d2c39d0dc54e8e28b802ea72319146ae53898c8a371a9a9c30105754d3635d83a30dc14d1e05e8484a66f13e438090a8a65b215c34253258c0e1ac496853218b1a4c4e380935aa5eb47fc8f748d591aa2102962c313258a474a969c6a10d36154a964c3a510594a360e88105033d3d9e36788290f021f4c7b35247a4ea1b4247ec8fd204d3f8e92385071fc54a063c191d2a4f30e748ec5247823e369c8348c2ea2bf50bc24247d58faa450e36788330f46476286dc1f1036142fe08f83349e233c448394ed587860dba13cc27304f20aea3c2c6551da915e62bc878509ea13642ee86d521530c04342509b9eba20a2839c507220926165de8bd717aa2f442cc8984a0132dbc5b58b7116ee2de42839281220926fe08f89be9d4f40246ba8d911b5a3a9c6d95009a13641cc804859d226e) (ReplayFast.packedGroup 6 0x428c746c6a913b3163c4d7484f89d2177a2f2c6a50a26213c2f28398925b0c8479a440f8c8a103a427c6a50a22144c7ea839a881f0a0c065892d0902120c26c840f13b21bec9828fd71ece1ab41ce82e50e2a213a207c58b081d2766200840d0a5e1b547b382e5290e1abc7e48f691f3124b626a80cb0d52117c2c78e8d0db21c0437d855513b24254964892d23de20a441987e523c63e2c2819105191d24b66c8892d0fca478c281850d0ac64c4e2d38d74a593128c9f351e38f021d3c2c784b70a6a023c0878331035e0c440c98398a1a71a8c1c950959b6632940f88f8b281a20cc8a890d318853a36065858f0d5251fc0658e8d29161abc324927516662cec0f8859923553a362c7949d1d1a103ca34428381961aa42c389af050540262c3850f0a5e25e469ac40113eb014c21649d18d16425242ac50f0b0e14ba3e3c6af0d6234d2141c645050648a414180cb0f8e215493a84870a1e161c2be81930d521914324889928fe2d2c4e793131675273e0f886af0d9e20a441888330e9e1fdc3d19027268217842f391d9023612f42d180cf25912156141907c8f8f0a0c8ac47c1881e11fc0168021003621da207c70120110a0e207828308da11c406585870d523dc4287857d0336064c78f85550f82191465147c193a2023432281f113de215c42a82b7064e023c1c99341073a1d4c8f1440f850611b423880cb0b0e143c2be819b1e3e155420787c10c8a1f1a402c32107820e4a3e3c08d124a20123e0c5870d5211b42388f710a1e15f40cd8f1f011a1f04322808d139e20123e0c5870d521b6437d850f0afa066c78f8f8b106619148f789f51009103e23685870a1e02343e38857056e128c29742839f46077406582831f32032c3548f71081e19143e08fc8a97f043c4bc47c183e21f048f5c64718111f062c3850f23d63ffa207c0cb0b0e1aa436c86fb290d0a0e7cc85870d521b6437d8f71290e3f24322832105060e4c7c5840f073a211479a87630c8e3442141c45f0506191c3578d2b0f82444aa5ec1f121f952ee2c3850f297301540288534908316643f3884123ce4d9e901819326cd52de2848b128e2b1c5436654b5879e0e4aa59c65329630b9434251ada35a47baa57c321073549be9378ae8a95b14146b854a58df65292a54d4a91b3952ae08c8524a953192c68e54a78836148aa4ec4cd293951a62429469265d52961808f66a947195435b86dea5a30c4c96854a1823221c2a4fc02d0535527627c8480a93707c47ff54999b8a19345a954978c962f4aa4acdc50c9634e2a49c0290535524614d8392a91719245a550d3a1a6522619083990f0a067aa43c6450c8e34c2a35c11714753d160488f44a8d3006ca1854658b1a4d6a851c70321461202164c19f05920e5a9f9d3f30a55517e2ce86dea89b10f4a26544f83360f242be869d0de95136a2686ce8f331e64413544d905e200c310542d8c0a509635f92c4a4eb191493a541b86261afc38653f58c9a2aea978cf270d0947ee1ce91faa41b31d43268adc8197032c90692e5a5ca4bc43268d5aa5e31924972cb19259f191458e52a38c922af284ed09d271d26564ca9150a4eb1924572520d819647a49068d8d248f370c3268b50a47f023c0d8522f8616118a906c0cb241a48ba918c4f90bf948be32292298c922d22906c0cb23ff36348f4d159236f2aec3268bd285f30c3417c51598c8a192455c5117a22e2c7a8a6c4e32283194c3425133809a029288bc235219b0c4c19750b3881a50b2851c30b1ecd426626c80c4a11741f45864d2d86420ebc1ca4b0d9a5a19343258b0c9a5b2d1c3278d2ca0fb191c3228649161141966d7864d167d4126026809ea083341c3258d5a9f171e243d181f11fce0f6c18882e51f160cba815c6470c8a3412804c4cd0bed3ffe1d192809fcf1d543d181f107320e4c0c9839d26820f6404782e5056d3f8e7e48fcb9b5e192c6924fc98c8e19146914fc5930a370a504ca0919413e8e32386451a5d3e66323864518d13e2e11882b4881f103c7c1847f0032088c059809f05713e0e20786109ef7047c9fa8fc69ee31c047b7c5850db13da60f88f529ecf133426c86849e3f14740ce857c9e23047c8334ea78d3e46726bcc08f057526961e286c50de917765ca864717a5032e0658d790bba032c4d28ea69e1f47c42944ea78bba032c75386471b1a370a753cd2f1b1b047c4384d79994e19143258d06994f34143238d5a9413192c6354a078b3a47a24d2c645023e21c44c2c64b1a6d21c69fa8f66909f191c63448498c8e34ba305c41f2351177606581dd0af32f4c3258b98894b047c29241dd8c8e19145ca40cb83ba032c25293e68593067c978419590921bd2065c1dd0bba4d1c04680cb09f21c0474686d9130a1a641c98f6f0af1032e0ee85dd10e2135422f81950182445c242840d0f0a0b243058a09109e074c0eb80cb0731213e1c983970d3e07442ae47d598260e8c6a6460b9a9235946a98c791ace30642cc82b2859307740ca85dd01821214200884f081a21c426a845f0c161f541644985839207341cb484f893e4f9a3ead1170f0a12dc04787d5073a074c0eb83990d3e157432290b30a0e14146b547d587260e5c34f819303a21574322923f20fa1a2435c90cc859307743c285dd05911e1619083c307250b260608485081a445c43884d50592))))) (q (q (q (ReplayFast.packedGroup 6 0x1602a0ac4db08954de635d937881ef150407b50e386325052868c471095d1c2677490d121d61c2485d50df97d616645f64ec79d8e437c22a90e29d1f3a3c74e5527a1e2443c36e9110a95b549ca568d4aaaeb0ffcab7557386e2041c353506d8d8e41b2ab8c439166155be18e831f005d436619190d88143013c050556d8182112aab5c0b1016619c2ab4cb431672165459750d9864a00ba82fc4d10a013f768538ed321b23f7440a905eaacf13a42f355658b3a35c290cc2cd01aa48624f1c9e3139616544dc55638d8e146419286a6aac314242d391f6aabf164c17652098d8e4822aaec15306d52a1e35b8c4694fb43c486b83d320b929ee53d8a870b4e29f2542ca8f0b2a2a12aadcc930b32326a080c10102061a9aaacc6b11b11532636691ef29914bb61d892ec88d745fc997846b2305555e2ac92fd0aa555565f88a530282321aaa9c0031111554635b8d86aa9f02c405783ceaa9b08c4140554b84ba0dc2a4fc0b1293d552658782351735551e1ff844caa8b13dc27f93aea53b136494e554387063bdaaa0c70527c154fe0a08fdaaa7b543419e553b87460f52a97c41f2a5d54e61da92fea61f1bf49875537a34a4242a9acb8d08322df2a99c26906e149f635c85a70a1249f436f553181661762a97c41b197954b61e3866b0de554ae2de86f6a96f141ca5b55298c9a2af2453c64d114d549e28385091a8554963268b36a90f0f1ca438392aa4713ec27980c4aa43077c93f551f8c962c129ddd4dd277554763258b10aa371c0c8dd83f0aa33169c59253678b4e4d9aa8bc4250a69545628393679052209c3f2915526ce1592a89c0d90e5d54463818827106245543fb92030bc20e740ef9272aa1f0df4938c70324e1235646a87628a8b1514413550d84820924017550b87123bda3d4c6c70f5154262cc8a8caa0f19246505505969219246e155038f4a1c9a5a8c64d0c8a2d42a80c5cb0de1494e06d9252a5a31ad49684b358c9a191459a54ff8cd21742967c64d259d4d1e9f885288d231b041898690908f0c849a38846a9fb1ae428485a724fa1b8a687c5a71a1d4a76046929ca9f70c4c08c8330a6ab4d5437154f986523f52a7bc41b1a15516ea2d85e0a9eb3a8c8ea90cc94f716642ce8a7aa81b1664a0653d1a7a23f52a79c41b087153c68f9881ca72b47749ca8330a9df1e043a254ed89ae1742a75c403085953a62ca85e0a9cf4c3422854e58aae156426d85d4a9c702cc2eb533f8d664cfaa70c0c10a01537e28b909aa9bb135c24054db8a2e1a9aa6cc19327b9535e0c987b8a2b7064c8ad4499873212641ca4cd38d6e334a8e0c3b52381535626b847ea9a7105c8d454d189c6164c2ef47a987024822211c7070f52108aa67c5930de953360f983daa9971b0ca0f4f8f82a63e3a8adc50722b54f7628393dca2d31da48b454c98d622f72a63c4d108da12baa62c4d70bad530e0018866a98352541c94c4989fa12ca5dcc6af0d6a1ac46244bad975a2f142ca8bb8975b16742cc8baca9530e541cb808b29295296044808b072d526626f917aa92b0c9c194802ea3830e5c1ca808b0d3e47029ddc4d509024eec2ae4ea79d4e507aa44c3b507d94f669ec84b4a3831bfc1da91c1072e521e16d86f2a8d30e4c49986a6a83f1bfc1da86f4a82f100423f51f1a3e215928f9c5030d1e47caa06c59d18fd4f9e188832ea6b7169c42e52c989ba1142951c10f24b549be2ce82eca3e747cc29a52478462497a832c3130dc2399c41f4fcb86420f141c94f6b8f3a0f6a586c2a721991f9e08a83348aab1674905440f8a861f7c3f340ef9ed60cd2065c0cb01de103c2aa81dd1f8a03bc2aa8481161a07747e594a503ba03bca5481dd292a03bc24084d9099a077422f9029141216648f7883b10560e8c42083211b7730fc6dac64b18192c362aa81dd16191556065858f0d5251fc06580ef0aaa077406580ef2932491c74690650d5e49bc36788310fee36d43268b2b166936d66ce8b2b8b3228860f885e08f8335fc3268b2a81df032c2c380ef0e02143c2be935b0f812746414878113a2193456993ff1441274661f93ff1539273e0f581aa81df032c2c386a9135e03bc0ee857903ba032c0778fc50b0e143c2be8fcb1412064ca5f902711fa27443a840ef8196161c354947f03ba032c746850f0b0e15f49df846d08e2121c0468db51b76128c07791b70b0e143c2be81932546491c93786af03e21b3c41488330e9e1e8c9a083db055222844e740ef8336215c07782b6a54732b46e686d110521d3ca5f90269b7721540654db58a1e161c9df8dbb1b7236bc29786af0d9a20a43ff846d08e2023420984a31b6a181430b864d04624a8c59f4ae98c9a2ba2951c0ef0571428e2cc94168bcb0e8c3b14283822a07a47ff41dd81960a0c0ee840f8b161c04a4e85f683bb103c0ee8fa2881f0a0c065840f0aab15542c785e52145103e0ee92a30196103c914c6a923c71bec979440f8c8a0a0c0ee80cb081e15542f292c91d1a163c29a810f212a371c6d88ca3293631027c5c5a70b3235ea207d22903bb3e2c20781dc9f17032c354858f28fe032c746828323c600a40168485018603047c5828f05914d1e2158392a3c7032c1418f8b0aaa163c0469347283e453c851d2c90a5d4256190948901fe0e627eac399072a0b6414d4f8ba2b2103e14180cb081e) (ReplayFast.packedGroup 6 0x1bfc36281431f6e25349e283e70d5a1a4c2af88510b0e1624367882910621e043e987f70e0e0364865860911e103662f081e30bbe178406c8013015a027c0328061109a23bc4b4920b23a6069c27289951e52469c73d41439f6e25349e283e707f6140429d86ad0d9e20a43c08595028626f4383c6c511f621442c389910c13047c8e941438d5a1b3c414853d0a8216547f486ff0b261a4c383884d01720074753819f0f021b1435688510b0e23bc189814323a6046c30448518dfe470a426c8511cfa2132383c7d321951826001816300ce018402b8389213e3b341298073103a1c7430487069fd31b1435686cf10521f4c8ce95b71fd20504a6155b791e221b4a41c3130f3d467634f80b9003a067c8ce4501929a0f9ca41899f1f6e4f1435695b70a020c4c41b925aab6f019403195aea9074f144a6915310521f4c1f3859d133e3edc3499483271e26742c389aea907043c08f897913390fee1f383fb0c3520de08f810f12f2260230dc94d0006520a1fdc3e707f614ee001894687f71b147db894d278a1ab42ca859b0a7623ec4de831322a608a4413878b06aa0fec28295b713210fee16587db0006151c10e870d07f620da29dd3c51f6e1ab429d86cf104e1e2c3ed85472b720c4c1aa861b25a156e635686c50d9e209c3ed8547087a23b27f4c6ff0d8a1a4c36c8587219623ba29dc06700c614ec7f455b78dfe1a4c73e49e38c3a0bb22a2c83b069615148a9499f929a278c2ce8599133d520e4a3859d12c91406478859d12190f9e9e2869d07ce520c28095218b1e14ba280c3e70d86000c4b2894d0d2602f40568501127a193c444870320521b64329858705da16644a554838d262764a415511a4fe481a1f3c6ad129a018c030801d00260d5c2c983e711c65444a90885eaa231ab40318061003a004c8d581df026e06221f3c94d07ce56dc0318061003a004cadc9511031e04d4434811f1f2954461ab85930d861ab41c4887f2a221b3aadcd5b906ad56ee0ef91aaab73077c2c986ad235556de4a683e706ae164c356806300c2007400981632a4304d4367952128f90f9e05e86c301720d5c2ea80ad00c60184ada83e710f60824a3e43e786ae1a4c34f806300c206240c683df07ce0e542b786d8ab6b00740098136a14f1b1c85355b38b2620ea853c3792895427e0338065213e150485355b180ca018c351869b06e156be1d793d6929b000c4a655ad8df650d2a96c09f05754e2e9c58828a93b4d3c14990d2a65f5274997548f86320dec19f4f47858a3d1a7b5c1651ed5522637f9488a8cf1beca964eb3819a3aca09cc58502713bb62c58eeca34f0174a334f6b836e55fa037c459007201ba181c2a9045a3daa179c30305e603123eec58b0c0115ae41a871e8a47014c8d381308873091415d43d9989610e41ec84f917fe303436888290fa6148c2b58c2529a6523c60c45238b0a162c617883d183110e61ec86fd0c02162c60c8439050e30942c28c2f0a122ffc29187dd07b217fc2c991f718894da60b08905863e0cfa21ccc4b120a4bfc61283d90dfa18042ff85850b1616342c98c2f1832303428493690fa61f9421c85250aca158ca13c1a1091241d29b4c6b323f9148e1ec86fd0fa61f9429185fd0b2616cc61784390ac6104c20b845f095e3032291c58d0a46105c60652f18b7e17f2482c3d90dde17fa480c6f305b6521c1cb8109033d0f669b486fd120a2404a138c1907b216cc2dc85bf185e309497886f30dd6311410086bd148a4a4c62552f187b217bc2de86fd120a240437792f087b34da41ec86fd120a2404378872d260a0b840e680c501da17daa13c3d90d5226329b4c69307b2263637e86d88f3f045492d46eb8cd24da21ecc6fd0bd60f64ad686eb0cd21bda375c3b507b317ac2f981df0dfa2fc44c69427260a0e7435686eb18961a14172879f07b126362f985eb0b0a162c60c898d185e1bf448289010e5a1bdc3568c4b252629140fd82010cd20312a13c5f30bd656b45f8898d120a24040e680c5040229142c58c19022e0e742c28c2f0a0e077ca1355ab84ea0aea4c6c6fd2b560b4c4c655ab8dfa56aaad6c5eb0dfa2414480820503fa56a406295ab8dee0b6c0ca53b785aa4edaad4c3bf077a0312ad3c20507dd56967ca8ed102ce3f6aad1c59923bd5686043808d0969567e044808d0b0156764109309095d566e0aa8559282a155a836d0d920d956661af86a6aaa31abcaa855978a0e14a2ab2c6c702a615627c5cf8b2aca365aacac32129b5564e05680bd0a01564628b8410aab30c8490454db8d8e536a330c6612ab1563eab58684ab1b0d8c35355898cce5624342558b8cce18f209cc5b1027156062719144a27710e4570455d889617542ae50c78112022c1cc50c1ab164452843d0c721ae0a847a15085811a560279cc1db07293cc679890c11e720a8c8434f31a10a0a7c1528f30a10b3c941509084a23b447489d513d89a2175a88ed13d0dba4472ac5d12d0dba44ba960d2c10afd562616882d50c79538605794e0ab0f42247a182a521ad07460e8815aab0b0c6c19f558383a204140ac5581880200baa3ed57d1ef251f4742557f81ea051aabed57d1d1605ac7df557d82ca059c752557b89ea1a12abcc40d08f955de1b8836d03ae056a3c1c783065d2a1e37191df150d54c60579530aaa31984aa854c5a98a)) (q (ReplayFast.packedGroup 6 0x23ce00b88f291f7020c0408f0491e700ac21648f183b2458a0e8c10503a123be023919691d7057c0ae80af002e01ea474c8e9193a07ac52b48e983e207a454c48e3899612fc2ef435580b601741aa48c785fa0ad2462c83505011cf639e80110a1655fa459c38924e122c623a933290ff16142d9857c90f705e443cc0fd02b921d60eb815e90df4bb44d092ab07d51cde2c3873690db054c0c7486581a6491403844ef897213ba431c0550499212eab7802f02420cfa41bc31b0d4d1ece08b852a8f27135c23e477d8d4a1a7c2ab47419ece199431d470788f615ea360c653205118b61c182452319186e28c85588bdb0ddc8fa45af86ee4c0a2a2c3050a7f1c0c1f7453b80aa4212275d38b23dd13967d1863b1f8911fe95a84cf0aa511960e4808901da48d2142d2a50509110e06d82eb09de1f3c3be42d781160b5c062443f89820fe421f43a9899a127c3ae809f003601340a4847e86e7198c31e42cb8b0e16ba12dc2e52a99036629d80d91f6e0c4c3608003278a1e7c433420fa14a0d2c8784147873a533a06cc0bd129a02e40568147041e03647b2838b11d607cc82e4147828e164c05e894d04b6218c43c890684b70df4a234147817a051ca61421d8df61bd20a3c057283e02e4056806300c20074009820f026b04bca3e40d99eca218a05ec0d9017a02e42eb894d00ce01940318135278a1abc8f7882722aa051c2ce87631f7644dc85d8fef1f5a1394165853f13c603d40e18167028a087412d4147a78a04d406c80bd0172175c4628147133e25e44c0883710e1051e001806700ca018c030913721763fbc7748fad05da20ec4f184c9088603d40e181670f66463c0a341358006259206cc057003a004c09a88e901b204bc4dc810f129a01940318a0b0d66496c8a98311062620cc48687a306fe0dd493c893881b304d44dc80bd0172175c06c910e8193032490e4135803a004c09b81350a7507dea46883e826b04d44cf80bd0172175c0fb83a9138602f405c85d71f7602b4031910f08ca21ec7f7814102d2241c1b9907888cb02f405c85d7221e14244a686b9021e1194483831323a61dfc8aa91c70e1a1b7c8a486030c5a194c22f863b1405119605e80b90bae25340c1837f1f3a41e21d4c1f70d72043c05c806700ca018c00e8013226e42ec7f7853f0a8a04bc0cf8163206a48943a09213107617b47e341f78d72019447188c70a1242ec2a288b1129a02e400e819f1a5a0ea209ac94d017a02e42eb806700ca018c00e80130c3604d435c81f711c644dc85d8fef0a7e1514458812f08ca0ea68b89443116507de4a693c50d72143c2c3857d0326043c033806500c60074009913721763fbc29f854511fa04bc0b1925b10760c5c16581c3262e1e4c1d44135929a015c4da86af0a1e23142c3857d0326043c032806303ee24640f890271ffe04d43a688f1062245549d2837483ef1aa44d74143a3a646fc0d5413586621e1c3a9902680af015c9e240d980ce018c88085411fb5015e06c8057116604d42c9894d0d5a050c1ab89190b3a24e436288eb0d9e20a43e98313132a496c08781f712f224520fbd1a90c2a24920a1c593129a019c031891f0b2a156c48c4057826a253442580570b2a14ea02bc057026a25347db8707028613ac35680d900c601840fb88f29097164c1ab414390de16542cc81428e0f04d402b84eb0d5a25347db86cf10661e8c06c806500c2058c0f983db05ca0e2c740810f2a9a3f1a275c6c70d8a267a02bcfb700ae161c0018d8d1281015e02b81f11299015e09a86ad129a1b3c41987a307b620c43fb85e701b6015c1eb82c3038e12f434e859310521d3c9a1857d0326000c39783e7892a4d021afc493235104d6383894d01b21ab434d80bd0172015c3678829104e20c43f291550fee04d429c83e7068e1b142eb835f109624ac49c94a310760bb44978653059e196c31d845f2292247c23a89110bbe178427581b926510d7e1a386ad0d9e20cc3d1806500c6018443283d707aa077c1728fdd06be42ac76c88151fbd21960328063073a0e041b5485181b60f6a1f3c94d0d5a1b3c41887f714420f9a280c2550c450f9e38380d90d5a018c03088b311d607de1899171240a496a09ac6ad129a1b3c413915501b21a6c056806700c6004c09a85010d860f9c45988eb125624e4189855b29460bb449786530c764d3c1ac9171013a07dc92d43e7929a1ab41f345018d5a1b3c41887f71442246209ac0bd01721b1c36281350bae1402383c7070d5a253443a86ce8e0f253406c86ad10ca0f9e36788310fee28820a1c87f0d8621b209ac6c70d8a26e206cc94d07ce4f140a180d9026a1c1c42889b9139621fc2849153267e209c0c987db236a34b448648518e0e04d405e83e7017203642eb8143129a4f14280885110f3454c43ac8310fee482a428c86f10ea1ab434d86cf05da20a432986550fca21e48a4884d88be18ea383c0bd07ce02e406c85d702860e24887450180ce019485d913713c626b209ac1350b0e1a4c4d744e580ca018c85d834b1fdd04d605e83e7017203642eb81431f6e4f1428086c9026a11961d784e4826b019c032806300c20074009813521763fbc77491371f5a059c23245019b1a2672272c06500c641fa06cc143278a253406c86e90d5a1b3c41887f70bbe0fee271922e81b302e400e8ea7033e) (q (ReplayFast.packedGroup 6 0x29cc08a8ba4abff037c051532b809e4b3292ec385067921ee43d817924ba3b640ac443f88aa10fa3d6c07109761eb221fd32b087d489e02c82c1244d02d605580b50419482612e9208a747040c9d1555d8702097c1db955cabfb4a643d883929b8b192c3238dc493f7012c4fd41c981fe07240cf55fb81be57e6025809ea9df04540b694ef23a557de986844cabeb23a4105905cabe7198caf8c6c30df61bcaa2dc59928b557be327864b16654f2e2cc93cb0ac950e632082b909b250e2af6cf8b1b7957ae23a92faabd3183cac655e785260ae2af2ca0b1319578e380915cabc31c044fc4d1d8c96191468e5353848e4d4aaefc6630de5475686691d526993b560a783211da94b9e33392e6abbb55bc1a155db884e10eaaecc5af00a217b21a0c31906f6049c1a055d783d24d82591cd6b0c9a2c8a024c05100920632aeac31906f64822616c6b10d5e30b46d255d3848a270a93bc3190b5e0ddc93b83ea9adb08042ff4c2d8d62364c35886b5185a1acc6b695d18b721bf44d255cf8056006c0975099811a019416f9098a9db0754a7655cda326175aae5d12b08b23b82542c6fd260e2a14062492b925641729b3c50926cd572623d863aab8f4e5c1ca55c583b6175aae1c2930c815706017860f0532563623a86408497092c0968342a7731b54257924f09694e860e492b32b090db6351869b06d94c1625e81c70ff14af617093b8a56703fc0cf521381ae484a947c5612565486e18d8342828b051490d928e8ebf15bc0cf44ef807213ba038c45700e113be22c84ee8477085401b807104761d7c392524980ce0314013844aa4270b1492442dd8976114c95e426185ba098241cc6f10d3618ea083c71d251d01ce19281072b19001e3b692230f6e1c74220800700e51ed622992e882c3075c0b044cd83720b0c3fc43f588064e8206ac3f50c3a1ed4909943c80e30354038440d89ae1032222c49b09990fd630e83f509921112278c0db097e13c441c82eaa4cb1bec06286eb24ca4c12adfc6c50df60f143798663108d44aeadf8edf08ae44aaadfc45308aa3b9aadec64b173956e67e18a1f2a3b193c53452a58c9a54727e1c64d0c962852777ceef2af13bf618092a49df3481c3cc82a09ddf1934a10492f925e3bba151d15118850a863028624853f0a84151829f1df90a8677c82a11f8556de63d811f16ed562e3258b0e94f3510c53c557f897a20b2abcd579022a045c5585579942e047c507415782ae5042ab2c6fb1db11f36258908a89df03543e684ee9333266408f88e0a4c3498472f554d809604daa9ac053026d13be24484eea76f4edc15c50ab809e42aaa67c19b0f7152361cc81d3072552160fd85fea8d707ec2fd5443823e51aaa1bc0e30956417a985c301227708c40a44f618c9a106c89d4f498baa02dc06240e981d24c2a669c64d15b1244635c8cd28adb19343258aee894312842b689109197141c08b8524917b021c0458f488f2b232c45e88e108c2023404380890f2a3d847fd81a71e153d86046808701121e547b053b7802a00949db54178e064f829fbc3df294926764ce8ea2a76f0c0412652c1811a021c2594f7f8d423af205bc0b7016a023404492c09d570a8c1508f7e9cdf022c04492ee9cdb1e048664969a90a25a2735ce6d1d5639ac14f8e6e9d570a841518eaaa71b022c04483c5295d3af6046808b0c813aa60458089271939b67368ea9054a3af29d2c5150b054e2e15782d30732074c0625329a62e0a3ca605317805e0674a5453038526052496cc2b901c2027a952c24505694a2e2e192a0862f0c5c0888330a4f34a2c407526188ae395a733c7ff1cce1a3430b421b842a086c19752358c9629b2912c64b195d48763258b92a40b026415d47cb8f9601ca8e1c4a9266146d6302941a80df035403751a78406542a8cec6d70da607ec2dd85faa32f1b5c36985b709ee17da8c7c6952b15458e065857aa0ff1aa4355953517453f762e5930488ff41fc7ee86930d2e11fc0624a8589fe2a1289bc11f1aa943be3228d64a197047c66450bb94b604545be50ab8d52498284fc64b197941fe3498697039e072c2ab5079947208d454f506d8c9634ca7f4c64b181d3f7e3258b9a9fbb1a4c34b806300ce15627e2c64b19613eee3258d80950b08043004a7b94f62a1454c4fad870649c22b9c1cf03923a9a242c3910aea51a2206c40d0ae612127cec3b507d53dce14783989ecb006496c4f5f81a64a3a79cc04b01493ca607282089e0b41b40174ef189be4eda76cc6c30b9a1bd2766c1d51e713a2628a95789d0316242bd4e7b80b239ea73ec315066139ee02d805f1d110ba6174928e993b1434ab24a578d5239f242ec59910b9282e2c2819e940714349ac49b9a6ee162c49cc0530a5d086628493f682130a4c1cb83930d46042410c8640925f26e4497893893c70a94066878e939703fc081857c93870de498149bd89f243ba4dcc1a712711c4e2648712936b133c22749ad8b1e14da4cfc68f0a8d2676a2a90fc930317dc07685fa92d33bc47b981a31ebd24e678a81a11e0d24be0d28ff6822700f415281131d6524ae76881691fb5249676481691fa5247e014812e9233009c2164915820204ba488c4d7286d24362c585fa920f157c0cf42e9a5220ba247ed3770e0a162c0c885fb031214c41bf81d9020e0582266c4cd282d) (ReplayFast.packedGroup 6 0x510c53c81151755531e011812e851b0a3431f54798056006c09b545f80260074030945ea8e350547d254658b6e174aa30c64506bd07de371811f03ed517e09b818ca3e308fc123802ea01f14344f3500583561d443a691bd238e47c27fac7d327d93ec67d88117022a2ea27d8ca77023e28e277cc6b11df13a4e8078ff5200a3ec440a8e92a89f36346b3544d94c21914531543d8c8a331aa1bc6451a7136f66db8db9294636f2a13cd8d1a154fd65e381f116e54e96652864519593fae7f58c98a6db16c4990405780ae518254ac8df193207a454a4497892e06c294fcd8d1abd49fe0c9936ca4a7198c94545e38bc606c22a1c5090b4e150a911cf8b1b5547b60918129005d36566c886451b2911162c38444a38703b4a1348398d6e20e243dc0fd10f544ae35c945e85431ac415048fd840623f21d4c0e3075113062609478a2331c0c52b47b589761ed2616c5db185943fe37d95de8bd317a4a1b50e38b1e545a477c17711dd088e111886285af019416b50d18db655423b5c5870ed53f763618fdc91f701fc47d49b98a1a26e27e0c0e3238524061e3890081ef131c07b4a87a4062a1a7a3c3252ae5333625f925297c31acca26401f8d62007a15fc4c9057d2f7e2c490d097b31aac87146618d5e19825e5c589298d17262e4944e83bb189c0ee4bc1999a338c2ce8cda904b11242d684b29027037c99847cf81be027a3b6c57729d91c2e02891ec89e304bc099805310a90b760fc83e883cb0b740f28f4285bb085400692230e3a0b3401e80711da2278c13e90d683cb0854006876d0f6e187416e90f903ca2ed488441e5842a00343b687b70c3a0b7487c804f17821d9c3bc87cf0eca0b34264805f07f24a7c4098ed121ae037441a80db1e8e13c4385882503ca41725e0c61d08612ed60278401094610b2385d19102f63e547ed804101ea1c2a409c61d287a1db43db881304fa3b423afc1d501fe1d7a5d3c57723052e6616d863726911eee34e87ba96eb44ac7e0912296c351c487f48df83d607c4529456582564dd21f3d11924150d7e2b28bcb07ce2ed41af8be10b3a49fa1afc5651796237c5ba8bdf27ea0f9c5da86b32356164c36588310fee179c37d94e9178220a43e9874f134a032c5b093ad073a1bd434e91c50af6064c2c3858926822e9c1af8b9887cf4fd45ef88df16ea51941f38be10d861bec9fa8bdf0aca2f2c37a8bd90b2654421f3d3f517be15945e588df16ea1b6cb1191ef24fe20a441885990e9e1fdc5e08515019615ec9d285890326179c1f38b98a4ff2f7c9fa8565179649fc8f753f591be2dd42b281f117952f4e0a6818695771674b124a3787125222470c37d2c1520461c888112929237e5e9856517962f7c46f8bb511c22f842ce95bb27e923865ef88df176a15945e5870317b2481c41487d311c216545e08a57174e4e3c08b83b5116628da470c56517962f7c5ec920710621fdc2f081df27ea0ed42a248dfa7ea2aec3618fdd11be2384b1585cd23761c0cb1481df07de56a437790290c9613f45cc562ba9962aeab14cbdf15761b0c2b28bcb17b2481c41887f70bc2164ca0f4abbac520e2455d81df1dfe4fd255dd62907122f7c5f086af0aca2f2c46f88e10d962f64325864d106254445cc8abb0fee16644598eff0bce2f040ff84e328564af4814562997be2f842b28bcb0e0628dc0f58bd90c9654445cc85991782295c2c48ba702661b6408b8e04ab772f842b28bcb0d5e58a41ce95bb0a8958a641d8be0ac4f49fc8a956238b26588aae6c1cf2b9958960f8899cac472f7c5ec856517962f8490382ed1062194c3fb91ad07f628845ba562183e61782ae5c3111039525e1b7928d072926362c6898c888b2154222876aa8cb0e749b0542789a64af28b4d16913cd48c62bc870103f6080437586f10d26578a2b2c5650e02525ca328b98a36f045c86145798e02163491845658aca13e42bc45658e0215943428301236d1596b10865317be164c2c5858d0b0a17ac5d38b991782141cb118bb52b9620a43e987e523524e3c8a394270ac9588e2dc8be12abe2f7ab10c65317be164cb108bb50b720bb45f056218e02238446f8601039e194c5ef85930d664dcc5d382ed17c216cc374866b17822a149498a36a6e7162c9b9561f8c0a1882b0ec09908d5572e8f78be10b72454c5da4fc1ab9644d277dc70326892ba63228ae89073181c32a86228df306ec0dc883a8c87047c63e45c7818a171c33686430daa20e2321c57f0af61a7435086f9071e190a14fcfc1053e3beab0dc50f26ee16c498a84450bfe208440b51698bee45a42fd5619828253ba117c299045d585e1308280ac2b074c1e756138c8a2beab08c5992415070628693750a5e014c216802b080a0ffc2a9855903b205e40ac81c11e69583e1d7832126e158361da960b9de2507ab04c1ff2c013e7637f8f9cac0f14549af4f5b8c262072343c6030d0e3d6c31e4171ab1a1a84458405b80b601640b85605908a1b8ab01cf190c81580618483f0aaeb05a473c4fcdab9e18448dc8019025d168627385a123593e6ead495650dd53e1e358925e9de31bfc1f683eb1de21bca7acc0672ae93b767cd8f911eb23a147bc8f571f0d3b6e76e848d1db53f06047829f1f820a947e6403f806600f401f8eac974b0064014813094e7014c9664a3594e6045c08f8a3494e7)))) (q (q (ReplayFast.packedGroup 6 0x42ba001c13506164f14033801d00260184010812f0176000c06c402180c200840318057289602b2031c9ef0269018603395590026007409b806300c2517cad288bf10be21c443440678042019c09a83830e0a0fc435585f480cf008403380ad826a3a34ac94067826a0e0c2758021114e253409a84e32a86077c2f387f510561fcc3e992070d96255c4f289910d12529a032c58d2a81008649e802100ce4f14001d37700c204d447e858b015a04d403280630006530c7db8947017256bc47640b98d66520a056d5410269019e49e80210b1604d4382801d0026180410190ce80af04d400e801327f9008601095592789008649e80ad0042015ca2e8356804302b449e806700c60184010801313fa0364ad2833f10ce1a945ba85310b1e10b2056d3c5015a000c087806500c20a0411883fd11da4544414878106663edc27581bc815b24f409a806500c2000c1408231015a02f445b9447132a23b2056c0b9015a018c030812b041224ac433493da78a55644b2810f127a000c4a090c3128d24f69e2955912ca043cada95531282429ca3b895111da1ad4365864b0c8a20a449e895d0fa646c49f6894aaaa7019c0309552aab304d4001838906fa0e0ca6188ed116e4f5e35a948292cb018c030818d2ab10ff609a806500c64f5ca2383fd073a56cc4b2555980ce018c03095a510ce554ea3b8b7480af015c05d54738b26138c8d74229827e071c114506f88aa41ba275c13500ca018417e84eaa89704d403180610406063a9dfc593228d4e1e18d9636a703164436c53658b0e4e1a878c6d50d093ed61ce962a9f0b157c23e495f810a02047da488987ae12f406d82c3038e48f4327872e837b25443269552826b04d40018956826b4f1409a800312a104d68788135111206f41bc895f00064d94325893c92bf257c05c80ad00c601847c2820728f904d64af80b9015a018c030801d0026081c09a53658d5602e442a9521135a163c35292b30db21bec24c48898c0a481c41487ff0826185c32686450462000c444895d25030c040a450f1a986257e0de83810006257c0de90f1000623b400189510c9a222418091710c8a4efa8b8d13b132943c61c38fb6a08b411c1a58fbe97b346ac4f3c1472759243e1ce90a080af04ac02b44eb848a0a02107c20f1fb50ff6033806500c61eec9c0425b8e024f820decbd9017202b4103806300ca06f41b5839d03be243c9e280032ab24d944a341bd837a41140ef93c50006243c47691710006454412d93ad278620a47db839d12ca1f4c97f9585128e043c9c741bd800606f447690f113f906f60de841300ca018c3dd89e722e106f648793c50006019c0328063037a0dac1ce8bd907fa13ac64e89470d66077c9b144eb87fa06f403184eb27890ff61fe8bd889d74114275945e97b3018c030928089d756c403180650f76000ca258bd90d8a251c2758964a503063c49594c2a1e3043c9e286b50256419c7db435780c601840c3871f2985096e35a86cf10521e04032806106260cbc12d8f52837b000cb2a904506ae251c476890f00c60184878839d037a0504a6191d1031a063c7db810f03be4a02878c0631fb643c4032834b21490d5e00188ed278a243ca398965074656cc1ab56558042004c290842f21f155660329558aca7162c2fb5651a8f61a849af560d85320e62b04c50f021543ae1da94a52c1927be1c489fc914f229c4f74f598712582218fc12b070a27f4754831e93fb0184031818c863f04ac9c289fd0d4a14cc02a8f590a62163c1c2831f0e361a7c8fa90eaa51f33c43248af8a1d7542c93881ff04ee06340b0855320be460491750e78c96349a86ac4f509fa3d22840c65323a93e6e1e695649eef3e6cad495f09e370f1487f41a59e3606940d18f769e373bd40d08f1a975f02248404bad975a2ebc5dd40cf819e3d0406d8f32819f033406790d4a037367c2cc8db09fa7406c7e94f0b80fe021478550e59b6236046ae93511b8d406e87290e121d6439c874901b09124a3ab27c58b0a6d536e8a785349e0b536c78240f7810203dab26d1ed0a65592e18c837b06dd147628e851b005d592630081cf0bed591e37e872d0bf6470c2fb5645ab8613649a756438132490ab20c4ff0d0958fe30782910c79490e14982b68f6b067c1cd410d833a147408647af8f6a1ebc921485b8116216a5d7cbcf0b4e2eba989d3131b6558f62cc859519b158ee306860f23d953468d894d126bd58e635492f2ac6f0ed41c95157a2a2455c9a6547181961daa8bed47122f90d9e1b38260ac6b14542ab563395e6284c561961915593dfe7bf959e897f12fc9544eab9d563bd2accd49509313bc686c959881a300d4068816b00d907968889089221644040f290a486ef4fa41dd83771de158c625980e12c5f12cc03584aeaa0b5414697958b8c9e2d22a82c64d2b152d465a895048fc314242ca87e0a577048c192c325257558b633186f0ac571adc2cc86e2ac53192c68f56238c0a106ca0153f1a7e24fb2155cc9d0556280aaefc15307024dfaaddc1b1058648e67599239249555ce2869375193a47b41ff852ea8a70f6c7a9879d0d16514aaa8c6f50fee4f7e2c98a20a3c34f7c8f055178c8e2e5248cc015123153b63f9879d03e647740a385e0a48b07a41eb41578b76055a037c2c101b64914037544387ae4a1e94391ee94f3) (q (ReplayFast.packedGroup 6 0x4212867c00325d9432e001956ea187000ca914fcb800655127dbc00321b13c9e001951a9db7000ca864d6d80065252677c003295121de001887699cf000ca074cdf80064aaa65cc00327552ff600193ae97ef000c79348578006215a5ecc00326692bf600192b49457000c8c0496580064ada2dcc0032375031600180c4805f000c01742198006453a05cc21901721bec2dc8cf3134a19343228afd1f6e25924d2d09f19e516e6001821901721b0ca338fdd0df616e476d864d0c8a259433193e521fe0f2406284fd0d0a0c1c305cd8d155916e676d864b17ed0dee33182931455086630586fb0d561b642c4821901721b0c2dc837b129610e44a6437b843202e436186ab0df6182c36c85890b720dec32689e515ee43fc0f8839d078a4eb4561437b8d861aac37d86d90b1216e414e8439134a1f4c3228cb919be07c446593ed289a043cac2837b17fe1ad45ec49a58fe620a48a89207134a164c5108ce68b7333cc6728cdd03e216e42c98a2123c21fd40c9882b2002433a305c2190172182c677856c934b1bec4d28bfc99df0c6c35586c30df64f842c885c30a2a4a2c37a909b2846160c1c78efc8c171aac36186fb19e633940f885b90b864e022dcc6fb134a33bc5fd86b117b102e610c860b0b7202e494d8cd6817314147e58ceb1712432c9c78d6d0fa6164c05c4fcb8c9a19144b294771f8b198c37d934f05261a8c34d92fb07321db437845b98c1616e47e2864d0c8a2bcc21c8cd49f8b16e437d86ab0db2162410c831b0c163f146758ce10b2a4784326864503262bf49b78cfa9f8b08642dc86fb0d561b642c4860b265a1fd43268645197207c4a748af50872337a65ccaf7087233a24b0d1db29d1182e2dc82190df6430c35586d90b124cf22dcc5b912c23f14282864b197a2dec8a989510ada20a4413866305261f4c9a78fcb1972182c301941a98ab32f452c94a116f525862dc82191f8a0c6c35586fb0c9632f465a932d03e21fd44a8856d29d21b64149936f196615c497d495da9fe1bca2dcc21919e633946688cb7265a1fd40f88a210b26191c86a8cf084331bec10c8c59132225045b3811f0b7231549c787d90f12474c5f286c5134a4c1c2d990af19a516e6001894109f21b0c7ee85b925fe0a1ca3385790792198c99a80cb22fd250635595e28433434c4a0945f12ba25845c490cb0a52335c28282191ada16cc2de90af129535b637d89a519ee50b46004219997a21a410c4529800635b210cc6fb0a0a14a43e887d9238e1e248e98c010d8a0f144d290ff0b2616cc67d821919c12576869945f132213e42c6930f0c9a1914a3b895d12c951de5568a4b15e5517e86986ab2bc626425acc2710d0928ae0de86f093231bec4a8856d0cc6219c149934f037a1a6c3784941a8be25045328d8d14552506a2f90d30df62d644a0864d13222bf25acd4a1236e07a45bf85b925fe26941ce93ad16b1517e35595e321a62504a2ec64b14b12506869864b12a232f433191b71281434e00186fb12aa33cc8698a6128ba430c6b6c5b925fe0a1c1e486eb09fe35b2a2ec6ab2bc632dc32793fd15f1512e001831b0d863f742dc92ff28ce0f24aa28d6d275d434e8db81e919a216e497f89a5073a434aa23c11f022e28aaa1ec60d29bd0dbe0e8836ea7fb0c6c1c38a00a78b0c841e295dea73f1e4c9a7533d99e631646688ce519ba07c499dd4e90fea4cb6359933ca53736345bf494792a2251a5fbcd8d16f5182e5fb860b17f14a3e33186fb21421bc434e869b0afa0e3c1b951e58c9e2be286ac6630df64284378839d0d8a434e9d68bfa92a3192c4a850c399e6334431790c2928f251c65b48678cc616cc1fe886721421a741b9838f10fd21d61ae887487771b141dd50cfa2a22fea857c00327f613e437d85bf10ae1a14331961d0dd542a63268aac9e3333cc4a5c64d15f9127600193e3060a198c78c8463232a13f427a849d2b52252c31d50a792ba50f27dbcf190db2000c7ee86c30df6198caf986f10602076c34284fd093a4eac97d4f1980064f9433186fb0d261a5418090ff0de20dcc3a0868503b60b6494d44398df61aac33183010d0a484421c4edb9b1a2e12739c9e5251d27beb1789ef013927f62c684f92642180423580df286258bc4f7c01b23052796326961293232574322896586be363467d495d89f21bec33190a891c30e749a243bb80060eec470495780061bec983933b265906f697d81bd06e525463228cba929b191467d494b8d3643fa4a3c64719e10dde00186c506ed25061438cb0927b109447ec42710bd23b600188b103364d7c23a8589137a46c427e90d525ce0a5c31f48bf800622c40ce935f08ea0e3cb01863f230213f404b8852916f0a4c86995c2914f043c90d4869999254bc679470780061474383802e90cf16142d986a10d3615ec31983fc90bf000c21688b1033a57023e2c7930d4d1ebe0f88a5e8f27000c78c4721800616cc9fc964707f91a2639087c489d704841ab43fd8b664e7a1abc0032a790cce3b6863a837b18343c9414580061bfc8dd866321fe0fbc231869b28f6461209bcb7b023e32ba09ad41f0d263a9c0ce819b2bc903661c483e8817b16cc37e85fa817704ac4bc40b98fe62882056d1e50bcd019e212952080c7034c0a240618a821eba02bc0fd02b5008676d8e72803b04bcad2401388aa) (ReplayFast.packedGroup 6 0x139e2f384ed09ce48f2b05c5bb22d131262c78c48ac07038c82456018a1a163c03395e5a3da4dd2aeed50f1675520e35a94832a55570635786e0ab33566415a55b59282422aad9c1bb24b13c9e1c283b3219e07fc7934a8587961bec362858b2aa62a12971d2c925c61bc2ad8c101026156be04c84b2a6371464acd43cb879619acad653018b864c6a81ac51d0af5259610c903487db0fb42fd89650c0140d68f6871a9fdf162c26f85f69ea316d42fe41578a1a055a53dc4ff09ee4c02064c92b14f63d447748fef019240d20a7c14f07860daa5c7c32f171e193c55955a994f6443aacdc6c72b352a4e0f481f11525569e323835ea9ab535406551f9a9c247e2accd049056d564e7688f9502d64172ab9c4d72c5d55be27e84f50189558e05980c1041955668dc8100aaa71b141e685bf0de947968f28cb6aa8b2d2c3278d30aa832c643278d04aa7b193c65b552f8ca656b2a95c64714d1548e8a9883110661fdc3d18146a41746e4ab141479442051c8ec48898d9e20cc3d188310fee07cc90585e711123d4aa8dc64f15c9543e3278d22a24b1ee4ac28193224954363278d10aa0f52a4b1754ff8a3a160aa71c64b1a25537e149839d0725536e1d7950ea9872ae46c68b18a6274c4c6c854c1815e02cc2ea54a9815e538aa4cc6a90a1e1a9aa4acdc51a6151dea138b9ca8d70a3c15a545f80960aeaa26c3c107860312a16c1d10f7121de49c8876a70304b49c054238b1e5064298852f084a47b2a0cc58f0a2208648f684270a6d503e2eb81d50b01501608a81e91ed94fa62c488530af6025c28e436f86420dbc1ca532b895e4cac25953c790ba351a49cc9390a6146be3578599235d4ebe4dc842d201d4eae6418645190d4e8e5749334a67b143c99e538b858621940b94e7f897a39fa9c3c20123c14e06092802e86eb0c841e2837503a250fa390c5850e414d161ce88d4a67b1aa4a5d92caa66b541c572532d81fa0dc27a3cf472aed0d061248340a65307c498bc59d2c4d4c3e9a694b32a754ad61029600a3330c6c8cc8383255309248d0958524e703fc098525d88e64ee2923c313248d489686790d4a3930e247bb51698a1a162c8b4517b873a077c2a25169a2d24dda8b5c203220d036610180d88b6316c4b1a51078e0213e42c68600a1eb31649e38a60999f2f042cc85a7199d42be2c98578a14f162ca09509f91ba586a804c11f24b53dde382940485a30ed487f941f05a245ec0ea854523813d0619081d507293cfe9468374890b0ed436293e9090a1fea199c6632be643fc850869f0d360ccc1ca430f861e4722798d639213d121624293929cef162c38d869d1ced3a9e12f82e29cef1bec73b8ea680931bec02493732c72295c79f856d1e62254279fc6fb0092295cb1c9373196e193c3238af919e23cc67e286c306f53a9ea338a849cef16fca354e758b26589a669c5bd215d33163268a6086f71bec1bd4cc190ce16cca384c53a83215a25f2c1eb2c312d9e1c4934493230a4c7f349438a1246d2492c2190a611fbe4e584f0891b172c06244898fde249424684891e75249687a84931e7d00860108e770912124c73a47ef9e82441c24790f68f9b1bd4a4c86f28b8f16548d543bb924a414a184c4e310a50516804876a81731bfc2df83772b4e1baa024c0b900920ed4a5283bb0b8e1bfcab28fdd0b720fbc06f81ff2996170c36190eb0fde57cc13a8fa72382560c2ba819f0ab200aca1d404981720ed445980b9076a1bfc024857324e5012605c8943076a529437f830b07de464c10480df01da02c4184917b028a02e41da86ff06160fbc0ef9271294a0eec4a1804904ea3e9cb1991c11e621db414d8019005a10bc3e64309928602e41da86ff06160fbc10480b101da037c938804921423a9c0ca80cb04ea3e9c14d8029033e214c845404980920c224aecba50685250e05c91a712850dde18786ff06ed250e05c83b5294a1bfc18583ef040a07f437587178de61bdc349916a8b8f3f747bb43778b721baca9542d1876a1bfc4ae941e855b0ed4a52838500921b0c95a4049876a529418d8377270e1ee41c2925d272e3e74a449585055a012410f82d103f207fc09081c9005e0a6c23d85c686130ed41c187171f3a5224a678309041124fe2ba819f065251a209ac5b302691c5e1da87b907064e84a4440a381c2028a05cc0b918a6330c49f894319921c5c41888330fee1e8c4c88cc1244a121c0f88a2123b20f6c2f384bd038e0b0c95449918172330c4c8864d214e2bc238bd207198902e605c8c5f0e2e36345b347178172317c62c86fb0d56192c62886d90b12315c66993fd2ba629245f291510e2e232a001c00329b5216e001885a975f000c5d7451d80061472875c00321d53c160018f04a5db000cb2652e7800658ea95ec0032ae51c2e001870aa3e3000c8f851ed800647b2778c0031de14ade00195988b8f000c2e351c38006470a95ac0032c1548c600192309023000c40842f980060be2955c0032c054a6e00195dca517000c9d14a8580062a12932c00325cd3dde0018f7687eb000c1fa453b800614ea8f0c003257946ee0019264a303000c9c5514f80064ca286cc003262d3d260018f48a12f000c84b42fb80060bea86ac00329810bce00182f2a1a7000cad4446580061192437c00310dd212e001884a8dd7000c37550858006))) (q (ReplayFast.packedGroup 6 0x576174815d091a191432c47c18df64f8232cc2450d6a29c40f48549a436043cb35448da04a0ba60ae848d05d2057424685490c8a3f449e1948b0d56478c83e4549a746123632286b50d9620a43a7824506024dcc15d8fd1011e0d2645381b082bb0574972815d01524e8c32290f523d21ad436588270f1620a43c0831323a60d5408793770c92226cb098b3a82bb1ad436588290f0205743228ba32842474a0aec6b50d9620cc3d188290f020e2c354815d0c8a0d242c7848d146607a487e8527a8fe2f5a246d0cd046205021a4d4832a2d057632c86b50d9620a43c0864502b9057e2e6848c82bb4ffc5b9414186020572054c0a902be050460c8a45236e30920a0c15f0282149c3e0414186920914611815f01521b2c41487d30282149c66a8d7f0836229c29545278152057c0a08c230d9620a43e9852714c6432454e45278152057c0a08c230d9620a43e994068283308c36588270fb61e2c41788031ab629d46a08cc71ac259cc21e961f0282152432986dd073a164c7eb8d668693057c1af80a918461b2c41487d3069230645ff8a45184a30fc08c85050836149a1a4c0a918461b2c414878102be0d7c94191d282bf308c365882902be02a43e983490c8a290ca038c208693191460b423b8a0a1ad41a4415f8476057c8a888290fa619143248a1f280e2c9a11dc8790d56057c8a8829d048a0c0415d89d12bc64844322820b1fa208ea4e8c8290fa619143238a69280e3442475c6fb0d0921e6054838b0c8a595a0afc0a925ca057c35580a9053a091418082bb2056578c908820b0c8a59e411d47238092332a0afc0a907161914538815f1a7919663228a508693181c992843d0c4a0d24391415f82be23aca9f415faa7e057c43c81cb2b25085e5b98c9f0c0e085a280c6070cb21402462c219051e51023b7c64d15911d663228c82850b140c298415d856a0aec8a588c4815302a456980a902ba094c93a80a902ba094c1c58285041619147e8905c850b02a40ae8c230d9620a43c0825310661e8c413915520fa0a14303870109f24c3c3ac91590c8a4b4453f8aa10a12330454447598d9620a43c093ff22b10a16142864515350a169ff864517a1094e4e8835e842f20a43c0882723e6506a0aec0a915a64dcc10b80a902ba191499a415da6e6085c105832b0152308c36588330f46191c83186451fa241741ed83d704da09fc13a90471d4a40fc129834b006e08f40898fbf0eb23c740ae815f1e5a1dbc00b80af050a412a831c20b15264174136827520c6502c0ae4217841602a461186cb10661e8c54a905d04ea09ec136827f207e414c8238ea501a6085c8258f2d1f7e55541eb834b15a53cb60ae815f005202fc14d42e98c8e19143248941161102a6054838b26e6082cb3c905c81530c0414e832b048a3bf48a582bb106a4dcc10582e92cf240fc82990471d4a0b0479680a902790ba61808efd22960914a05815d26e60aec41a820b053a59e481f9053208e3a947df82c1069655f49b082e8aafb4dcc10582452816057461186cb10520c0415d8835011e1d3cabe96790361418e1059063152641149b050638c8a327a11dd03f20ea4174136827f208e3a9411d845908ae41acaa390709fa33f448318c9689d70c6c2755655804659527a8c5851ea13d061e18f4099a716cc66956418e0259022a1c6b90a85582e0ab960aa2e713e48b955538b765212929c6fb24a533d60248cf4a1c71bf4aa94f0b81023c2a39ec51121c51cce02f873281f703ec39e49e38582278aa1cd4390c79489e0699226897f0b1425f5181810e4602437cea910dd240605f89008f5b115c3d6443f807210fa266c0d709994366a5290d885d3034c1744713859a1c4a23fc0ed08fd453ea52914ea1ab529486a5679952a19147e890631fd527464e886d0920b21e4482815cacef026c9a942ff81320bfaa75c01b0136014c9ec54b5981a07a487e52cda91a52d2125c6ab049653aa617c2cb185d472eaeb8a1e94e70c6c4cfc6ab259a29cc124921a828305044cf91caaceb0f241e38bfca5534aa48c656739a82050453a5661805e03140fd966090970e1c865884a87bb0e0c35285130a220d5a17bc2f707ba5242b38cc83271e31d2425c84b00520d5ab37c12b26ed59b632a9156acd71b3c7a9882905ca1d3c91f82ba82c3063cb30816089d70e1c2759584a70b09240939384acd30bf48e4566783d6179ab32c31327e5598e60b8d8d16bd59860c880fd031d1dc6160886483a7074c3b85313a7da4e3c6b950a3a1464c4a950c5cd2541597e35a86b1187956a649595a8acbb02549a9565b9f9236baa7fc19b29fd59660cd85810afe1a94766458183361602a96c019047e54b2b2bc13328423e52b2ac02b002e4354677828b03320312b26c1511d9a156aa44d565033d4a9ea448f9d0ae64a9ab23d2b323413b6637d8ed90dd657c2ab2c3c92ac958ee6c68d5aac6b47fc97240b98dde02e2611c6b1184553e60ce94f8821b0ca408655578056145caab563383b6075c2ad4f5183fa3d42569d633159e191456956338c92193461f561586364634b199615234158ce18d918d26920e4a4aec31d12b9308e35986b518454fce08f93f2ac3b433c1f7561b81be0adab0cc6490c9e32ea87ac04921ea33d249fc1d5127d584e8a888330f4620c43fb86b523b207c41cf83a11ea6) (q (ReplayFast.packedGroup 6 0x1434273853084b7422c4d386b508561b3441987a3104e455441487e50fa6041c054889904b62744a2586470c8a346c69890fd269a18a499c81a127d9274605489a7020e2264b37902a934f1ad436688290f02269c81586470c8a18245ca45298a52268e04580871345269e9b9889893474edc15b442b81524ff421586b50c8e2da47888c62885722640839377021e02a4b37842a9133041c7cc915110661e8c41887f70c8a191c7e481f1144243f49b085931a620e74361821c8f7f204c0c8424ba2161a0486b423ba20e49ac8b941dd8e0227f2083c7bf020e56d40ee41078496077408380a91346121c9fe86b50d9a20c43fb88270fb620bc40186450c924b945938b3b113622640f88a2126c23d4c2f3859b0b3e0e7c06d872f04762d124d1d08b0f7f07742f2d3fd0151092e0ee80a90bca2504095871b0d4a1a742c585370496422a2f2c10703ba02a432287bf0d6a1b3441887f7104e45543248b27167628842f2859516962ccc4d0c6fb14ad25ce510927f204d116e284941a83bb116c35a81070d9a20cc3d1882722aa02a40ee89a10c8a2364a8b915910f21c0427c897293431ad436688330f46209c8aa86452c6a231438084f927f64c3c43c929e92e74c3c5eb41dd88b61ad408386cd10621fdc41487d312e61914a8b8bc717624fd45d191a91442179c99d84130b26138c5de81dd0b1212ba4b9c45b0d6a041c36688310fee209c8aa86451b1a23146a78d3d0bca28846af85930b2a1beca9181dd1a8e1a7474048c59b1a40aa453d0c70e6647b222dd373020e116c45348bd85f21a12453c6450c9239cc44d8b3b1132584a22dc29d020e191422d8d751346269cb098cd088b70a7422d86450d6a1b3441887f7114e2f1c9fa8a212676164ca388bbc914f163c18086b50d9a209c3c588290f020c4c4ca91d30462043c9f782bb0a62026c1a5462ba686584a22dc6470c8a251c7e4897312ea584a07dc0fb2425090e27c94b0820f1914641810718ea1ad436588290fa64e3c087862b0152116c9d141078c56041c054812b0b1614c429b8511025619144948f99084e50649d18243253518ae315875890f3334c91847598d6a1b3441487810c8a2dcc3048c748c57041c35a86cd10521f94215810f12f21c6c281864519062dcc6478f9925a218ac9df932088571ad421544e78d6a1b34414878109cd041e3ac81070d6a1b2c41387db105e200c3228c5918ea08ec64f4107820e4e8c05487bf8256116e1c39408842f27ec15d4107815221e40b18fbd0d6a3e6436588290f02474c2c786451fd6320c62c8111124e1ad436588290f0243348e98041105e200c3de8827193e085c303843d2836104c312850b08b61efc9e484ed020d2226276922090f33ef432287579b1a31d2399c327051e19ae1cc948d25651966016830123e251aa215c6cd10521e0421545278c8a47aa273c10f085719148e98b7286a31914a95434b84321a94462828f049e0d441c943498c8a28ca12dc58504b50ba60f58ae284a7460c06541e78d3a1cb20b7c781062653c2054c0a902de30fc56980a902de2fc452286d110661e8c41887f711fe240c14e81e92bae0f6c0f386ab188a1ac41298c372bc636d2129c2c303d2288444481c709cd079e0b780a9148a0d7c08a81e701dd05be0548ad304a605bc05486450c8e2504604416f82de1b44054931f053a20c441987f70f461914b3c88f511ee290c61a85e12bae179c0e38e7f07b5094e05486d110521e0417482310c8a2d7c3f38a4284532b1c9f68aca82df02a4569415da372426a054c0a902de56d4054815d045205bc35a86cb10661e8c54a820b07ae0e744d087b90856560c822422981524e8a0b7c0a902ba094a054c15d015205bc11486ab048a0d241a586592bc61ad436588330f4619ac3258d5b153a07a4293466b94d652d469c4659848a3bf435586c31fba0a1c97f866b07920e345fe921b2cba1526aac81308697091418082bb27de1ad436588330f462a549e183d7073a0d2c6b38aa5022e59aa1a5c6c30df61f0476c86f50132170c2c843498d6a05740b7822926e62a54122854884531ad40ae86cb10521e041af90cd03cf08c4174416f8d6a057436588290fa6294c650816f18f2045c295841b18b905be180815d14a61ad436588290f024ffc1af82450576023c3a79373152a0d220aec16f0c8a079c0ae816f0c8a47fc35586b501521b0c9d18649143e472c949839d166657c418d851528d1079e9d18649168a59b45a5416f83ce0914322816f02ba08a4323834b0a4e25047e84527a2a220cc3d186b52cd643f408b8aa0869734c4b368d2a845302a40f3824506020aec04788bd1dfa19140ae8fdd0f8208a417f8ed92aca32e2114c04922a220a43e9822925fe16141c68343021e4fb429584171a3508a68a888290e9e3f441a441e78c8a05bc8a888290fa61e040ae8521071604cca1091d327da37e4a8b8a33177a07a42c493c30a4d05be0ae86b5015214e43228a51124e1b2c414882f104e20c43e9880322aa1d1c64f86070a02045c29585250d1e196465294a30caa20e411493bd0c420d2c263816d02de079c22a87328cb3057435a86450d9620a43e9865914a2045c29588cb191e316420b8c690df651ba32cc6b50d9620a43c08a5129f62dca174c38b02810576174815d25c912363ab88212601) (ReplayFast.packedGroup 6 0xce409093850e063d64122809d1166467c134824103f20c2c1c2816307a21aac43c808903923b6c15683af10de11dc364899f0f721ccc5ba80330cea3b247708ee51dd60afc7604879867209148d045e5a3ea23d2019d327058201b401985e486970d2c82d473390f23aea177cebb216e115c85c406d81a60bbc948806c8027004c39948f5a6d20632451c02b003604c2450d2eb068921e68588455216d206e05880bf041101868438fdb221e3d0c880910b00c243e23fcc9050632096a3dcd30d2312539a3ccceaf1d62114c75647338e663ae23a5cccf178258f467647339d6a114c75b40138026116422b90ac8027004c85a4731889e2dd2315cec308a63b12300d61707d5179601c8f4a8b6336046cf85a71b8d167e9d8807b025a0d12294c70525690e7e5b0839f10363b3a293d381067d14063228c40843b087487c4443998a284a215ca8303d635ea1ecc6451b7d0e7e87984531d950d563228b3a8697116482a4285a8da443212dc33d067e01448ba421d9da21154880411d8d8e054c2d8411b8d8a1c82088c7990d99041e0248b8a81531b1410e40118022041c61f80a917e2192c60683d9189a47bc41987a30e0213e4883932103be164c1ed94b305d902a60088ad30022041c61b80a917e207c412d8c3f0222046c60c8487053a07c447f89030da24d84414883110660e743a787f70f46179c2f083db0586036c982811c823730dc44c858f184a1acc8d5859d0f823132088c25b090e00440838c3717e20d7c3268d8d1832163c6c68c1903e223fc48186d126c220a441888330e9e1fdc3d185e714420f6c25e80db0b26071c161873124ae0444087811b26ea20b461293412676064c617425b820e00446dd416fa4d6027427d8600820f041c00880a927fa2b4a083c01104b64dcc0088ad3053a05bc1428107090e00443688829106220cc322874f0fee1e8c5f788f511ee30d460b81f11442179c1ed83d7097a036c1ce82c3038e1fe408ec72729ae07c4813811d03590a160b7801104b71914b31416f820e163c00880a90da220a4418874f0fee19143248ad317de23e461a816f18423e04b00850d021e25cc399416f91ee23d436888330f4620c43fb86b303e247645108f690bce0b0c25e859f2571044636888290e9e03bc75981b0820f0044293403b85520f6a008c011007656d40b7403b82de1ad408886cd10661e8c414874f0022041c054803b1b5e07c41eb839d070e449201dc6b50d9a20cc3d188310fee20a43a7864d0c96228459f81f107b64eb4161839d07421ee40c99341204e46ac2f3803b019a55fa0b7c6b50d9a20a43c08011020e0d7c189899524b6043c0b7825b0c12356c4bc81dd2115096e18986b524b6043c36688290f0219343048b1d08561c6a0b7c107002204441af86b5132a05bc5a38daf054e3da20b7c6b50d9a209c3c5831306aa19344518b3f2c262bea088d3a300231794083835f06260e7c35a80a902de1b3492d8827106645543d182851332004408f84f910f21c049878d6680230d7c18986b502de1b34413878b06aa20cc3d188290e9e265492d80410462044408f89971ab6354c11981f123b23da487e839d07420b946b382bb011e026c9a0819319de0fcc008874b032e4cec12d8d40850b1ad436688270f160d7c189925b021e2654118858f26ea0a1438d89ad084e1a94863834a850b1ad436688310fee0d7c1428d7f1b5e07c451094e90b2651c46ce4285932a163c18986b524b6043c36688290c260a1440e416f86be0c4c35a8ca102de402463c442b8a063d6a0b7c58f12620c4c35a86cd24b620a4413810f0f021e2c9ba90cd190e08c40b78c990e3626b4213834a82df1ad42c786a90d9a20a43c090cd0626496c087873d0c2605bc96884270a1251fc6488cad268a453a1cfc5e5073d02f62c280bc873f041c1cf86b50d9a20a43c0835f0c1241021cfd373020e0d7c35a842b0d9a20a43c0839f0a52192c28084428a53041c215835f0d6a1b34413878b06260d54414874f053a34943158cba8a031ad436688290f02474c08793750daa20cc3d188310fee192c6d781f121fa37143618146873f041c1af842b053a14041cf44438c12356a1cfc6b50d9a209c3c5831306aa20cc3d188310fee20a43a78d251a2a07c48ec8f690bc2179c1cf862b0b36110a280c10708561ad436688310fee192c6d781f12ace251a215c1071411047608e809284b74fac3618fdd2aca519c42b92050189041e215825b020e02a428086b50d9a20c43fb846b0c8a192459d81f127862d2c36186fb03e2279c51045018152041c12d85010b1a4ff49b58529220e1c0427c936d26421a648ce8301232e08043428e55093259540cf450181524ff4083825b08561ad436688330f4620a43c089d113de19142808609134d14064d1829d0d6a1b3441987a3105e200c36186fb1fba5594a3388572ade031434280c70132194c15d8231132a4fd446988d7178e2f441eb83db2356181c28086210742499a4f7c9a30d6a1b3441987a30c8a3f645d1899503e247647b4823121fa0e741728d5f240a3b624e8c6b50d9a20cc3d188290f021aa4286858f0a6251fc08791d30c8a269e9fa90fd17ad10ae9d180a927fa10aa44cc58f0ac91d6684f900e89cf1434a90446b8b1a441c27c936d264208044f7846a88571d64083825b0b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46349fe86ab04ee15b44f3930d0d9215440c791f913d527f6aa0864b13df193458049e78ada10a45ba92db23f253842c884990ee615c42b792d32b2115b62b691e4882311ec208475b9aaa31ec6b49625183505863ad81cd02c1269e96c82b492e725cc4d38d5c93a309249e049778cea12c2447c977111d269e20b841b1a5d25ce20c841b1a1122863268d4e90f300445a8484b8c9a54723d7ca25142e28749a88a1888ef07ac0f48c9a88a32a7c156c64d144508ee3508ebd0431029654b81f114a901d605282ad00ea21e413b88a0814b0c6cac2884b231a092450080a5006621e409888a300a603fc24c839501823b340e685ff0f5e24ac228823b043a11da43cc0a50d5657823d7d3090ab51c2688f8ed708ae446a0d1c45520ad029675481a3014a1c2418d92a88e1302948c69585048209249c0821900ce422a2f2c7af149102960d180a4867f1c2476b41a3848a0502073c0e7057502962f2918d0492029418d833f0262040c07f88b10056096c019820b0346173c24c80af276256a20d1c249006625ca052d18d0492029412085e50066082c43c90cb005e0cfc07f8f4320ba068c810499f81d208724b9c97313334adcab6963292e709dc495827104d2083a2f2d18d04ee4634124824105de183410c86ab06361a9c3648249120618342f2847b14ae24c6339863a9207109492e96388bcb5614019802b063621b43c68ecd1096082ca70890307fe24ac4f585e486970d2c74e4905949a16645274903805621b4766884b0ab5083e53e820f147921b60cf84989097560c94b8394906f3b5c22a911a903748d454f47f98d8619b4a80475b86360e549cb93a1031d18b690f8da0857f173c15f45ed9d7a3c122d7c4730c810f7626b863e870753142be42bf857e443a1a2c64b1a750afe7c595ed244616546c742ada76201ec023834480670e0caa18033232209dc1a24263a61a1562093c41908362c02019c127070600cc15685af04c63ddc35595e30d8e0c6415f825b2a650afe8078403275d098e01982ad0d8e049c382826307c249da131c2ad024e1c141c180330d5627e443686c7063216bc12d826306e10ab61c1812706163ddc38283f103fa081475483eb0d5600cc1568245057e433c2db91692332499491742ad8e0a0ab2093c03307ba0c64aec85ed0b5e049c1c187032a8658e48bb862c8b3f1834350959b0f250f761c1958507061c0c18582ad048a167c410812707d60fc475483dd24d612c427e84f5219d167e0938ea90e0651bc1c180332a860c2c7d682ad04820924ac2859f0ed24a2c3ad957b2315170622a9092824f0c2c093459f8ed2156a093c0330b3e049c2d782692ba9049e1c1859f0e060fc40ff83eb039a00cc754831b1e4e56148c681270ed21fe42e0844710951706381855b1f4a137c2e087412052591a3fcd2dd20be156a2cfc70307060fac1d7859e8c5b1b1ca99459f8e061aac36c83832b0a167c29684288b3f1c0c1c183f123264614231865307d6073410480ab2b0a463402882410c5a4a9c18d881b17b20e740ef859f026200ac07f844b07322dd45cc8489197a1c6465f459f8ca60e0cac28033231a01449459295254e0c6c0928855033e53941cc86ad173227ac244859e8bcb179452e8a670b32297a241d3bb0056120a384d11f08b244522cfccb5197e516c659452988b2115c86e43dda82e129c9638684867300ac217431f9e0255d478e4033870600ca0add639085903de352851127020d0a019c033063e03dc2cf80e52a8503de019831f07a21aac29487030db258e4aa1830b1f5a4dcc52b919b231a07348c991850ba202ac06f82450492090491783dd05de09a433193b3005618340ad819f01ee569419c852d0d4e10445ba86c917321d2c1a387088f7307441b545e594263d1452c45298a524dcc0194583891232f465f85e5107514a68c6803304820924aa1831f1f5a073410480ab05de14a420283dd0e0658e48c991850d56160c3dc80490d9220da3dcc31f039a0824055824104920bbc1ff861e8b073eb4316919f272514a60199543063e3eb43819639232646141858463089e1ec45ba80488a4f173c5ba87b8867b015421642efa196149a032c58f096900ce35583830066019419e83450d3e1a8c02391912a1656c2032c277006501860468473109500ce1c180330d560bbc3fc830b0e061b64aa18fad231a07341248245057e23d423186650cce198c9d98bd916ea019423b95a5026203fc081802324ca14a4a5485910b062e6403040658d56550c185803305de0e0c8c68fad049223d40e682bf08c64ecc5ba866300ca46c4ae687b891ff173c3dc48f5885e21e601581312b09179665f8cb30b4e32c2177c0332a8607e43818f59234e0c2c9c283830bca0484754884b24ca1e4c917834d0e82461207bc7b905de21e447a8e991dc239e47648e8b1dd2033416080f691eb115c8804879a1d23b9c7f69135206244fc1608f3701ed21d685b90b108a642e230fd1010c3e3b42437c87528591ee63a5910e863b18f431f808d0f2500ce18e80332a860e0c8c88344806700cc18e895d0b5e1c0c1c1830b0c01014e029842e88ef51745304385840a1baa18ec2450066466215fc5f5247500ce1c2803304ee0d140c08ef680670e143819543061607e42f280330b5e0ab619e831d0c0100ce1228e732a86) (ReplayFast.packedGroup 6 0x308c01f407586363aa401b86ab0cc61bec36c8075231a5614120824916b2012428f91d105de14b4074943d136a087228fc03706660f2475483c70cc61bec8c68b592b0a1aac36c956f0066012433186fb16b216448fc9253136a043413b8772821b10a44cf4075870e00dc19983c904ea486c75486ab0df61b641e38635073a198c019810d2816295c296812d04163ce43c9831d0c760a648a5916f270211e417c827f00ea1c4a086c0371d521aac37d86d906660f1c1e48635070e0e74331859124a621bc28f810d2435147e6118387006e00cc087851f0d9e20cc3d183d700eb01d47e8451f824e147a31ac6fb0cc655bca3a451f97de31d452891510d6a4a4c4148c8f0fa6494cb3844d594364fb450b448f9d5204b4481938088e707a40d543bb85e204c218fc64b18d90956325864d160d01d6326864b024e575c50a4037806e091490d83010576012c50480751282027cab5964080eb00dc0198a09002201d412a82f19f46261212ac01102633e8c6e14075806e0bc4122921b1d5204c49c084250b1e00cc03a83871412004418082bb0d5620d496d84af17be1354114820b0c8a59e43288cfa826300dc122921b06020aec02582f114120c6c7548075070e00cc35588a324e604c430883950202266436442299b6231046e38ca31b3e1664b12403780ea0e1c019803704520c6cafe80c30182212c26c84df12ee00a43b5895c845308a412a9504845301d413a83bb04aa01d4019822926e60e1c10580370ca615b418f88e90e32192c326812707462b121ddc255006601d41c3822926e6082c01b8fd10ada09d418fc0750d56486c339827f0cea1b6429687ae84ab08a401b86732c7108f6af78d1a845301d41c38033006e0c6c33392cd0c6a18dc4e886ab0ce609d413f86750db2486c3af88a30eb650ec5ba855b0d9256c4353856d0096214c28f41b3a54a192c32681272a762b12093c64b0c9a2b6a086c2491d52043476d87932b9100de0198075070e09ec13a826d04fe00dc43c40f79faa02fc9594037a436043c18d89d10d5600dc380894126d64dcc7b786850ebe228c984855b2a0a2ee401fc6cd10521f4c4f389fc806f486c18d8ea90d5608f43648037007e502c09680ad8f26526201fc03f1e721b24afb820b13a21d6c3898fd111d220dc96d94e10ebe12642b8863f1f860e3c1dd831f223a4304247812715dd00fe23a91cf2ca2162433e9506806f1aac18d823d0d9257dc90d8ea90cd60a6401b803f281604b407b87c4807f3ce4105875b0b221c4c96d88371fa100de18d921b0cd60a5c14c823d0d92082c313810f13a23aa4355832b090e0d34226803727021d6c28f86a70c7211cc271956f242206cc38988e9007e02b48f788330f4620a43e988e913a239ec326822904aa1d2c57a951515e10956326820b0e661d8454991572a76196c30e82551d7e20b47a747618c9a3d8456e47139d4a414c83d904720e241ac75f84550e2511ce87884ae847b486c18d8ea9047a502c096831d0f260a6431d9381080e4214239847b10da53843b049d588ee29523b0c20b0ec220de2b6864d0c96194456d81e914291d861058fd10ada194675089d508b241ba11ec9d1114645f431d88210ab63b341ac8498806f082c7e88ea520a640fc8238037042a0a9c3288761047902fe05f829b291902b6105875b14b220dc56a83a3015920dea9b83bb106e2992056ca23168207cc0564a5994aa0eec5754a5399f632f42308ce085e30a3c1784a4da7123732178c245063600cc96682f1056928f62c986532ca1282618d8033048a0a4c0a482f125992746ac1849903ae0e523afcecd0ebe12624bbd34925991dae3b5886c8fab1f54638484b8186152ca48429f853e059c73545018a02312a1ddc31f28c60a941dd4837953e106c53b403f807e3c9401b8e788f5f41ac83a84591d491d6e45180528aa320dc88a454fa27a541a0d1ce9d034641522a5c0c31515083e495820e8813212c3d743098c8a37220b0c6451b4d01d62a8894106361aac754807509d605849868409147a154401593fd00660c241a69615017e21b42a785890a9615ea184c03300ea4ff451e85511d5213ac0b083ff0d56274418d958500564ee44bb878d239e21b20c7c0790402063a0b0c161128215420b0ca3d0aa23aa403a84eb005a46349fe831b13a200cc184854f1d9a53fc13b81608a9f00ac18d886d0b12146c2bd85d70186137c1a6961486133aa403a89d12b0a13ac015831b147a154408791d127fa00cc504869b2b22104c2a7922d00f205dcb26855b093221b42c9875f28563d2452280110eb614ac3e887d322aa1fcc6de83090bbd291614b85ae8a9f00cc03a89d127fa3aa4275855114125614016928b147a00ac18d964d10da16242bd854f031e50c44ee885294871b2c41488270ffe1f4c8aa852b1486353c9e38d5e9487193430b8605163528f62a88ea900ea13ac01593fd06362744019806108e2585405f886c94133aa4ac2802d25160c6c35590b30806154c9dc8ecd09321d7c36c45518aa228f418d86ab1d5201d4275930d080e00ac8c6803304ee1b245049553262a21b251ec0750aa24744214918d1d5213ac01593fd063600cc355827714122dd42b64a09a5b616142f9886d031e075c0a895c693cf4fb49c795ef1a191546754807509d60c6c8e884290066)) (q (ReplayFast.packedGroup 6 0xe7417282388ebb194c426475b8b8651c20a3c8330f4620c43fb8d25028e31aa3a5c50d25d91d062c593d30e61125624a81b086cf0974117418d86ce0632383c50d26ea24e43834731a6ee26e42868707ab9e566c097466f82a6062a336c5cf221e44048858ed108ae1d2a165c1d9059518d615d881307e118aeab88b168bdb170ca6545d7823e4d1c304459f876a0cca2c1c4132b010e160fe83848a930814932453b86be30349ff8a6a8a53285408a8aae8a4f49e497c45238c3a28d228fd303009e579a0fdc1fb0402499228cc11321ad13ae10a89e3001912c679f839489571c147b7448f8c96193456244798b320f9a231cacf0c9e3022078c0f1164d11861489438889f100c122435586aa2cfa1c3c67516e90c6618c8f350c1e4e021bdca8d08c229b21bcc821287618fa1abc10b251a155a19bc4d309a21bda18ec46f0189092637686ef12ad04b6149812d06f509168c39310848319bc33680c48477198c231412181620bd416c9599056e12ac34240f7873a4eb2078c64d2a1903266d881f11945028e051875d0d0902fe51081f10b26243c1eb403f9d8e14a431540379d5200dc4e1824904821aac18d803f1e0a0de48fa86c72ba6048405f920b01ee3e0c1fa858927721b6205fc037138600fc1bc80c880af430c8bf403f806e0de4ae995bf024225044e18249048247d418d8ea9007e03dc8d080bf0b12147407f835708e203c201fc03706f2574cadf81211282270c12482411d52015c275834d0cca00fc3b9851d0bae4d7a01fc121006e0de44a095d32b7e00fc15f4057806e0de409089412ba6270c12091f5091e015a01bc31b1d52048435580370df658e436c858904761b0cab28fdd28ce55bc21c915f018a0574539819f09620e6404c9349231a0e1c19b423b824200dc37d96390d560c6c11d824527fa0c04500921b114601243ad82bb04fe11349088b748477048435580370df61b642c4963906363aa4227831d01ee08ec01684ea863b0c74ac2444f806e1bec090963912823aa4199851f07920f1c31a433786361aac90d895d11460cdc11d4443887a299221cc6fb0cc64f94ab788bc88230b946bc43378a2a184484d4121807e048418d8336881325cc43443719b024e3c6ae43379402541211dcba501ed057628c815c825b1a6c1b9412184760c74090827b04ea0de401b83870d5604b4361833728be152219bc379006e1b0c19b86ab0a1a426c37d887b04c645f2096c23b063a09fc13d827506f200dc1c3812d00920aec4fd8370825b08ec18e827f04f609d41bc8037025a1f04024852d0576027c4fd80b30e610dc64518523089a2dd218ec2752435096e7b284030c2108ee090803f16a104960e686f4824309ec13a812105760de401b812513f6085e33188ea824b09ec13a812105760de401b83430d3e1f0433186fb0d0a17a43784121807e541203cc63d0c7e183423e403f80f200fc01995d3002210e401b4079807e00ccae98011006e091403c86630df60c0410b8684821b4c0c02595e680f300fc122921a80eb41ec85e8eeb1fe243b47ab912080c33aac7be403f807e1aac03a831900c23aa48c695852342090412480ff005e02fc08686c7285e211c1fa83c101ee01e42c4956f095d04360308075063200fc8c68241017e56148d080ff1d52092401795bf00f2250407b858908e21474078c54f0af501e68458061807e1d7c12080792b0a123c754875f0492090403a83190d5601842cf85ec80c301e401f80610ebe01d44a0958500af3aa41248319006609a413b825b07860f04ab780570416228c47a892b089a2dd422140c984d203c203cc0610ebe0924120810d00ea0c641a3803f00661d840788121047644cc754958527024dcc092820b00f2096c1e182770191096e3dc83948193015c95980c8824300fc03a810d0ebe1d840788061049200cc13882770852561408783190d5644cc451927304b611341ca8371073a0f0c1e0869b02421c047e58f6f0e822dd423e85828243082c495840881e3092412083190d561b1c2f683710c1a05547548eda80f3161c227870708f6160433285d680c301d401f831d01e2043403a81210cc21d7c124824104620c6401f8ea92b0a13ac4a08061021e18341a68a450ca61994134814f2ade03142eb807927d24acc9d983950d96290c1ce882908261c643e98b7526261c8a1a0d2650c7903c603a8121007e03c418ec12b23e904861a08ea9005613aa078c75f00ea44cc1248241021a00fc355876b02421d8475484eb029e1e4c18e866524ca0be403c86750ce64ecc21480f10db210441008590863b1e4c0a7844f063a18ec14b853b22de11e406282f900f259042c892db0a4d104628e84108ee70f0ca67476b807e56123b0c2690ebd03262e780c88e674a94aa2434186820c6435595d51d5209743c98f048ca300bc23d92aa889f0c7404587932b9200ba086c075007e56fa03ac03f006600dc00886630df61ccc3af8b590ca2561403a828726e613dc024844f02191d7e01f918c8e6700fc8c68033002200dc37d8663007e1aac1248b592b0a01d4090916d09ee13fc18e8fd7079232e2056c8c301591c4e3028622807f00fc9b9803306f201d400846518066004401b86ab131a01d201fc03306f200fc00842ef89f251d201fc6ab006e01d44c6866310ce09d4143921b021e) (q (ReplayFast.packedGroup 6 0x213c2c98599028a2cca0c6cfa7008a231c1858eff1df611e414095fb044a06321c2c10d06bd098601b8b968423084413083850c9612041c480f11a520bf40a087031f4e4464a8586351a42077cafd937d0f8e171c68c448181e20bf453793d718223e9c15a837d08f10e16399826186161c0c8f788290f021934322864b070a3e9c022848107122d9c7ac82812a5a536c13044819f4e231c185803701e211e41be8494870b0c2c8f7882722aa0504078838504a9028ea6d80a2870b192c38186a9135e161c4518b048423050401b80f12b7a00dc8f788270c964554381830b172644644614141a9b60e141c4830b04221c0c01b81410e6647bc4148781108d10863278ace8423536c1c2821107120c2c3818037084205067d38f5902811086247856d0ed659944fe421181e200dc1c2838908422f1c5eb8b95170a47bc274864f10622ae43fb82111dfd108618580370c8a06540a4835e870b148c210837d01e200dc24083848a4710841be8523006e595a291c03701e25324414874f0c962e4c5168b8d032a045c0f5923f1f4d1086210830b006e148ca10906910e2305a291c3850c8a192ca1391ef10521e0424ac1490a75108601b842089033e9c23c88c688432d9407886cd105220c43a787f708422f1c5198b95284207ac24a85e6884319140ca886d06bd03c6a6d80f0870b3bbc43889fc832b19343258aae828354b4022860081e30c2c0ca80f127c6231c7d396690282108424083850cea02e42ff4481a7c61c14814964109ee434c37b85ef0a891086240867505b6194c5dc9669106a4f8c14e830b006e1c143658523073a15140fe95fb040a204c42d8bd924ca4a7404f85f709ba005c0189323070e3dd425582c310ca3b9476f8e851dce3a647748561288e1082291c8290f0200dc38c895d12ee19149b98293189a18246b34481acd24f8c18580372052590427b89fb013e006c22584f72c82452c38293732c3a17d47318e051c66148c72b40f18146065407886630cd21204475867500920c2c214953927660e1c137922d04fe21d488490891e86435c88582c1273103c607880a28bfb14c449c852f11e604ba2dccba323a6305a078d08b06161c149f2823b2c8213dc86986f70b7e03c20cac58528261a4c39081948b6b1bf4978422f8c1e08ba2d7c0250cb114fe015931a861f1c0c18745118c1a16ba033c51100cd12ae2ad8fd286eb57441ba4485815e5662055c0ab27d10fa601b92ca8753121469640898112204216ec0e1230106565dc86cb10521e0405188c722960c2c7d3804505020e2414e8037223212ac0998429032a257453c8dcf1bee37f46fa8039109653dc3b84195814612ac34b8585118e3e9c38181950ca60b6c33a82ed1ea2164c2bd85fd09b22f620cac0a309561a5c1858fa727c640a4b2083a909ee1614381857b2cb203c62f785b881b3161c3f789788147028c32980d901e21ccc41682ec81e3028c44787330712194c1858719073a529416e83e903fe499484540d981460654329830b006e03c406c839d0e321cca078cbb90d9620a43e987810e0614fc4ae879505da08f42c985a722d203c229fd5b90c96123c32693d7155d06568d380371772161436588290fa61e042da8794814714fc0ca839d01461ccc41d882d92e6266411e85991675028e5dc86cb10621fdc4148781105a0e2429f8195073a0c2c38180370e66028c342883b0e32138cac3899f223220da4cfc4cb006e0954325848f0bce168c5578b0b111a222c8e981ef034e197491e8f32905b14fc0ca839d006e223c5dc86cb10521e0439995b9107625cc4cc882d0f81266612a864b0b322c124b9c64d133208f2447d11917721b2c41487d30f0200dc3cac56d13fa3bbc447852a8a7f0c2c8e48195076614fc0ca88eb17721b2c4148781006e0ec49178fcb0f2a21ae34c85f48f2b0ec409984ff09ee3f2c86783110d4621ac75e83310f29223e39989fd0836211a29fc585032a1c0c29f81db039a17ea29fc19506161c0c845888f0d0a590427b8cb9018a463c7b84195832a25cc18581950e0607f41f74195916614fc0ca49998b32543a29fc8eb0a7d25de01b95bc92bb2a845eb93ff188516d635494128a7f22cc2da81958a7e0654104453f861614fa2dac30b0e060fbc2da895d22ca48ba4aec0370e060c2c1f781330e663bbc3428e070be9211e42388368b6b16d44ae42dd87120b722dac5b512e7538491745b58e0616140fe85b50bf525761858703032a22cc4ae820907dd25760ca94a506161c0c84585850db21a1434a84f70c7a0a5c062490f88aa393a0cac30b0e061a1407683ee82130a4c08481948a3f1bfc1da828b0a8a15cc5ec8669066e40a2086c2932606147c086801700364d9446286a30cae4dba462d5c32c8a11f223cceff1df6464c06f8ce687cf596c462911908f20d4432383e70b32346a23cca9d08f23672481c37f075e3bea462c8c52c7523d6360871891d71aa485348c39722228e42e914d235d21eead1885d10df0e74329949c90db0c140a448698c9a2c42425c41f08321c8a423d1ef10521e044fe864f172a1824604483796322ae43048ace905b4ffc56747c19572193c5ca476b93fa1dac20d8d8d17291ee6014819e8aff0224046857e8b7316e4b0e4773847a1934a8f476b8c9627f43278d8d15711d8684290348ebf) (ReplayFast.packedGroup 6 0x15260d089928a7b1934381848101e247bc413915510521e04357830b0a92171c4ca83130c12474c309881d021e140c29e92df162a228c58b453d8e0614f22e3cd8d1d1a2b1a2a4c30b0e0647bc413915510521f4c55b8aad11462ad429e85030a1e529c558453d8b12123c34a86d88a53143c247d47b26be194caaf448181e24fec27c922f0ca610cc85782ec88f307c4a2140f1806e03c2219c1fd0a910e16015819e84c34f8c8148efb1dfe199410291e081e3192c1c2826101e2007c1188995003e08c43268011180e2f9c5628c0b1f0e481c188899110650e1613083850d6a491c00f438581e20984325801f180e08c460586b10c8a30346c6925f240e300c2478311104e44648aa8c05025a4d2c7da8c1081e3192c130801f04622654605801f0462481c4148781066a4dcc0784261870a192c1308478870b192c5ad86b50d9a20a43ff801f04622e5c30286170e022dec20d8b8d20fe27e2130c64b04c2007c1188b5b0d6a1b34414864d155e1ffc322835f104e45545cb86050c2e0c141c28b9d0476580c9214385860a1c0c5c98b7b0836228c5c6911917210986325801f04620984903860511d62e3441487ff0c2e106c5bd431980a2493211ecf6510c5089614995988147117c882401f806e028c00f80f718d208f469181f1172a0c641128d31070a3444b1393610b260e74054438581ee007c1c28b95044a34c418c8d8d1a0a1aa4219438581ee007c5ca82251a620c646c68d05021a18d2112c3190146007c07b8c69047a348c0f886af23de3da44148321070a2c2411282a7055229a41c08f232bfe40e218cc0f7003e028c634823d1a46302435a80111b1a34144ca8f69021a0a9c584423d806e03dc00f8b95003e03dc9b98d8d1a0908be193822e81ef00dc11e864f0c8e03dc00f80a30b8e0c6424085291afe3714b2d83c503e239d40544529864214f40a4875f269512066508ae51f8a329218cc0a3003e0c8418c91ef10661e8c240851f0bd2596a240c01f16764ca45934319990632845728c97268a4d2a159c11508e508f601b83190146004432780f7003e1204159810d15722cec59385f503e24cecb13823d0b26161c94742b38902028c00f8319002203dc327810d15722b3c59393d72b722274834810f12f239dcaf787330b4e0aca240c0f70c9e028c24092810021120600f89fd1572292c59343198146004400f864f15ca043418c40f7806e120405180f7002214a4354801f0c8e422c9b98daf0bd25254219c6fb14ae10cc80045e986420e1207bc4810b8e14a432780f70bde18d49f285e88c6b1b6c29e45ef890214a42f7801f0b8e193c07b810d0c9e2cec39981f123de510c414839d0e9e0c8431a90270cb3064c1ca463586420454aef95b88beb2cec3998acf29365894087859912f208f207bc01f0bea043459d8acf03e203dcaf945f58bea043439945f5a3de20cc3d1810d003e2ceca5e84628bdf007c294864f021a2ae22f4c6c70d52198c7ee86fb1f3651fc3788857057617a49ed45c7a6e614a6294801f0bba191cb1d45618642147a294c64f0a52363494089fc8a53007c9408ab88903028c00f8529063204342404319806e0c62294c64719411206051801f2a350c66051801f0eae2dca143c663050d051e21e912281270c649bb401f806e007c190852909021aa432580a30c8a024c8458d2518d60e1469c947f0df640042c384330d8a051c68a4433aaca482c0cf438583e21abc8f794431ed220a41ce82e50e9e0e5415d819310b1024e24083850c9a007c19080a30c9614a4086853d024e095404981f128860e742199317160510ce64e8f8f161610cc1278ef8870b19141c28194828f051c8a94529a6e61202049d1ef10661e8c41487810e9e285429481e9066a06c4a2183db046e033404983a50e51120601b864b0ac2192c00f848128ee0c841e2934b0a791586a3086451b1a341a29ec7330a771b1478d41b38e021b14871866327ca06ca291c049197d12068f788290f021f4c240451fa69647ec0a4448189024a044fe8495823e0cd430a8f0e89034a040ca41b38796255c378401f8146007c325803708f2193424a851f0366028c24086b50d9a004441987a310621fdc94080bf04a906ce0d994268a3f028c008928115b512560518037003e192c23c84810d6a1b344148781219a20cc3d188270f16455483383130c9a184c40e849507463a8c9a693792a764eb4162853d01ae48547b544958146004494081268903028c326801125022b1223cc01116d22d6c5c986b503e21b349d6883110660e8c3fb87a3017e2e721f3d28115b906ce0518011021a21a2078c11f1805007e05180112502192c07880a3006e0044326848f032a4a9458583130cc6219c143801f160a142458140f1806e47bc41987a3104e1e2c8aa86af0db6049c0d9864d091e06541d18ea3132a22344458b0b06264d349bc9067275a132c11b8233050603c400f40fb8c062132078c1b701f5028e07880a304220f9a0a0c141178d0f9e1da833321150846463851f1f4d05161858f9c82832a449ff8c34814708440518d310e6621b46e240a38282084407881451a46028c88c8d1b045b16648d682ed09c61b02112c74f03d604540c6c22d036105160788211006e0514436818d07120f9cad3414581e208440a091ef0c9e20c459d87f715f2)))) (q (q (ReplayFast.packedGroup 6 0x59d412081c588de18fa078c2930292579c2888087013635b486a854b05b90106078823b002201040e286fb0526042497d83c9078e11bc21c41c5808208ec00880f10902142c0e286a90b1e15244d18bb90d9a20cc3d18089073a17bc8ec80410902142c0e280f1047615244d185ef00221aa42c78089073a2ee436688290f02182c2d58bf48c17004441d8719281a437c32993ff2c7e580448245ef81e208ec00886a90b1e02241ce8bb90d9a20a43c082930a2217bc38a82e50292490c118804d132a0cd46b68c3b1852043c9b39375183d02261498511293a4d2c1cb867b011117be0088bed0b574c2c4ca454980222d943668827106645543d18293134614442a48bcf16f207c47f383db1ada0b9404d92428a93004414985110f4615242d5847903e23f9c1ce83db072e0b9404445ab80222dbc43d8b568a9316ac5b841c58a1608ec2408041002203c414989a30a222ee43668829104e20c441991550fee1e8c30581c50db641a44ca864304620beeaf3851f013635b20e2c23b17721b3441887f7104e4554414878105f6071423c8d8d03e2264c3ea41c58d9a20cc3d188270f16455441487d30f020c5c2a48495182a261c6a8934d26f23a8ca9d90fd0506197432d85a7038915262f786091a890bee00882fb0a92166442e886f107515262a48c728c171f943e9823b00222ee414980f10c162f3c5e28b7917562f742838fe70c0a572a305c7a300220a4c28889a30c1616ac7f396771ad916ae14e8bbb119a233c5ae8bc9269a3a8ca9d90fd0cba196c2d592588c172dc45b5853d16dd15263048bec8a1708ec240804101e21d7c008428d88ea162405b851528564afc9af81d50a1612cc04c8f4924ca0a32285c679051a55ba24ec60517c11206078823b002201042c6870105261b648c7869925990dde14992cc85f731c43048bea84674fec38085e8808303c411d8011008208cc32683a105f6120436642fb84760044078804906ee0e8441987a310621fdc413823b01e2004418782fb017e2b045708ae715be0c4c30287e087431bec33195f31fba4a841e3843886ef20cc3d188310fee2aac05f8ab6861f4f94331947b0d421a6c45f90fe84670104078823b00221bec33184f90d0a09ac143834d089a2d6417781e4808308ec078830f093a1b34414883110661e043fb87a306ee163c2a4864d16862bb455f8ad7115a22bc7b491d903e20c5c834899506260b0c1d0810f0082184c1199375103a2bfc5978a210bce142c2cd88888a9303c41bb823b061e1274326860b04761b3441987a30a9220c43fb882701e218ac83489950626043c30987568c572b345608b2b159515262a48aa88c17163c00880b70a1e123c30685c791fa23b22a4caab297a2ada1bbc37704760c3c24e86cd10661e8c41887f710521f943e9864d0b8e15243058add297a2c5a305c60b0c560e8c7b0462b88363d8423c862a8b8f03c411d80110b1211d42e391b10966013c217860d0a36123a2e3c23b0022171c07847298b2659422e3c67d0b8d0c3e35786b5061d127624e872901e21b343268829104e2afc56b8b4f0f02474c1898605021e1d5e386850325bd1ca6078823b0c9a004427c93fb0eae47bc41987a3104e1f6c8aa87010eba1dac3948ac28ed71dac9878ae115ce558456f476b95962b44ab08ac88ebb1c048b4960b0b6e164c17c914105d91d5e287893d2361127624e80f109f21c0411d86cd104e20cc8aa87a30c9a2b0c57f8729a61e2b6224ec49d06ef19341bb8abe893b08ec0788011093a1ca427c8701069a1a141778b59089a16ee13581e4893b08ec32680f100221ca49fd84f90e0216341a6868505de0c3413e962f08de208417c839f2aa616ec02995790af207347c9423b806e08ea240c6b30d6a1dba05cc3b5294a1c14af18693283e02e4379423b8c8a08ec35489d901e108ee11d849d0eba1204a2783b50da220a43c080f10eae474c45992828ebf162405b85f48ebb03c49f183050526490c288939d0136489433284f520511b6e6c68c1c8bd3162423a91cf0d2e1a542bd933328f6075433392652ade56ba24ec23b093a0d7a2dec3b502111276078848127c612745b28bab0d9a20a43e985f5178a53cc5c543e1a7c616349b586990d2a17a211dc0f11d1a08ea17dcb3d159a2c944a18b308477120411d82fb07c212042cf86da85f70d7c2cf82fa847716f411d83e18c9a0f8211dc0f127f6120411d86db8c9a0dda2dec0f127f612041af823b05f50f866c68b1c86ef3634590430f8c9a2b5a17dc64d157d08ee27c82fb047607f41f0837685f715e427c858d0cc608ec2da85bd061e0bea240c645006e12041af80f10db647bc41487810eae474c4ca8231118e3a349f192832a160a2c45981f9073a55bc47a47579b1a3a3460c47298ca60bb42c993208db700dc078848123de20a43c08e8d23d22b4c30492ce8d8321743ae91048beb11d4ae188b70d4222fa2f4c293269659149ce90ce890300dc2404549959a2b1c565853da7da15249ee44818a7a12042f480f10e06171cb1c8305090245c48f7882722aa17bc4518d8d182917be6c68c128bd303c438185c72c720c148f7882722aa17a45d088a3173d17a638180f10b8e0c148f7882722aa20a43e987ff0bd2228ca798b828bd30c145df8b810c0a106c89d86168b8f473c34b8695091d) (ReplayFast.packedGroup 6 0xa4011966123c2499416f836b002101be33b80f900d2009c9908021003e137426c866504d24c8400f827700de3e847d58e8509de3ea2037c5ff0e0217dc990801f04ee1614b298133067605d40e481630956586487c90a5221601bc76840f9a6421c04b29842880d31c04990965308524c84010801f04ee09d44f540278e02594c01388b9023e2512013d3210e02594c09b85ff0c8e009c5be835f03f6511a013c11f198e04540fd8a5a8043008411887010bee1614b299321081203e40348d1f004e3422034c64b00d10cfe08f8c1a81f301a49908fde80d32f543809653004208c42fb8585264210246cf8d5d004f141c08f80f8804319dc99087012ca610a43e585ff081226941c3909100422dd40229191057646944e18fa080431c04b299321081210a487080db212217dc2c289a50bfe50ec26e916f0042009ca3c912900d201647d080851f62058ca428201270e3d7c924833f0e3a0af49824387934a102421487cf070e50ec01394791f3e3ec40fd83ba8f9f09fc87b4021a64217fca1d801b0f9e1c042fb943b003600ac013802d0b0a4c848b793b32ca6102421482bb10f6008475695491a5d21ee38085f70bfe039403d948503f605ec505877d1fa91f2e3809653264210a4204912c8883192c516429f8c9a283a030c29f10f60182007c019123d001e02087c0800b132430e8007001a003c00287cb088127568388ea508ae41d24e8c02f1f6e552a4e1c88b1579267ea848aa680af214c02b94c08db71b6c96f4999854e0f6a4bbc8ff274d202e28485a7101525a618983a32729252608c94ed12231e043e9891091ff1f4c3c084948e7723fc39d491186621a3ca5548ff99a2400c0248cd91222252466b864d15e60a4c94083010462490c92f864b132a0c446588bf92696523404c9265038a513240cc39d10b11cee01b8b7e8db7144c35089ad084e184a336c6cd23de1ac467c42c785260b2207ac0f5058d18b66b6839a8bf3037c824413d858204f22ecc6730db10afe15f90a31b05095612a95dc8b53087c01b824c893f4dbc35195c2891f0c1415b88c7205218fc24f960288870e2490b442b889226d4aa384ae879b08d401b8b62870720a441387e522aa1b021b2c6c70d8a176219ccf8126610b2e6988c09074631a215fd0a30c59096654c8a410746293a125c02b0bd10746835907108aa3a920dac0170671069605892f681e739940d2845712d103a679e8e7108aa3cea06ccc5f14ca50145c440cf81b2429407480cf0d8a1b6c0248ed1214a01741e586fb0856440410e84570496442c17282c101a619d414086f12222218c57e84c90c3a0a7482e8431036a48f2067c2bf01b239041c194db019d03a61a3883504fa09dc7a190d721120b042d440cfa14a017410595f520ba1be40e895cf089a4404079883501d209f413b8f432216033c86b958700fe12ec2fc40f3ab9e1134099820b20ba3f4407985fd13ea161c10e88fe81e7573c226813304164174afa858f12720964322869b152a123c07941d1a0ba3e540e88835034e3d0a0e8cf9520ba0d1c76880d10e3a1cec40c81d11fb50966ae7812f1f6e4cb206cc25f1c8209bc76880d90d8a1bec024842b043a440422b910b0cea56b43788365079a1344201956f0ba210a44fa897881e7390496d866c81b30afc134908904d6435c1378ed104be536c1a3820b2bea007c82e86f904b204ccae7858f089a110c16584f101b23f6c07980628887173c33686752ade0f0ca934259a0ba435c7ca825903a307440d09020857f536c15f86c50df6110c215d23327661bc215fd4db057e10acae7844d22010afe15f897912ed110e880842b841641744ea842b03d2110c5494285850a3b4a4c3c64d1fa125de7d88f9492e741e451143838d3a0e0a12ccfdb1da20d1cad28f9504b203d49ea41b78052005c12641b5836e06d47ed81d1204119c631b867092bb2f4c01741a5834a3ff40d28f0d1ec51eaeae787aa92af586cacc4943a30e207249ec99323b64fb2487d34b07751e56a988794920b162c95e48fd825e25e247accf50b323372461d56f096d2116149934b1fce0e744228762915f46fc0d848ad823e359244ec11f1ac5223e9e692889117047c58f48898092318243dcef51d560a947c4487594ee07ac6aa4869ab9e1cf2432cb4103d6288a42fd0d10dc51cc601b873081b3143c16580d9127252a4ae6807b125513ce059846f09e658ba1c1c6a10d4a3d1a165c1d105960e0a2f4d2df085a14ca146c28d0bd12166190934a909b0134927484b8a0a1af4a0148258892209425a48478c1a45f241bd08d211e115c3cc43838b0e0e0a416d56f105a55ac917482daade0314898962e903b08ac4d3481386420f149a54811a89a59522d7c5af005d0c761a09265052e0c7431d43838a1e0e0a3f7c1a125111f56028824c86df1b141e2836e8f8f11bca264323864648223cad2412c5d0d9e19083668edf1a0c259476b8b1e4f4a3aec3cd2add05360a683251bca061a3abc6fb0cc64f6c87f86f103b655ba36dc02906460974abb46438602490a230c60f08c118ae126821f25a9184e1a6863d053200ba305c46f219d17be4878e568b571c0c2f445498e3228f441d4041806e0102285c4130c2d12061ed84bf22f10b7639e850f26ca576c42f423b8526579c04d80990a22021c6b690d5291a)) (q (ReplayFast.packedGroup 6 0x38a471b845502d6001202fc05f1c8a376c72c8e531c5e06e40b58085098a489a02fc0d700e2017c6e9843f1c4501c66ec8e511c9a390c716816b099202140dc922680bf035c02f8e5d087e378a02fc05f01aa132471884cd1c5501667048dfd1be637fc06a8df4806b1a5c35486ab26660674aa68069245a0e3c2c4808b0abe121cb1784af0162031c07080df012e1a1496380750c4e0a6401783f3006a01c4067805901a237dc7008dfb1c0637fc22b82c3010a12e42dd40cf9bbe37546eb8ddd1bb6021425c805f097501c638e87250f4a1dec2348e39103e391a01acdf11ba2385470b8e13006a01c4344846880eb1aa414d802d085d01a62c4857f02b65964034946f13460c0403a82bb056a0264145885b2ade1a1203ac15b0b1201a436c946f134617d4b2c857f046201d414582b10aa101d618086991346164c15b839301320e74515868509c613e427a944d219e59d41b14069806e01d4369815b0b121bec38080b70ede59642bf80cf10ae0ad404d87cb0aea114c0ce875f047e47c41c88fe510ae0ad411f83910e06026438086fb1e9220140088137041a164c364839d00d20b8c13382650322083a034c7010e06004437d80690ca619e4257841327221f3c1e786de8f9f004452646c9802208c41b184e3095e104c9c88a4d00222a1c1e7c83f10861f4c3fb852b2b6e28843e74391ac0221a21b1c011026e01a45268a8728b220fc5e68e6d1871083e0378f94819f0c042bf815b0b124c745e580c300ea1bec38080b70da61dbc04d87cb2cb21c0c04c820d056a09dc01b80cf079e4e5c8a7842528f209d41348189041d033e2c487030df61c0405b86d302b61dbc04d87cb0afe01d415a8bcb006e026413b931d033a596410691f104ea1094a3c8191019d01d60ad85890df61c0405b86d30ede026c3e5819d0afe59643818099041a1d7c147828b071e0e4415782b110b600bcab780c517be4c7426d8425080600dc7f286c90ff609b413f838106c601d476e8a35250a195453c47fb819e079413781908f974ccc3528f730a39056e180815b08e202348f885af85760ad404d828f005d056e23a857f081a11c42368577011a162401480170652436476683991972215c14580990576230c0ad86d30e061bec38092b70b5e57120adc01702b516be36382448aff16242bf87cb0b123c7c2bf857b0d2e146c3b7809b0b5d1f3e89b8bcc8edf1624b2c88530ede0f64ab747cb8bea00dc06547c783ea21442f347b583e24d84368839d2aa220c23aec3c506421ed21a4c3cb0df61a143ae943484731f1c36283cb047221843ab834906bd08e611c87c79472010451942398cee0b9437d87fb286a28e4514839d04711ede1ce83a310b2289a358cbb10a06104c46e94d1178d188ea508d5e82231ac408886228e6b3a2439a415b82b6408a3d0cd550f421ec67ec8d5529b631cc4508b171312204c14988591aae0e748f787191066194c3d1863f07aa353c172864b2486340c04c87c68f4301046a747758b1a007a3a1c4df0dde1ec2266c0850977207c266877488a7503c2e7425188a612ec12885410e861edc9744753802e0ca49b7809c8ea300aca0a4181808e060432845ff902e17fa39ad16f0aa51afe26f80c4820704cc09781030a5d194601b812e8bf301541f445bb83721cba2a8d56f10a5149e73484c087d70ebc1f544ef806e2e8a249d447217510460b38526870f41dc742430984f616ea0c2c507023e4b120bac1f10f461d541ed841121b504de5a681371b7e36dc0ba8dcb0c9634cc0c2830882eb36dc0ba8d63169a0e1c654803717b622743228dc91026311c30489bf0f0e0b943a99243011e436a0c2cb4d02ea358c1c38ca913fe0a4c2fa8da30b32589462383211fce4dbc3f594d882eb2d346df8137169a05d42c783870926372c3548ca913fe36dc0f886451b920a4c2fa80891b460e742cc83d72c4a1e6c6239155212a3e040c2449393421aa45a6947f0b1e34cc096849289bb0c0c0d884c38ea21d4c8de87a113320cd21c6c6a306660e341b943fb8642577a0c2cd870b4e217a09bc387195204dc1ce83fb030a372c1d18c4710b20c84ab58735072657f442d84f7004d061609b839d0e0206142c68cd32401061669983fb0cc6124a09bc3fb030a198c09b4185830a27fc26184df03b628ac3d88857248602640ba44c39b7e009c27c906c830b1c040c28d6309571aa44fc418599ee0fec290803717b6047c2558e3f1bf651e4099818500a650ec2a844ab823e1c047b795e31b4634cc28384170bae565c62387d110b250fc8e3915b1b91124e3238dc887f70c04380868509f205d21c3c3fb076227fc1d98b4d070e40a4ab7817582ea34ca1c3c3fb006e2f6ca6d8c47076a372c35d839d0ca6124c3328dc90dc220fc32387811a663a341c34493969a0fec329803717b6536c62383b51b961aec1ce83050f620a4c15a823120c90fee5a68efb04ea36fc940830887b30a2c15b43878c12358a1b5c19d0ca10cee0f5893c85bf04549ff81eb115d072632983fa82eb192c6df413787b2372207cc59309864b82037d42100823ec2034c6bf0d6e313a013c03700431c04b2993210bfe008400f85f900d2009c07c806f1dea3e847d5849316f63634657406f80de17fc38093210042007c13b9653026651e4395833b02ea014410194850402) (q (ReplayFast.packedGroup 6 0x64c67a86af0d9a20a43f28947007a0034b1c8ce519ba4f74661403da6e61c0467a86af0d9a20a43c0803d19ba161400693e10c5e007c7718b84807b33d419086af0d9a4d9c39d8157072a00f41c9415786421abc36688330f460e741e083c30e320f5432982e50e023f2c342403d8d8e33d42af86af0d9a20a43f287d30f021d3c4a7895303260e3c946815719864ce49498a612c962e14317831726ae0cd473e8f0f092200f41fb842282af055c9599376844b33d438c883b0ca6164c1458c59052e339467a87190ca61abc36688330f46510c1ea81df05ca15e4b208225128d0a5e23c8cf485171c0c18283af1a5a4e4c481902907de0a2c0768baf09ee464a14acd8d0f41099e5e68239019e2f1a129d44d10b108e65e481db979a076c0208bc683b7076c5e694c9104e45544178803179e08e41af86551072528c3238719049e2e4c1ce800d00ea1b1c5d6423983b62f34a6488330f46209c8aa8bcf0d6e2dc40cb829d119a233c11c871924064d8c1ea865b0cba56ca11cc819032d079e7ee86fb0cc643fc950812110ae1d5a0edcbcd16e223445e38041240e1b141e588330f464874a30819ba1fe47ec3ab4197956e19345e3419185ea0f620c0c231003d05c635986cb105e200c3de88290ffe181421e8be1228a185c150921908b904d675981970351046e56a8abd0bae2c7a05ec0bd023600dc2c285b3139606049fc86fd0b921c8434e857b10fe13c42fb8981030611941e386f702e2090484c84450e560a0208dc11b032204d40cd4191806e219c2d9858503220ff209ac037026a219c00893f90b0a19a49c3838b19823ec40dccdf90bb1066e01b88670b66161439681918d3a458a0b8c0eb0b661bf42c2872d0dee1a7416a857b09b24fe42d98baf23c2079c43f416b860606c202fc05f15a903de24380f682b7003412940d5806e032a068c6ff2839032e51c8a3328c20a7c0658a3b04721102065c0cf14521edc41d94430196164c0ef8a2f0b3228c42bc84408197033c51487b7019620ec32985932ca21102067d4db0081032e51c8a290f6e1c62063d0cf289a004205bd4db189502ae1bd8aa2812f00dc5c4408b8626212a03ac321096101a619f8b6280b31c0402bc5f30bd6009c34240218bd60082006c069006e003402b805900320c847ea80310aee032a018c0050b1200c433e84ae801b00c403480050e02162437d80b708ea003447696590a2a153a02cc00500d21c0c43c4057806e00c4034800500b24ee2018c589000a1c0437d80b70062109428785c7006e51c4213805900d21c0c33e962f295221e43b587068063001438085890df602dc01880570532022c027851d117e4364339834c8063001403487030e02162437d80b70062596404b8075009e02ac25940758062162400287010df602dc03480750e061b4c33e962f085e02cc016851b080a1d842298b512b2a0042055d56f100a21e204bc589000a00c403480970cfa58bca4f842e812f013c33e84b2806300dc03480050e0611c402c80cb00322e9c0188fd48117162400287010df602dc23a80572cb212cc14b956e80eb00a4a7c4059800a1c0437d87030da601a40658589016e11d42368471174e016428a85c508ea11c45d38d6d27a21b1c24c4059ab8a35b41ca400d8b12001438086fb016e11d402b96512cb20a6433c80ab24c90016002858927c201a4006847500ae16a42d294bb00b10036002858927c201a42d2800d00ea2e9c36c8699234101d603480050b124f842d2963900b3016481184ae801b16249f080cb001a15ea02cd023109a12d201ac1f115b90016002803500af162423a8f7f02e257a4af586410c7e0dac0cd86a10cce4994ab7857b012e015a01ac069000a00d42c480591d1a26bc185965928021a64b1b8393076220b202cc005006a01d4008805880eb16249f0832100ea022c2e483c507961b14054938d295e56b4ab7932b0aea067437584b3095e109404b802f11fa089c958408b80d2162404584f909ea13f43408675016e5134a57819b1d4e55ba045c4b300e258ba03ac32100d2162434b959f0b0215ec1c988050e8655bcb18868480e30384ac7405f879a310202cc06916a100d6002858927c201a4046846d08e2032c2bb8059135e01c401a801900be18b2038c0cb011a1a7c1cd805f83b60be43a1868509fa513443c40358b1200149f080cb0aee00d402cc699073100d67c1858927c2032c2068069135e1a9c018c32110f1001600284750b1200c401a846d011601a436c86991faa0e5476682952ade016437788bc80b31624002847500d200c436c803508da1a647ea829501163b34ab79299117900d6006857c806315dc36c86ab0195003634b86d8800b162436c808b0b12157c24386970d321a4c2c0857b000a214c25a84f909ea13f4ab782d719be216c15e9487227a14e48b380311c3e38f471c8e291c6e0854293800c806300c47188de71c5e387426095031d6500c60188035247237a201ac215006a1d943bb800d249637ba01ac7c324ae13047598dea8063389c7118e2109923a1a002c69726660e3c0ce85890af6160434986990d521aac0458069245a553401a84f909ea13f4927956f1f820b5c66f885b003600c4a43913d000a08344598208800b14e422580051c3638447068e1301aa383a002c44b00b2017c71a8e3d1baa) (ReplayFast.packedGroup 6 0x38c96e42598416011404388f31eca3f040279331176a00bc057954f080a0ffc0ac871f02ae1c247478259014a23a4ae1832311bd057e0ab8c5f19fe33ac6008969171102ae05280411fa100b601680ab0dfe16f2055c6a923c61aa4361850d005a04348c380ab0b0e1cdc43b9300815700b414980430a1a02ac36a85310a5e19ac4fa86a30802570a055c2930d861fe40848079079239541ab8735093d00b6021802d00221bfcb1c801f076a46ca016ceed006e010c055815f005a239c4f089371216529418981f1073a1e0c11893ea85e7006c7f0874a82bf1b0c37f94cb076a170c2e685cb294a2404179815f03fe0342016c0ab005a508c1dd402d8a1a006401683270bd2229c2c3848c85570ce49be424592ae110a055c245002a02ac37f86c32996170c2e685cb048e240406280951f4d091605586c3006e010c354824505fa0344a6583b50ae64fdc2e182ab19de1eac1ff955685571b0c0cf802b0715096e86a8385072d091605586c321d508ae18289571dfd02ae77686c30086143419f820b0456560c12d92290df6091452b80ff090602ac38f827701cd096e00b82458df6295ca44422b8456091400a8051009655947ee840c848b08ac00a8eed0416010c19f86c31fba5594a33885723760254497422b8e6e3bb41058043067e1b0c01b850d0d52091411586a3122a35b41948869090602acab281590ad624ba122c20b010e531c497422b8d52143484d87371dda010c361803723c60294105833f09064164529825b1f9a10bc497930d07f902ae19f820b002202ac0529058832300bc6b68f7282ab0f340174071806e268a021c12900e20c841fa86c70a1a1aa40aa8f35048a113c205900f032200dc7e6827704160a741348271214a59e40d190551d3a3db482680430ee1064613a807082ab00cc094807106420fd4363850d0d523cd42278fcd0a1a14d436a837d05fa0faa094c3211406327426d86a9288a112a038c2ab02aa01c40a983210d8e1434354937d02524fac4d38191045647b2155c2ab00e105563b58071864205541a183f50d520c0415a82bb241601c47cd875b07db067c80040718d8e14343548f350456184400d84030e7a14d404f86d501c601c20aac15506423cd48be832102aa1b1c354819082ab0fb40aa4423906e1e6422c85c082ab0fd442a81550846163ca75415582aa1942217c611048a006440e4423803e0eea206c8570575039e41a80e700f50ff641a81a287ef0c04acc43f586420fd2069c0d305821e3c09e43f587ee3cd4306860f006e1b1c354937d07fa05541fa93eb005e013c9a943f593460fd21fec8471e690fde36380371e6a183c30683f70602143435493ef23da4fbcae7870b28be04ba1fbc50d02aa504436387510c350fce7d88f6c814b11dc052402380460fb601b83d9826614b438340238052008c01591ed03690f3e0e786be879b088410f865723450e46217804f05750e2e01480172372425a1bfd2db16e90d461a888f286f719146c243778c96342a1bac27b073d080610084fb0fb90d9e997917e824b1bf42df81250b690b4e37580c50de60b4c342436393aa174c3d742e985d228440f88a1c85d307a41744035806a1e821a8c0290046508c0da424b92f25824125819e86831fbca74433f806e0e2a19dc653266d0c8e01b80cb06a200343228627151236342cc91ef14e20bb44158e8d0c52004419088408207040c29b4157807a055c52480cf14c9055e532815704620c8c531864d2502284a0abc04914ce1abc1e8832314c600dc065864d132a284c51f8859073a055c2f293628647191401e431b8d661b2c41887f726f649bc2ce86f90cba196ca8985de85eb1f643e987550fe6178a177d3f123a5056e0ad94d485c7045c19d42e18b1a13ca16bd3e30b550b563078366853f3af41a0429b87020c8a14bc37f2c1d098e1f683f082df012c0b7412185c20482124c5bf0491064628b826282931b141ba41058e020bba061c4d31fdd013608a89ce807b33d467992f5007a31640198b8501862fec189804d0c5e0cc2061c03d29b6316201ec04d198633d401e8bfb0642030c006810519ba33cca8a91ee820b164c00688f52642339201ec1050b2600f457c953d0292013467a89410af22e1431781df1ffd052601e8ce5020a23d4006856c820b33d401e8af928ae0a9c01b94f517090136679804d18b233d44a789530d5e47bc4138831106645543fb87a30186121c0068cdd26e6339442e88f50dc60e9c0f88480818700f42b6404d807a3a342b6403d99e633d40268c59018647bc414878119e200cc5c2803d17f6191c8e98cb71d1a18ba061c3050e06052406186a3269e194c13a88e10e31030e149934b073a1c64329848e809b00f45fd895519ea01241e883a319e60044149829719ca235439d829b06ee4dbca4680b10186199c17a8191068258fc0a4804d0d421a6c306939f06d604142ae429b87a200f4679801119ea2fec351831b269e2e14329930b23a90a5e02483d100220a2c5fd8cf526d61dd411882250d460c6c9a7908117090896145936b0e020ddc112934a85170a4c34c918f06ed08963338120807b536c62c832119e600f4a6f8224807b33d467986af0d9a08944148827073a1f948aa943f032600f43808ce519e233d44a3800d19ba23d42b3862910b900f6112839d287e))))) (q (q (q (ReplayFast.packedGroup 6 0x6e40a8818b12d617d44c7818b0372054441987a3130604ac3f28781010202140e0823127520cba0c5c1b902a21f943a7808100fe062c0d7803726ae06920c5c0810e9e01fc01b818a838306ac02680d90ac201020d7c1ab00fa17d20c5d357117505460e081af038219340a8818a83831f940408085131e25d499c800d137506e632581b9006e235a0dcc98f02a302043a78150835f193444941ab835606bc0dc864b12f506e632281aa835f06ac322804d01b206bc4ed86d110521d3c9a141af835e20a40d641af8fca16340408085001a27049b593390d52265a0d5c9ed035e01340dc8809105606aa0dcc1af08620214041911313ed06be21881ad1052201c02680d907a20044042808313da181c1e2952f0c6106b60ac804c835747bc4fb40d9809a03640acd2070861036606c8829035600dc88c874f02b2020403f88d726ae263a0d5c829006e06ac118878129b6013402088f7219a235a0d5c7e5009a033c381804d010202144dd9339131e58e400f41a581020214460933911910566067804c81b30364442864d124d036606c8037116a0204006892102b2245c2c786a9034a01349b5804312464cfc48d41a5809a0104493418b806e220a0c4c64d0079060e2ca91490a121af421e840e82b30204042815882ff508c4d68029079a1182095c037118103ce01b8238809b013449a8081010a04ac4ef93430e9a471c07989c502fe4a248f38567115226dc50685930c921bec361962d140904ae09580f3138904ae380808100fe157c0c187eb0eaa06bc0d6810f03be06244cd9357025506262c587dd2c9e1c6c7e091610bf615d47854183809a020404293390ace15a44cd85930a0614242c589b7121a582c8b4898126b2081a0bfc081010a4a2499c91e7136e266c0168a0c82bf40dc806861d2059038630e8f0881bb01f406283470102020c47d901117b20374070835d06b63a4a071c9f70c9625fa06cc9270c96244a026c9f1009a1914502404d81b201341f080e2809b04ac042808101e62714026899b02b34ce43f5875502a301fc9ab404d81e62714040808500fe0544506804d035a314c3a68509238e0562026c1df009905662b389b70b26532a026c151141a013451b887c82a303cc4ef89c5010202148f385990fd2210c0a88a0529b6242435d95a30dbe0e74329949d01b105463238e8d12f901364ef81eb01e6277c4e2803711ca05444cd8085009a4f3c4db415182323cba026c03713be03cc4e288e500fe1aa40268a0d005a0b7c1d48908809b020404291e70fd61d54026412b806e239206cc0d9115103ce00680e392fa192c4f840d98c9a27c2060c1f3132502ae14988b7093e074c31f4087a67e45240c9845f093d01be929812c80ab10d4387402183561f8c8eb401d82c60084037927107663bdca6d830b0e0608248c98f29010e037cb1c80ab1eca23cc300815900aa0072055c7ab10aa112c23e861f09120302037d271076648ec77b4021a4e20ecc1d88ef7004221ac7e5402182c6536c77b830b0e064dcc342813300de00840dc40878266083a027d3730086021c0278769015603642ad89dd2322082c0c1861f01c502ae043804f2322043c0168043201e47e4105812b03062154055804113d600f2055c229068a439c05585992ab630c4a4d8bc281573fa418f817f1339013e055804f060256aa055c0870d524174055852d26d6021c4fa84051a6a14b402186a90312004449886d881574174043804f005a010c286900f01562154079815102be0626064817f8c9605e663681f11a4d057e42a812b0246403c087802d00860044020801f27ea08c419a877f22aa057c24494e1034a0b1a0afc2cb1a46346c69895a3181105468b7821d02ee156c2ac835929ba1a7c9b740f3807a010467581f118bd038e01e864b018103661ff89f4818300f40208cbc810f00b4021937d12f2021c060855b02a2038a060d37d11e625e42868043009e021c060819f005a03cc06c81518a960ffc8b7842d00aa007c45b83ba81e74df4479850d0086013c4bc8087018205640cf8f65123200b406c83ff085a215c17940d981b2154a060c0c101c60544ac181cb067e24ba071c5d30ab5021e9bb804f0086021c0ec81cf01c6062c055905c81c70cfc13c8188810f4ddc01689790a1a4df44798043033e021ca7280d98d3e1262043c979005a4ddc2ea84db008649a4a60820d26fa23cc0cf905f0a1a14c42508593009e4bf4043842d00aa007c27286a30931021e202863b002224bc0bf80f31802317c67f962519d5013e022802d0086013c087804b2bf657e44fd80af2a9e0364043929501c6403c055834b007a4b5c020839302be0ac48c640e393ea24ac1ff861f02ad021e02780d913f60114021808713ea2ed420283ff0c3e00f4ae1804105e1021e021804f024600b4afc954f016602bc02580870a1a1aa48078855256653048e2855312861cd4017840b01c6570c00840e38896102cae183ba81b300b402195f92a9e02bc19f817901b2403c42a92b329821df41ca40d9abf227d45da852d080a070434f80b3005a010cae195fd00221392027c087005a010c286937701b20cfc4bc937d05560d447b2804f015e553ca60802f033e0ffc8e2855281b34ddc022802d008603643df937c81b3011410582590156038c01e958500820362071c34b0346) (ReplayFast.packedGroup 6 0x19841ce86e10c9647743298d13266e35da0d2c1370da220a401b8bb311fe34fca71819d026e1b4441987a310621fdc14e818b190a26ac0d28d7703e2476451085e707b6071c25e80db058604420d2c19d13621c0427c8645266e1f740fd8d84833f010409b419d965219346be418b9afa033c09b4187a8a24ffa0bacc7502ea010463d4175a03e31ec90686d10c96209c631915502ea1e8463b853b10b2003463e839d2c5631c20bacc7718ea18149068c7b006e2dac0ba8f8706262fa436888290ffe192c30b864518c6104c63c95e322e60a4c34a80990f0a0a7a0bacc750462483414e864507ce31e208cc3ad0f2e04620b8c6a9230e17e43ea8532802f1bfc36194cb23820ed42f689010b9a067ca4980168003000418d4169800212ea0b2c001244d057e00084be82b300046664151800250ca09ac0010e5d04ae00087388233000493d4111800248f2080c001104503f638f81870099038e07e80e300920404a6d866d106220cc3a387a3022208d411b928115b204540f495d727160f6a088c101006e4dcc0248b8b02c6192c5bd90a916fa08cc24989d71701040601b810128c219146c68cc682031aa4071877526d503f69b98163009200dc07e8b8b16fa192c5bd810113ae00345c04101806e124a07ec163006e03f48f7882909263d7207ec0491996046407740e3809200dc11880fd01c620a433640fd8e0212ac1188163006e124c07e81630926012433688291eba22e45c58b7d13ae192c5c085f518a903f61188049006e19b44148f5d2151038ea3086451eba04649b98cc681c3261c17440dd884e086206ccd1b0c8e3672053cb35166619246ce409d962a19346a340899b1a3522042c64d1779020e6718dab1b4a00040428347006e2f14368882f100620a43c080891392363418b8d4d025235cc6d0843d093a020c15082cd083a105410d8710810b02146d04089806e2f145478dab0112325436888290f024ffca6d8c32811336ac01b8a8f178a02246cc81f3022a514c36880ef106608c415381751671022601b8bc51b562a3c61686cf105220c4419874f0f021d1c3d193ff03d2045418b8f5302da0f5c7e381c3058608c41d680f70f221d2492b8134810f0464488408382c6021c61980831a9a36ac3268b39008635cc0b88da4810f0d1c042c0411b55020e29080371a9a2f1408f88711b55005e0cf801704b501fe149836b26dd0136828881b009a295401b807f046221b44b9407f809a2954381807f152e0c2c2cf8aa7001a267c54694db148e020c01b90cd0195020e3bf878722aa1fdcad185e1073a077c1f7407f809a295440d8a9f07c20ab203ec4ff01320d9a026d051103601fc53b858f0d5201f454683d108a251fc044936b026e2a9c1ce8a97009a0206a2a962a80ff01f4546803701960f44283811f153e193447f8a230f3a20fc09b8605284a291c29d8859154e0e7435b804d06761b8203ec00d10350196099820b014a0fca031d34b05260e747f39604809b295405283d68097078c2d185e080171abc0f185a323550006026800110520562004c23b01e100060d6800102561d3c06c83d1006e4dcc9a182388003000404380090c9a192c44640099136193c4ba4001810e0cac09581ab00fe020c0008009084e18ac2d48bb504ea3caa004c12b0f0200041188335021e0cbc347808726ca0022000c12b0b1e06ac04387810002109c8f9800b08ea00263f28081010a0022005c58f0f02109c8f987e501020214032804b26ca00260a8864d0ad2225a000c12b00ce01f43c0812b015a021c417880301c600042c7807d0356037414c8924800301f40d580ad01ba0a640178219062600240538081010a043c07f80fd066a22c4070926b249e0274916922b0f1a02cc0008ffb12be3a5c80c816900c5000607e80ff0d5206ac0058001010218dc31c84a30202062c3638365089210c40ce815f02ca04448198fb9205e3a6c2a087ac82cb1a2c34681650c49067606c808106c20da47fb901d07a640520b2c0090102057c7d790071d22402c7f9816904a1044630e8e951ff23ecc40a901681c301f40d58299005e03fc8f686a901b20f44040807f1e163c1c31b8639067e3c4c080892d08620d8422480e11e050376189868d00fa05940ce80dd11f603fc088802e833b06ac03e8081010a020c809864101fe1e4a06ec1ab00fa11bc0c58111005e03fc04e878d073602c406e418b833a01320b2c68d0b1e01f40b2818b09460444001419d808223da0c5c0850106420c1968f8c82cb01fc0418f21065a3bd2088c04d035601f4014822f0c1e184c12784310ca60442071c12b104e45540d5807d01c61a8428982190c260a6432982d503560364026804111ee4d341b989f681c704ac3c08331021e4b7a056c6a506220cc4087873d2bb635b2043c0d9025620cc3d18781035601f414980870a220bec0d5963900fa17d42c780d9009a0a4c1e88085010608c419a832f021e0c449b7934b291a0e741eb83d505ca490cb04928d0a6a128c31f90c51f9e02ac32986e70702059438c8880810f06ac3c0812b009a209c8aa807d010e295c00f823129760cbc188936f269606741ce80ad273e1b9432995c101c5021e026818103561e0409580d9009a0f4402787e5065e1a3c0a8864b12da25bc043937312e1054604080850ad226ea095c1ab00fa)) (q (ReplayFast.packedGroup 6 0x25c0318041009200dc3688829104e20c48aa87f701c6121c4f2864512b633a467e835f11fe331c021873b11aa1674895937b0096177c47182cf03de04d2071c951012f018c0cd8063007a062404b80e30da2041c32588290642055c1498859100a52341ce8fcb0e32194c99b8c510e0220cc3d18b590a3d055e3808037007a0124556856d11fe13e400682e115e21f743a092c32641041e01e864b00c61abc36888330f4620c43fb882722aa041c4438af715b215b48ec8f6903e200341d38af510ba057c8bc410780c61b444148037020e099c65a88ff0f42010c190800d0e764d9c66d410780c61b44413915510660c8414988591fce0e746288c5b2c56152462b40e38092018c0c48aff007a1b444148037020e23fc3918043012e22244b388330f4620c43fb864b0a46072c38080e309f2055c3ee81fb266d072e39d86b312c633b40f891d914423da42f381c70b360b0c06d8134812f018c067803c80c7025ca6d803d1296018c9b98cc9009233fc01e8097006e317c5c488ff0f3a20fc4a681bd8e020c8414988590a3e04dc4028785073a1adc7e586e1036f194c5ac4063812e317c19081b719c233ac78c8049007a33fc2cc894d00c61adc09b41b98b32018a04bc097037a30040248cff0d7606dc670831303723324283870d0efe18220dec03d0c0a04da0dcc1b90e063cc401e41b99802012467f8c5f1e3200f40db8ce1037233ac2cc94f50c8a08c49408cfa83733c641808049007a06dc380864519f60a4c145928124860894af196030d460ca42429589058d06de00689a483672374146419b808200f20c0c1250302012420d803706be01f4456852b0fb21e2430480b6830301f46b2412580fa359401b835f00fa001c6dc8cab03e223fc37d879d0fe60f5c1ce93df0de901f601b81b30da220a43c087d3030201f4092849506bd0496322818080fb02e403e81750f42001c0924181806e06040cd8ba2830301f40038d8d030106ce29d807d006e06b40d980070df6198c87f93e528ce0e841a683c90eae4b8cab78271061106ce020965f000e007c37d86630de251cc5ac41ad852a099a0cdc0b900fa001c14a8d8d024a05d20c0c0b9006e099c5b981258df61ed2045c3272c1901f605c800700fa022c09286d110661e8c1e593fb030205d40cd92e4830302e4092808b000e0f2c9fd86d110661e8c01b807d1b1a47a40cd8aab0c9a2dca092c08b00fa001c0d68ef305c202c62c686fd0cc613e49078125061a0b4a045c07d011602c402080370f8102c600f807d21c602f4058408b803e01f405e808b21c602c601b81b707d9022e04580b1003e08c44ca804114963082058c07d13f9022e14381ac80fb022c9c6808b0796001c98381b321c602f442b80c52c8201f427f801f04d201d4377802681171bf405e8007035a43fc98393e50cc61bc42df824919a606f40588cb8800f06e40d5808b039600dc0c086c5000d072e01b808b17aa022c01b8fdf030306e40a386fd0d361634779866309f218ec907846f05f216fc2da8bf72141022e0458d8d030107064ca8462811706e40a386fd0d36198c31d808b0b1a13e423795892c9210e2045c147017a1b0c0dc869b0cc618ec22486c506e6452c0e094ad026e06040248409085210f485691a9224e18643e8941b1fd2022a0e0c6c3028e06e46c0864b1a2e163437e866309f204143428049085609f430f408b9882022c6c041b9828e1a4c4c686c5035a0eea0d7c77f219906b605c8010830306046ae81ad035643ba0d6c181026e051c05e8d4b0d8a306c3618d43006e2ea46ae860508b61dfc88b4181806e1b1435681ad0d9e20a43c081af182e06045d141af8d8a01020d6c1470d8a02e40208011006e2e8c60b858d02ea1ab434d899503560b8458c82a71ea613e41b981df042e16d41868cde828f1b1436186ad028e02e40088041035a1e84367882910621e043f287f70372305c69e91d3038206bc1a08d468383051c0d686ad0d9e20a43c086c50372010460b8181830243320dcc147035a1b1402084ee835b1b140a38041035a1b1405c80110d5a00dc1338b730d9e20c441987f70f4602fa0d6cd8d028f06b40a386932901051e0dc81370d861a6c1dd86630c76112421480490812051a0dcc6c31f76345a0d6c6c3295a06b409b86c50382074c0ec81cb03721e820ecd4ad1a86309ca0d87d10949072e09b81c103a61b140e5850083a718143038dc2839706b418986c3295a04dc34887d700921f846a590c91b3d07060e086c3295a06b409b86c50d5a1a6c3318373009218ec8a5845f0892076421e81d3216e44e461c81cb1b6107666138d810626588a0e9c43d0306473485b8d9f1862072e30c841b0626500a0e0c1ad026e1b1436187a11a86306c6a58d5d062618143f08048837330e434887d7094906be34d869d28f61ba49af41ad806e2f5401b9529006e2f54a3081ab8d36198c9a740ed81da02e41dd40ed81da06b41c483df27ee1bfc0d581fd04821c5a076c1ad07c603b410b41ad806e06b405c801d009906b610181ab8dfe198c91783b5066e461200ac025002a09320d2c6f509be1bca0cfd023072102e60a2837d04ea007c01b8e8d017208442cf91e915a626cc972419d85b63d9c338418b9afa0dec0ce819f034a2a0409b86d110661e8c41391550316321440988591b12) (q (ReplayFast.packedGroup 6 0x3644074864d0da22cc441488330ffe1e8c149832100561e141cc90950a3e364c08582310c0a142c21d4085810a367c0b080851b3e02243268b370122020c04ec02d1f8902464e38037178601440488c3129362aec141810f1ae201340bf804e81230c8402188451ae102266a59525006200dc5e1811f03e2271c0448c312936192c84e80831a3e35c4a3f81ab03cd022642c839d12ed0216042808901d2024436888330f4636348ec881901390246028806d010603a401586af0da220cc3d188310fee20a43c081f123b23da41ce83a5074e21649bd8b23007a1dac2d085e709da024444a81108123193415387e715110226028806d010a029c041805100220244322808903e2010c95792ac8123014400886d110621fdc0f88d8d1a8e010c9bd8d6a810b00dc04881f101d200dc29d808328860e7442c808481d301440298041185502a61909496812f00c48ae4085810a2ad2048c35f0c8a2ef203cd0fb1da611548814051a9b6014403c80911862367c6a58313007a106c9f9409180f201440208d8d1a8d01e60288079008230ac4ca82311d1a007a03ccd9f0e0658e4b144051806e2f0c0208bbc805701b403c869b00a21b44413915510560c8401b802b1fc603a404b402b803e08c4368882722aa20a43f2878100561ccc12a87730d821a3c2848b8e8057216414988c507860f0401582c880f300dc048806d00a21b44413915510560c8405480791fc603a606c9367108221748d786290916345206ccdc5286e34c203cc09100da0144368883306422164149839d0cc20c04acc80b300f2194c38c80d90c9636cc7f38ca481b331bc8a18d288153020c04b885905260e7438c865300f20c040599598812f347406c4091806201b400f86d10642422c399825501221a9c28183830ee50246350817080a300c400f804f0a1a1b1c1f485f900a214ca036c03100fa1bec036853b078a02a419095ad1e8219a4914801f0122295c2e8815d125a00b4499875c81234e3454295d1029209941b7406d80621bec03e92f300a60104008807d18121084016809080a70d1c020806d003e08c40298037132a2dca036c037068e0104029806d190624a40088b73136605d404b8c9722a641a44148831021e1f943fb834105ba323a045c60f00520a64193808b2b1a195a071c60f0052006430940978b1a0d1c029804100da2dcc4d98175002224a427c8701012e474c9ff810f14a21c6c10087dd12f21a7435093212c92499431d84d705a64b0a04bc6b5246d01b61a3804100a61ad401b8b73062601b464b8097201205d204bd2a326ed01b60068c8f1252004403680190052183c14c861306e6194c652859905d901b64948d8d0f3e05d4b008a5080a71ad41a3801100a6012403686cd10661e8c41887f700fa00dc37d8663012e02fc0ed84f9241e0b941ed81df0fb9025e024807d00da0d1c0089069021e4f9433186da80db012403e806d005a0d1c0088091a6e63f12036c01f009200dc2d2913304620d1c02080110df6198c13a8b59007a08f4984899504ee2ae45ca809101d101260248347008201b400f8231006e26545eb406d8d6a00dc8fe8049068e01045eb806d00221e04866823101e101b61a3804100922d2c8a8882910661e043d1805d219a0a9c1ed81df03e2441c6d9405d806e2f5a029c049068e010400886b50d9a20a441887810fca1fdc029899520d208c4087801f13d237049ff807d1536163c9ba82dd0316366c1a08e771b59014e1a3803700822f42024c3470022189c35a83a300921b3438c883b26c6209c41984cb03761e2c3d183d5058a035c32f880d0fda04ac0a8805d069d01261a3804900a64a1ca9d4053806e0e8c1a380410d6a1c6441d93630cba196c2c981df0376035c2bc801f046226545ca88d3012d012602086b50d9a20cc3d194bd0d6a1b3441987a307461c6432d865d21fa0f540f681e1139a1ad436688290f0203cc5868110806300c413f8e4080730b0491c40319bc2038c02486a9006200e471d8e4f085242ac1ff87a7090e37b402990231c1638140758e248073012471d80311042038c018803d08b2397c07c854d1c1619d473182c500721aa4355810107a25054036816302ce4ed4702410181c600c401e84591cbe19d47318e5b098a03e42a68e0b058a390413a8e250202277470c40f9a466038a018c03d0d5200c421485ee806300f42f78e57007a115c07186d70d261a5c72f84d109f2126c07c84530ab200c447840f98cea13f407184d10d261a6436996750de5038e36b86930da61aa434b80e31bc200f473080f90aa617bc214849b0952121c27c857b1cae396c6f684c707f219d437882bf0c9a203c39387a50c8a119a07cc0e3136a041c0718de1026a19d47208e631c9e00e473084cf0896101c07c802b0d261b4c37886a90d561a5c2ab826d1c66055c93193b51c92381436e8a7882af058c0be81650376386209ac10701c61b5c354842909520ffc2d684872802014c8118e251bda381491c81a7057a11fc70c4107809238ea075c2a50821038e6f08e5f007a0124369868501d61a4c34b845901c6393a075c0490da61a149d98de124c200f2071d2c70aa5025e327811080c70b1491c404b81d60832024c27b1c8100f60318097009200f402586d11052251c32287010b1a23fc9ae8cc6809700dc5c34049807a) (ReplayFast.packedGroup 6 0x2f5400b8ca31b62014406492291aba047c0ed8b490a0e001c4f9813503ce370c09b93c50c0e509462040178212198c9178137007a05246c081b90d3618ec22f801709f20c3c6d8818300a1005e00b9504837304243318017245e43fc04483bf077a134421c950482930a1c2cf410996a2005e37f8149060a0ed40dc80d1021203b46e185891d1a005c00387cc802f189c36190eb002e09d410841ef806e07ae0868ca303d60134a8283bb250207b613a801c83d70434651950507761c0c1828293048904366e3818907a236c4064810d073a0e8c6208321006e2f540f1800d003254120f1c1db001a243c5a4410d87a203246d883d70f3a1e6c3a787810fa645543b18d81006e0f440648bd5001a34bca82804f0032357424b8f0e8033047c6ae801926e636c200cc11f1aba043c1e880190efe1e1c8e387f712f2014405683411b0102b67c0804e8033047c6ae810f12f2047c6ae83d100320eec027810d025a36041188dc727ce211200cc11f1aba045454f89f3015a00620f0cdb116925414746858f1946032401e81db021e4dd46c085950a1217843fa87df23ee04da0edc3030986436a0e9d37303a5076626e8b4883a706243808097153e01446ae81152a0a0eec940823127e20cd20e4c00d00a107066ae8037000e1bec4a48bd48253371c80d812918821aec0e481c10fe245548ef86df1d460e743298ca3293a072e74683ba839327cc5a495052c0219240458dc28383371c80d8db100a227cc0e09611153e00641939600838300f44278d2e83730ed404b80ed113d03ee6518703075e310418983b51b8e1aeca8280fb2c721dfc3048d5c834b06946e380e9001a01447468d5d1b620b8c4598a9e834b1bfc1da800d1d1a03a4003859f034a005c16840fba38e45545a8800d1d1a03a4028901b1aba36c436f850720e6194c07d870c83630e741d188591881069e3c086471b864a049b98231217e35720cdc03717a906461e995ba831709f41ba40a7814e31943258c82814f3224007891d1906193456f80a72756198c1808348814f320c05386050315029e6458c830c9a2b7c05382310c8a0642053cc89006e2db40cd800f0da220a43268adf0ffe191430b80a7190e104c640885910aa50346d4419b806e2db46448d8d02e903be644803716da04540778231190619343228adf03234a04643403180620dfa0c4c0311ee105fe01887c480e700c4039417d806224fa0b7c0311de1059e018867a82cb00c44d7416380620f920b0c0312825057e018822682bb00c4986415780621a0a0a8c03125b5052e0188402829300c48ca414180621b6209ac03128fd04ae5ea8c411b622f946c0410b9cde2164149825314560f72083ce6f289a0fea07cc58900a1003e0208005800a003c0298bee801f0014036800e8113198c0a54011806252e41f4400f800a014c07c803d18862b3c0078c2122a6209c3ed864f1812003402895611879003e002808901f2310c56780110a1a003c61a91ef10621fdc32781f1144230244c9859326be0142007c08926ee403c2c5850d000a00dc56788f90e0245a42db81072c160cfc2fe800f02de218c17c9586820f1c048b4859300224ddc4dc88f902464b9c176864f0ca6184c60440f9800a02240298c430d5e23e4008829301f23084027850d26e6163c07885f50a2252e461a80511ada06e207cc03100a6310c8a9882722aa03e4af08c3481f300443b1886f24dd0226002803700a6598a002c0330112001407c80410172041c4148781284221c42dc4107a3de0a8a002c107001a0012083c0b90082022407c8107253e04ac0288599235e07241764107a2d6001207cce8d000b007c1188041000a07040444005811200f407c8005003e08c405c8041020e007c118804123de20a43c08f7b219a30d46048c1709d244648d78050800b02e402080f9011200cc002813523de042c4148781028104d662193d71541042e1168051223202e40209421253e47bc41487810fa616e49f6810b00a1001607c8089008202e41c48e8d253e1abc09587031dfe3bec0ef839d26aa166400280508257010461a89b30f41042e0188589135d041e4ca8c4282031c1404b40f980621c1436c8775046223ac04480411ef6265460b4089806200cc0208089157203e43278b950b1a26ba07ccab904ce0c2c38180b917ae2f44903882722aa193c5ca800d11460142044c30b0e0600cc05c804117ae00f407c8bd1240e20a441388310fa645543fb808904ce228c028911905ae2e8c5ca84172ace14ac0ef950b284103e601980b900822f5c1af91ef104e455407c826700620c2c38180b917ae228c3238051239e2e5207cc03d00661c0c05c804117ae47bc41487d30112025c2ee408980621c0c7b7805100820f844758b95107a2e8a042c31307461e0a028c0510e0202240288097010903ae20d803c811303e407580891b1a351c3258d0081f303a402840eb806e2ef401b80510c962e44074c701012d029e3c087ff1eba0cbc087868d0a16593a044c0510b16022200cd4230052006403388a7051e0644a46824a812300c49b5408980624dac0284085ac52367a041d239036101460288037010a2dbc6468c931b1a05d40448c8f01d21934570804318fe03a4028806d10b24d14041408980a232443228c8e810b02146ca8037010a365c133829500a2)))) (q (q (ReplayFast.packedGroup 6 0x1b4441987a310521e043a795791fea05d450b8ab103d20cd401a83d6811301e400a81390326022400686d110521d3c4fe81272b72045c23940898eb202ea03cc015011201e400680bb8a1e007ca5d8037249a1c6a03cc03700a2193436888290f02005405d8079003e08c419a81152b7101e6028803d090e1b443228079144a032450c40798c8a1b4441481151eba01e407780c915d901e636888330f4620a43a780788193209c3ed915510521f949ad85a700aa0b3c90140bb8c9a01043688321157e4d9c5594089802a022432689fd0c9628548db8b028113121c00a8941001a193402886d110661e8c41487d30f021d3cabc93ed09aa05d4558833500f3575c0f4803583220f6a00ac0890da220a441387e522aa005400f807900fa00d43ba80bb0e02003427c80510c9a2c8458994b726b6169c2b1865308be58c490740bb805a441a01ac08900f201f40ba803700821b4441987a310621fdc190864d017600d459091d926f60e74aef8b1280f301b402080c9002a007c3b580790c4e03dc006864d007a1b4441887f7104e1f6c8aa88290fca04240838b4314422bb2083c0510212480c17682cf00aa2b7c5108b2480ab14242a191f700aa451a03cd3fb05aa508a00ac64d020e4dcc00a8037046201043688829032a3d74a5f802a802b010401b85a501921dac01e844d002a0e04036800d0b9e042413b8269050a01e40a784fd04460c72084c0512ad21664a8c40fb81f612da083c03700820e042d2823101921b4441987a310621fdc413915510521e043ff808900fa05d43268ab111222c8419786af13fa1a34006861700a2104c08380bb006a476442e8f6922f20e9c0ac410785c213e48b9844b007a03ee916839e8193422c00681dd00a21b4441887f70c9a0d54574864500da07c44c98b52811300dc04481950da223fc41440898da220a43e9800d00a253cc01e407180821b4441887f70a4201f432680bb0c9601c46c68aab144203240e440719b1a2aba016c00f005a1b44413915507020c849b8839d00e2480c2c98a03040600dc08e805110661e8c41487d303be0f5c0ba803d29e636345b94071801e0e04044802d06424dc41ce829b0406047436888330f4620a43e981df07ae24ec482803d00a23294a798174805b003c01680712ac60c8408387a904d2028e17f801e80e3003c14d802d00e2091c17e801f01360aea038c00f0a7e003c038802d005e145c0fc81ff2aba03142239383079e2bf4814407180e200b601b802d0112003c36888290e9e077c05185931e9a014406494c301f6166413387b1023e063207dd29f17ad032636888290fa6193405d8599157e2c8408f93ec81771b4441487d30f02099c24a87b08147077c01692ad035900b6044800f02a61b1c0218a030a1a073ca7280bb267a00b2044c00f0d8e00dc03e80430a1a05c4016c76b003d00663948050802f006400b800d03dd006601680171b8e014400c804d006e2f540448db105c635740f080431882061cb0840898212006601b80890146006465181010775028e5ea8051011200b400c8ca3052e310400b8dc71b6204a480d8d5d16a2047c05181df1279028e35d8545073a07da044cbd5005a0064651801713e6022409481650b22028c07d81a481471c0c14980a3273a110c0fc92648113006465189f30e0a080c044838904c5022600c8ca32cd21634a82402d805a005c6e38d810d7200646519505001a06940748e8d00a216c41ce8db129fa43940d09354805b005c01b802d001a07aa016c02d1b8600dc5ea8d810032328c00b8dc700a202246d881311d1a357408f85f122f624f2044c01919460404424402d806e2f546c080191946005ca6d8c41062600b42d8808911d6357478b9669153d02260288293002e371c35c8db10112194c31f845f269e180c40540a3a93a0a4c31f939d0c150226284912b24fa20fc0c987e50146127a016c01703121d7c0f54019833600b40ef80890032441ca82402d805a357408f801903b102260168d5d023e00645a483d11b6203240ed402d8032005c086805126e60782010c1e9022a05aa00cc019012200b42c58d5c803300640108293002e043402883d11b8e36c480d80c92c4a4014620819325dd00b601080171b8e06c4149810d00a203a469781a70f3a20fc6b78687037a061462040218032005c6e383d1005a360408680511b8616c43238d2f01d236c455d8c4101921ae40108065832650fc1ce9354805b005c086805107a2371c0168db1203603244ce8c410086357408f893c805b03a41dd4017825636c40328d810112013401b8bd5022a005c65181e903b62d2401681c080cb05240288089009a04ac6d88065006e2f5408a8017194607a419083c503c505260958db100ca02240268017194607a44478321078a1962095c089021300dc0e98bd480cb0224026803717aa01940e9812a80cb022400b833f009a00dc5ea8115194607a4084839d25fe36c403281db005a2d22084c03717aa02240268c4127fe1e043ce8017248a328a044c1090776052404481091a5e060c7e2958a830700b4a8240898df6001c6ae8017029236c40848d2f006e2f5465181f1023e0eec044859305ea0dc42e185910281052608480bd2a0a04b41dd410981d2003402880171b6200dc5ea80c92452357408f81091b0225841b84109806e) (q (ReplayFast.packedGroup 6 0x10c2c7842b008e01ec1c0942304ba054433981e4808f00042c7800f008610ac01e80470702054430f40478002163c0078043085600f4020801502a24dcc7e8820b13a900d654d8a7f2ac22a82018c38100820a0412e814d005d0066000858f001e010c215803d006e14dc02380308017005454888a3154100163988001800a002c00a80011b1a29c2000c01900165284357805d002a00dc0ba80050002002ca108053182e07a4368936324b620a4419839d062a1d3c3c087a310b250fc19a83db1ab6064c323811303510066005807d002a188a002c049000201f400a8d5f1316001401a8c7500321c0402a86af00020a7438c883b26c61c5426581bb013101561ce8859012e329a00cc001002a001401a830118ea0e0403e8d5f131600f43d085a1003201541ce83fa80ab1abc000829d0e3220ec9b187150b4607d402d4035802a00141c0800105fa59a43d08019005a542a00cc015007a01f46af85a10da220c43fb898b1a7a23549bd816921ad000600a804900ba00040298c168003012400a805d18ea01f46af8b1913160d1c3688829104e20c441987e522aa1f6c3a387f70f4601e43d0864f25ca19244fe8019073a0e946ac8321001a014401a885d0b3229c41c093711a7a01540004079802a012403e8d5f16321b443278d0500ba0c8441387db10521d3c63a800b004229c400683811ab2014403c839d26e234f42d3850923ee00f203cc7010da220cc3d1871907aa194c121405d8092005402e94db182d01761a3800e8093012408f800a809321c4005c037002a017435784ef00162ae402480cb28424a4c4ac805123de47a43278829172a1f4ca0387b30d621492024c05d002a13bc005803d000a005401b8ab90c9e2e5436888290fa60e04006805100f24fb45d8810f005a19ba005c015006e002c5b98041a9b6003a005c0b9053a00dc00a807d07a201245af8041172a00f436888290fa600dc00a84ef00ba105c41e800b29a614ac0288bb1023a508205cc29d006e005402e80b90bba00f4074800a8173017401b801506be02e438c865517a102e605c839d04ea49c205cc05d002a02e4a6d800481730a7401e800b0e021dd40a0400b802a00dc5b991ef10661e8c41887f711a61abc13393f50f8e002c2d093611ea60e94088405d80fa005402e4041802a2f5c46c8041176202e42fa80508173169c40c883a808300545eb88d907ea06cc5d180e900a2010413340838b32014203cc82722aa20a43f280c90b4e451c314935a808347bc41887f710521f943e9853c80471b4441387db105e200c1a3843d23ee18843128547059a095c39f80f4802b192c03c8023002a020c05c8041008619149b980cf18de31946358c67268a216205cc0b900d9020e1e8806d010601e49b9802300f200541e8804f1a3234a402083210d661b344198fe70526036204cc0d700b5020e03c93730106008c03c801507a2013c8f788310fee191468a8d2501271674510408387a2008c03c8015009e010442c839d10761c64329963f26e6020c02893191a1d020e1908e6f00fe52ec00f4079808200dc049808300f2191401180bb0c96026468340bb80fa008c1bb409380f201f4011864b0176024c5ce40bb80f21914041809306be02663808015064221641ce83c307821c647e581b681271b44414823101d6399a041c6d11052033c3e987810046020c3258093092a2da2049c6d11052020c322801510661f4c3c084950642099c4c8835e8107033c03c82310c8a005401181750f62192c36888290f0220cc5c68d07065e0c444c84079803e008e02086d1105220c43e987f7007a024c011807d01d2003402894f30f62536c0ba86451656359a011c015008239bc3688829004601e42098e670462020c21285af056a19142c78043012600f42438165026a03a40068051013202ec28986d110661e8c1ce838f07ae4aecb3c40bb8b1e0a3c21383211cde0e5407f892481334e940648c8680f3163c00a8093008201e42c78015008239bc04980230da220a404c82311eba043c39e936508764f64289809b02a9026600a80411cde0aec15a809b051e0864a904079864239bc060809b01320abc1cc948d01765824257843b00f219aa060c157096d02ee1908805291a55ba023c8ef0b1e011c07383810a5e09bc3dd40938082005418096430111000e2c795a100050226737829304a6042c288837908de199427a84e081070c0400a407997be453c23680c6804700dca308041002a39bc2fa8041002a0c040118e6f00f20a4c402878524860b2404c881124ca071203cc3cb0d8a1d5a038c51123e1008e020802300290066368882722aa1c6490193190ca60062011c2fd27de0df401b870324e200741dc83b701aa55bc7ac922f24ca518200ac0cf002a008c020864d00f2020c028864b0da220c43fb806d001a007c58895b90aaa00dc581807113de1b1c99e408381c21b4441987a310621fdc3a3834700da264c5768035144901e600a802301c2192c36888330f4620a43a7864d15c628741eb83db058600dc0cb811501063d7202dc2c5022100d63e49429299a07cc06080db05864ab402d81c70b2e0462011c06d00820c8400a80790d8e00d49bb89b9201e008c097814b1d52024cada40358112014436888290fa6005401a89fd119656e201ac08900a2121c00a89410c9a) (ReplayFast.packedGroup 6 0x5205bc10f016e523c1af40c983e2076a00bc0e9003d00060008016818f000407e4069800201a2026c0010099030e000817880bf000402f40a580020292060c001023502fe00081368177000443240b98002222a05bc001115902d600088748167000420440a980025412053c0011f61028e0008f9681430004452409980022eda041c0011a1101fe0008c0e80fb0004587407b80022e6a03cc0011a2d01de0008d3680eb000463640738002349a036c00116ed01ae0008b6280cf00045d44063800232aa030c0011ac901760008c4a80b700046dc40558002362a029c00117e501260008c1a808f000458f404180022d0201fc00115d500ee0008b54807300044554035800230e2018c0011a7500b60008d68805700045f1402380022b52010c001165900660008abc802b00046e640138002004c02880191aca008401b835f05de0052010c001006e0d7c00c88ac803f00041dd40198002072a00ac001016d004e0008703028216241dd400f8002193400b400b8002005c0058cab0dfe0eec00781010301003e00096390775002e000800b002e060491489848017002c1e286c5017a02a413680748017000401b835f1896002c6b288ad0c121e1c3eb800f1b7202f4028959700021bf400b841f012e34da007c00100160f442ed8125002d002e09a80010b1e0eea002cb5100030004011801f007a003c2c78019008200141c0801300160054140867f27a61a043ee842b00da00340a780210f2a0a1200ac0010046007c0158427084a002c009800f000a0e04368882f0f7a00f42c7801504ba1dac02391ed12b900ae0008023003e003c002858f2b4200ac12e9422805700040028023003e139c005800f070200f42c7801905021a0421580fa8017001400c922d00260004011801f001e0e0407b8015220e002ca118213211201547a1400b800a004c0058041002a24a40f889d280270004011801f001e00141c0858f008200b40098425084e00ac8c8817b06a214c434e89d127f602d2015c0010046007c2c78005005a00640098427286220940078381007a00ac14086810c3d00ae0008023003e003c00283810b1e00b400c8013084e50c441284250da220bc3de803d002a0974135804723da259406e802f00620c9427e8c490eda0a14010c023003e010400a806d001a0afa009c0010046007c2c780130856003c1c0821d0079004e011801f0002163c00c922d00ee2094024400b8002008c00f800f070200f42c7801920724f4c2159057001603ec0d186750d0248b41379061209a3c5427590a48017008c81c803d01ee00640058e8f245a09bc13e80128017008c81c80f7003219d434080a120c241340318f14800b010400a80051fa2082c005905c80273c5482680392149002e0008023003e00dc434858f001656740058041000a082c00a8fd1007a09fc0e8400b8082001410580151fa2008c00f803d0016126c410827f13a9002e13d827f0002008c00f8041000a082c00a8fd1007a163c00c800b0cfa004cb17400b802a0014011801f001a010403680511fa2000436888310fee209c8aa88290e9e163c00c8037001600ac25984e30bce099c59d8021192d00ae011801f0002109c020820b007a0064927806b002702cc1b140058046007c000800f0b1e006402084f9000a004c213802b096658bca1880af007500ae0008023003e003c01b886927f6004c2138fb700821c040158105018600f400a80050da2209c3ed88290e9e00645da806d001a056c02882d50c6e18cc01a908501ba01cc0b7839b032603fc0cc82f904fe018455c82b315c9004e011801f006e0004434800f000a00ac08292c909f21c041a3803d0b1e006402084b7137a48b41ba842300da056c136803f033a189c00982c1027a08543b2876724a21de414488db01b60a9c175402b8002008c00f800f000a13e401e858f003200ac4de844901f500ae01580010046007c213800f000a13e42c78019008201ec05780e5007715e4036800d0f2900ae0008023003e003c002803710d2113403c803c8047008c007803700021d0400c85a5089a09dc13a803d0c3e087427c833c8047003c118827504d200f4368882910661e8c01590a50f02005400c800100760cbc10d81150d1a1a3c188868b00b6014c12a8dad15221dac0118d7480b7006400a8b45143e008c3d48b2680a7045436888290f02086c41987a310621fdc3a7804100a6000400a864f00b631a464f8a510ed6008c053405ba3b23da40f88a2105520b9c2f384bd037e4d0201dc6d110661e8c41887f70082005400c8001006e2dcc55c93f501e62f448f4864f07ae544405f8b95073a2f5c1b68529010500ae3c0874f0082005400c8037066a2dcc55c93f501e600ec86d401980ba00040078e6f0642006400f8247047e01040488141005601fc02d405d8082000400c800f0b16161c015405b803200540208001001e1b4441887f7007a00dc380802b28e23f8c2c9884f0bc207c463440198002003c021801900b6017401e858f00ce09dc215807989f2187a033c2750031017600a80411fa2082c13a905c80b700040078019047e39bca11405584fa146200cc0010b1e00640a040498002019c01e800f0b1e00dcad095210a6e040c34e8513070227440bb821c808f56844d492c10b0627a200cc0010032109c05193eb001e))) (q (ReplayFast.packedGroup 6 0x349b8839d07ae1e7447f80008027001c01e86c729b6003c008803f008e00e4190800111fe1d143ce801302a61ea40548ed5031e097c23582e10189004e190804d03d20f5c1ce937f027605b2008d4db007e011c1908381009a07a400088ff0e8a1e741eb839d070201340b6813b24d9002e02681e9008e028402080870e8a1e743f9816d0f8e4774a6684372c42070c1d284bd0221001e005801d00ae002c0038011009e02b444c84e7084a048c4d191f08023001c005823f05fa4fbca1180308017001c0089377001600dc18c400b800e00449bb858b0aca1f541108025201e088c11e85a5024626e42d484131dda08c4000850d0c8a002c170863d0c8205fc2258653093602fc35685ff0c0a164c30b9255009100460038231000200440028037002e1934009803f004600ec020800d0109005e01b80070b4a3a3411e805126fa005c01487d4800f00042868055005e104c0139521000d00be018803700b2010c000802f09c6015402d8645001614342c784e7084a4b04af280e3045e194c127815f017e1ab430287130ffa185a02ac0590086000402793eb015a139c02a960080b700c4008805f000200147c0810f0c9a016c074804080b71934009803f293600ea02cc04300af4dcc008833f0416029482e402f8062163c0a8802e80ab00549f5829125ce0ae42518640805f00bc018858f0002191400592c12c02442c136822e80873a34018402f80623a34008833f221500a601483272346087ca468906802300dc008858f008602a2008d3750022403c1ec8a0328ca3272008c01326ea043c021850d001e4f4c1ec95cf005e02ec3638011068e0594105903b20aa09b413d827f2086413c0698e9e805f010c02093d3009a02ec363850d00220004013807d1d1a082c30a8f5d2b3a1d143f9903d02e600bcb3340518a1a24e4439404b803a02a2024c64d0dbe00ea022c0010c9a008a01ec037002500c60548055009d00be22b803c805b10f401e402b88f6014200cc57100a1005e2c38050802700bc00c801701d201b400980050056099c016962500d6000c42c402f803a00660078018802f005c000402d8b2616642ce80512c0e026200fc11f140d00360f8803e800f193403e4005806202a4002803d005e001c00680450dde0f1c1e486fb2ade062c3424005801a0114376801f006250540ae838d0009001e0068045006202a4377802f00920f1c1e480070062007c37d803700ae55bc0da86852a6a012c13d827d0059015e2c7956f0d0a0be41869572805f00c40174045803e00c437d80450de2051cb1c80a8808b198c0224027883200f2006c01f0666004a003c031003e1bec2cf83b52382051400380ed01a219dc0b186f31fae15bc34f81d50f720bda003c01f0b3e00c48e083b50df60034b1c8007004e507a024c53b008b0014018c01303564f9400f81351f8a079c037402f8002193401c402d9eaa031a013c17d0de5007e00080150df6025c00f80bd0259007e1438061017a01440008037003e01ec03c863500fa142403f8235017e46d40d7401f803e162c33186fb09f2009c34d863b2b1211bc21c85bf0b6a073437b4027a7ca4c1c058401fa7ca001c98380b10151000e0098027003e0274013805b003a00b4b1c85110062022405586430116023404d84a3005e000c07f875280630c1c9cd402d804e007c00e802d0642010c000864b00ea01cc018884500f100b602d801d2a9e0fda013c037004e007c1ce801d0002192c041807b00ea030c4bb4027806e000401e800d00a2007c1ce801d0c8a002c05f8605004e00b402282310c2e20043eb94f2808b0bfc11d808901e100b600e87a102ea019c0f883d70f3a4c2c7334027873a106c30a87a102ea019c0f883d70f061e6c1899155009258ac1e2802c803f0c043808189012e007c00e805b2b320adc15a964109fe011402b83211caa009a02bc3990cd64a3413a80c6803f0c0400f81cd003a083406f92430025007e38080570281007600e8101003a0c1400f854500b2058200fc01d060a1c0c02e820507e2016c00f405d860a1c0c02e868500aa10a4059801d006600049f18645001610cc932826103ae59a413f804d014e04cc7258e8280bb00749f1830509ee13fcacc82d919ce29ec182801d09fe566427b805d00aa00ccb34827f009a04cca3e405d9df6339c77f401d80660174026801d06fa015401e83050e060a7405381331f2205040318fa1085212b40cf83ff094e3e9c139838680c700cc09980a7009a00f400083d10166106c2c480670f42012405a805123a6050ca77813f1ef20b7c3c3819307be023c06687f706a658441d5405d80024f8c182870316ce110c7ac81cd00ba1a14932801480bb536c1c480bf0e062d9c22181cd1eb201549f191c302820484062956f099e08ac05984292296448c858861d225d01563818055071258e4115805b8526004a02ac0552502004a02ac03303da013200fc275118d005e325807a802b1914005401380161914000400b802e018403b858f000a004c031800b002a0034048805100b6028c00f81f100ba010c02a86b90a1201949e540618c96000200fc05b0026018c00580152c4a00340514017803e072400580150abe005c051805b00c2004c03181f105c60134065805d016e281c05f805507f60e7404083d68197004c031800b133a) (q (ReplayFast.packedGroup 3 0xcca6d80c0801b0074001400980021934006801f0079000e0008015000652941498859116e52749a583970652002400880af00e20fda008d49d0cca529493288570022490a004c66505260ad400495e7060e059c00c809f00363e12008c29307260ca41cb88b7015e0254483802b1ad9002e00580e90151002e054803d000e0044003800b001e011a005c01302ca03e401e800b05de0112009c007007a0cac005801300d200d402980c90045004e01e8007002200f400291d30f021e74007803b007e52f4020400b807a001c0058011801e02e2005c6c729b60c8401e8007000a003c023803b007e004400980410016) (ReplayFast.packedGroup 2 0x22000c05480010022003400a800d01d200140e480130002001c007803b0082024ca248542800f0024003800a802b193401f4013801a002400080070c9a008401680be8023012c746800880171934010400980120034054400981d20014000864d001a011c01d804101d6002c01085050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37069 : (runProg 6 (evenMask 217) (s37069,get4 s37069 0) p37069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h84 h93 h94 h108 h116 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37069 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,Z7304,(R u1 Z4 1)⟩,⟨Z802,(R Z4707 u115 115),Z802,Z802⟩,⟨(R u65 Z1692 65),(R (R Z5452 u100 100) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u108 108),Z6146,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4047,Z7505,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),(R Z4871 u115 115),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1921,Z5618,Z1921,Z1921⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6738 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4354,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u65 Z421 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5258,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2078 u100 100),Z5709,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z6913 u44 44) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z583,Z4554,Z583,Z583⟩,⟨(R u84 Z1428 84),(R Z5355 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2346 u125 125),(R (R Z5805 u114 114) u124 124),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3564,Z7088,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4780,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R Z5475 u114 114),Z1734,Z1734⟩,⟨(R Z2634 u52 52),Z6374,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z296,Z4237,(R Z7591 u28 28),Z296⟩,⟨Z1079,(R Z4893 u114 114),Z1079,Z1079⟩,⟨Z1955,(R Z5639 u114 114),Z1955,Z1955⟩,⟨(R u121 Z2961 121),Z6786,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z469,Z4439,(R (R Z7793 u44 44) u108 108),Z469⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5276,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2136,Z5731,Z2136,Z2136⟩,⟨Z3353,Z6947,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z653 14),Z4594,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1559,Z5375,Z1559,Z1559⟩,⟨Z2409,(R Z5827 u114 114),Z2409,Z2409⟩,⟨Z3618,(R (R Z7148 u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,Z7408,(R u1 Z43 1)⟩,⟨(R u84 Z892 84),Z4806,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,(R (R Z5497 u114 114) u124 124),Z1788,Z1788⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R (R Z6554 u28 28) u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4275,(R (R Z7639 u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z5209,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5665 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),(R (R Z6825 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z503,(R Z4474 u100 100),(R (R Z7845 u44 44) u108 108),Z503⟩,⟨Z1338,(R Z5296 u124 124),Z1338,Z1338⟩,⟨Z2207,Z5757,Z2207,Z2207⟩,⟨Z3428,(R Z6996 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),Z4635,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1590 93),Z5393,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2438,(R (R Z5856 u114 114) u115 115),Z2438,Z2438⟩,⟨Z3661,Z7203,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3988,(R Z7452 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z969 u115 115),(R (R Z4843 u100 100) u114 114),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1879,(R Z5597 u100 100),Z1879,Z1879⟩,⟨(R Z2850 u56 56),(R (R Z6690 u44 44) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4300,(R (R Z7708 u44 44) u108 108),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5239,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2024,(R (R Z5685 u100 100) u124 124),Z2024,Z2024⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6865 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4508 u100 100) u124 124),Z545,Z545⟩,⟨Z1376,Z5323,Z1376,Z1376⟩,⟨Z2310,(R Z5779 u115 115),Z2310,Z2310⟩,⟨Z3496,Z7062,Z3496,Z3496⟩⟩,⟨⟨(R u14 Z761 14),(R Z4668 u124 124),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1640,Z5414,Z1640,Z1640⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6014 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3722,Z7265,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,Z7325,(R u1 Z12 1)⟩,⟨(R Z806 u78 78),Z4719,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5458 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),Z6166,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4206 u100 100),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u29 29),(R Z4877 u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1925,(R Z5623 u124 124),Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z6757,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4363 u124 124),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R Z5262 u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2095 57),(R Z5715 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z6925,Z3318,Z3318⟩⟩,⟨⟨(R Z594 u108 108),Z4564,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1437 84),(R (R Z5361 u100 100) u124 124),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2382 126),(R Z5810 u115 115),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3570,Z7107,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,Z7378,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4786,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5481,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u54 Z2722 54),Z6406,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4247 u124 124),Z7598,(R u7 Z317 7)⟩,⟨(R u54 Z1092 54),Z5193,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1963,(R (R Z5645 u115 115) u124 124),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6794,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z481,(R Z4448 u114 114),(R (R Z7804 u44 44) u108 108),Z481⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5280 u115 115),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5737,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,Z6968,Z3373,Z3373⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z4600 u114 114),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R Z1574 u29 29),(R Z5380 u124 124),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2415,Z5834,Z2415,Z2415⟩,⟨Z3632,(R (R Z7159 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,Z7427,(R u65 Z64 65)⟩,⟨(R u84 Z904 84),(R Z4826 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1813 u100 100),(R Z5502 u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z6586 u44 44) u108 108),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4283,Z7662,(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5213,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R (R Z5670 u100 100) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3069 u115 115) u124 124),(R (R Z6835 u44 44) u108 108),(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨Z518,(R Z4480 u100 100),Z518,Z518⟩,⟨Z1355,(R (R Z5301 u114 114) u124 124),Z1355,Z1355⟩,⟨(R Z2214 u44 44),Z5764,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3443,(R (R Z7005 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),Z4645,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1595 93),(R Z5398 u115 115),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2443,(R (R Z5864 u115 115) u124 124),Z2443,Z2443⟩,⟨Z3674,Z7220,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z141,Z4010,Z7463,Z141⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4853 u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1896,(R Z5602 u114 114),Z1896,Z1896⟩,⟨(R u120 Z2859 120),Z6716,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4310,(R (R Z7723 u44 44) u108 108),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),Z5243,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2041,(R Z5689 u100 100),Z2041,Z2041⟩,⟨Z3254,(R (R Z6878 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨Z551,Z4514,Z551,Z551⟩,⟨Z1385,Z5341,Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5788 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,Z7069,Z3503,Z3503⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z4676 u114 114) u115 115),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z1653 u94 94),Z5433,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2482,Z6074,Z2482,Z2482⟩,⟨Z3739,(R (R Z7274 u44 44) u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3821,(R Z7333 u28 28),(R u1 Z18 1)⟩,⟨(R Z810 u78 78),Z4771,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1706,Z5463,Z1706,Z1706⟩,⟨(R (R Z2556 u114 114) u115 115),Z6318,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u14 Z267 14),Z4213,(R (R Z7542 u44 44) u108 108),(R u14 Z267 14)⟩,⟨Z1056,(R Z4883 u114 114),Z1056,Z1056⟩,⟨(R u54 Z1934 54),Z5628,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6766,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u14 Z446 14),Z4426,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u14 Z446 14)⟩,⟨Z1235,Z5267,Z1235,Z1235⟩,⟨(R u121 Z2117 121),(R Z5719 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,Z6929,Z3325,Z3325⟩⟩,⟨⟨(R Z598 u108 108),(R Z4570 u115 115),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u93 Z1490 93),Z5365,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2396 u78 78),(R Z5817 u114 114),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3608,(R (R Z7124 u44 44) u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z35,Z3863,(R (R Z7388 u44 44) u108 108),Z35⟩,⟨Z864,Z4792,Z864,Z864⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5486 u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2745 u61 61),Z6426,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4254,(R (R Z7608 u44 44) u108 108),(R u71 Z321 71)⟩,⟨Z1108,Z5198,Z1108,Z1108⟩,⟨(R Z1973 u118 118),(R Z5654 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3020 57),Z6801,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4456,(R (R Z7819 u44 44) u108 108),(R Z488 u78 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5285,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2185 u108 108),(R Z5742 u114 114),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3384,(R (R Z6978 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z4604 u115 115),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R u93 Z1581 93),(R Z5384 u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2428,(R (R Z5841 u114 114) u124 124),Z2428,Z2428⟩,⟨Z3645,Z7176,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,Z7437,(R u65 Z69 65)⟩,⟨Z928,(R Z4832 u114 114),Z928,Z928⟩,⟨(R Z1817 u115 115),(R Z5587 u100 100),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R u54 Z2795 54) u56 56),Z6626,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4288,(R (R Z7682 u44 44) u108 108),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z5217 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R (R Z5674 u100 100) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R Z6844 u28 28) u44 44) u108 108),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z526,(R (R Z4490 u100 100) u114 114),Z526,Z526⟩,⟨(R Z1363 u28 28),(R Z5308 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2235,(R Z5769 u115 115),Z2235,Z2235⟩,⟨Z3454,(R (R Z7031 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),(R Z4651 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R (R Z5403 u114 114) u115 115),Z1606,Z1606⟩,⟨Z2449,Z5970,Z2449,Z2449⟩,⟨Z3707,Z7241,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4022,(R (R Z7470 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4862 u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1902,Z5609,Z1902,Z1902⟩,⟨(R Z2877 u115 115),(R Z6721 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z386,Z4334,(R (R (R Z7737 u28 28) u44 44) u108 108),Z386⟩,⟨(R u84 Z1209 84),(R Z5248 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2054 u56 56),(R (R Z5694 u100 100) u114 114),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3258 u125 125),Z6894,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4527,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1391,Z5345,Z1391,Z1391⟩,⟨Z2330,(R Z5794 u124 124),Z2330,Z2330⟩,⟨Z3519,Z7074,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z4687 u114 114) u124 124),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R Z1658 u94 94),Z5439,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2490,Z6110,Z2490,Z2490⟩,⟨Z3758,(R (R Z7289 u44 44) u108 108),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7347,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4775,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,Z5469,Z1724,Z1724⟩,⟨Z2626,(R (R Z6334 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z289,(R Z4229 u114 114),(R (R Z7561 u44 44) u108 108),Z289⟩,⟨(R u93 Z1067 93),Z4888,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1946 u46 46),Z5634,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2953 121),(R (R Z6775 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z456,Z4434,Z7777,Z456⟩,⟨(R u121 Z1265 121),(R Z5271 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z5724,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,Z6940,Z3339,Z3339⟩⟩,⟨⟨(R u93 Z637 93),Z4576,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5369,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2404,Z5822,Z2404,Z2404⟩,⟨Z3613,(R Z7136 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R Z7401 u28 28),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R Z4797 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1770,(R Z5492 u124 124),Z1770,Z1770⟩,⟨Z2764,Z6510,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z327 71),(R Z4268 u100 100),(R (R Z7623 u44 44) u108 108),(R u71 Z327 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5202 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1981 7),(R (R Z5658 u100 100) u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),Z6813,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z492 u78 78),Z4466,(R (R Z7829 u44 44) u108 108),(R Z492 u78 78)⟩,⟨Z1322,Z5291,Z1322,Z1322⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨Z3390,(R (R Z6988 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),Z4618,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,Z5389,Z1585,Z1585⟩,⟨Z2433,(R Z5848 u124 124),Z2433,Z2433⟩,⟨Z3653,Z7187,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R Z7447 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R Z4838 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,(R (R Z5592 u100 100) u114 114),Z1831,Z1831⟩,⟨Z2838,Z6650,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z343 7),(R Z4292 u114 114),(R Z7694 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5235 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z5679 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z6853,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z540,(R (R Z4495 u100 100) u115 115),Z540,Z540⟩,⟨Z1370,(R Z5315 u100 100),Z1370,Z1370⟩,⟨(R Z2239 u108 108),(R (R Z5774 u114 114) u115 115),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3488,(R (R Z7049 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z749 71),Z4658,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5408 u115 115),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2453,Z5998,Z2453,Z2453⟩,⟨Z3715,(R Z7252 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4034,(R (R Z7483 u44 44) u108 108),(R u84 Z184 84)⟩,⟨(R u84 Z1013 84),Z4867,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1909,Z5613,Z1909,Z1909⟩,⟨(R u120 Z2912 120),(R (R Z6727 u44 44) u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4348 u114 114),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u1 Z401 1)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5252 u100 100) u114 114),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u120 Z2070 120),(R (R Z5701 u100 100) u115 115),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z3263 u125 125),Z6903,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z575,(R Z4535 u115 115),Z575,Z575⟩,⟨(R u84 Z1422 84),Z5351,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2339,Z5798,Z2339,Z2339⟩,⟨Z3547,(R (R Z7078 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z790,(R Z4695 u115 115),Z790,Z790⟩,⟨(R u1 Z1672 1),(R Z5445 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2502 u108 108),(R Z6130 u28 28),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3763,Z7300,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,Z7313,(R u1 Z5 1)⟩,⟨Z803,(R Z4714 u124 124),Z803,Z803⟩,⟨(R u65 Z1694 65),Z5454,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6150,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4191,Z7506,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4874 u124 124),Z1023,Z1023⟩,⟨Z1922,(R Z5619 u114 114),Z1922,Z1922⟩,⟨(R u120 Z2924 120),Z6740,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4355,(R Z7751 u28 28),(R u65 Z422 65)⟩,⟨Z1222,Z5259,Z1222,Z1222⟩,⟨Z2083,Z5710,Z2083,Z2083⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6919,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z584,Z4559,Z584,Z584⟩,⟨(R u84 Z1431 84),(R Z5356 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2347 u125 125),(R Z5806 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3566,Z7092,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,(R (R Z7366 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z4782 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,(R Z5476 u115 115),Z1735,Z1735⟩,⟨(R Z2635 u52 52),Z6378,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z297 u78 78),Z4239,(R Z7592 u28 28),(R Z297 u78 78)⟩,⟨Z1082,(R Z4899 u124 124),Z1082,Z1082⟩,⟨Z1957,(R (R Z5641 u114 114) u124 124),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z6788,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z470,Z4443,(R (R Z7799 u44 44) u108 108),Z470⟩,⟨(R u121 Z1276 121),Z5277,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5732 u114 114),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3355,(R Z6949 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z654 14),(R Z4597 u114 114),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1560,(R Z5376 u114 114),Z1560,Z1560⟩,⟨Z2411,(R (R Z5830 u115 115) u124 124),Z2411,Z2411⟩,⟨Z3619,Z7149,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,Z7415,(R u1 Z44 1)⟩,⟨Z895,(R Z4807 u114 114),Z895,Z895⟩,⟨Z1790,(R Z5498 u114 114),Z1790,Z1790⟩,⟨(R Z2771 u125 125),Z6570,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4276,(R Z7644 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5210 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R (R Z5666 u100 100) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3056 121),Z6831,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z509,(R Z4475 u100 100),(R (R Z7850 u44 44) u108 108),Z509⟩,⟨(R Z1339 u94 94),Z5297,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2210 u44 44),(R Z5759 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3430,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R Z4642 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1591 93),(R Z5395 u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2439,(R (R Z5858 u114 114) u124 124),Z2439,Z2439⟩,⟨Z3663,Z7204,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,Z7454,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),(R Z4845 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1883,Z5598,Z1883,Z1883⟩,⟨(R u120 Z2853 120),(R (R Z6698 u44 44) u108 108),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4306 u124 124),Z7713,(R u71 Z364 71)⟩,⟨Z1177,Z5240,Z1177,Z1177⟩,⟨Z2030,(R Z5686 u100 100),Z2030,Z2030⟩,⟨(R (R Z3234 u61 61) u64 64),Z6869,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z546,(R Z4509 u100 100),Z546,Z546⟩,⟨Z1377,(R Z5325 u124 124),Z1377,Z1377⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5781 u115 115) u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,Z7063,Z3498,Z3498⟩⟩,⟨⟨(R u14 Z762 14),Z4670,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1649,(R Z5417 u124 124),Z1649,Z1649⟩,⟨(R (R Z2478 u46 46) u64 64),Z6026,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3733,(R (R Z7268 u44 44) u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,Z7327,(R u1 Z14 1)⟩,⟨(R Z807 u78 78),(R Z4730 u124 124),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1701 65),(R Z5459 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2524 57),(R (R Z6218 u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4209,Z7532,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1051 93),Z4879,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u54 Z1927 54),Z5624,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z2941 57),(R (R Z6760 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4364 u124 124),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5263 u115 115),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2097 57),Z5716,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,Z6926,Z3319,Z3319⟩⟩,⟨⟨(R Z595 u108 108),(R Z4565 u114 114),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1443 u124 124),(R Z5362 u100 100),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u126 Z2386 126),(R Z5812 u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3572,Z7110,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R (R Z7379 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4787 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u100 100),(R Z5482 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u54 Z2725 54),Z6414,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4248 u124 124),Z7602,(R u71 Z318 71)⟩,⟨(R u54 Z1095 54),Z5195,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1965,(R Z5648 u124 124),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6795,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z482,(R Z4450 u115 115),(R (R Z7808 u44 44) u108 108),Z482⟩,⟨Z1288,Z5281,Z1288,Z1288⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5738 u114 114) u115 115),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3375,(R Z6972 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z4601 u115 115),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R Z1577 u29 29),Z5381,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2417,(R Z5837 u124 124),Z2417,Z2417⟩,⟨Z3635,(R (R Z7163 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3923,(R (R Z7430 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z907,Z4828,Z907,Z907⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5504 u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6602,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4284,Z7667,(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5214,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z5671 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6840 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4482 u100 100),Z519,Z519⟩,⟨Z1358,(R Z5302 u114 114),Z1358,Z1358⟩,⟨Z2232,(R Z5766 u124 124),Z2232,Z2232⟩,⟨Z3445,(R (R Z7012 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),Z4646,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1597,Z5399,Z1597,Z1597⟩,⟨Z2444,(R (R Z5868 u115 115) u124 124),Z2444,Z2444⟩,⟨Z3689,(R (R Z7223 u44 44) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z156,Z4012,(R (R Z7464 u44 44) u108 108),Z156⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4855,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1898,Z5604,Z1898,Z1898⟩,⟨(R u120 Z2860 120),Z6717,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4318,(R (R Z7727 u44 44) u108 108),(R u71 Z368 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5245 u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2045,(R (R Z5691 u100 100) u124 124),Z2045,Z2045⟩,⟨Z3255,(R (R Z6880 u44 44) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z557,Z4515,Z557,Z557⟩,⟨Z1388,Z5342,Z1388,Z1388⟩,⟨(R Z2321 u61 61),(R Z5790 u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3505,Z7071,Z3505,Z3505⟩⟩,⟨⟨(R u14 Z771 14),(R Z4678 u114 114),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R Z1654 u94 94),Z5435,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2484,Z6078,Z2484,Z2484⟩,⟨Z3741,(R (R Z7279 u44 44) u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7337,(R u65 Z19 65)⟩,⟨Z811,(R Z4772 u100 100),Z811,Z811⟩,⟨Z1712,Z5465,Z1712,Z1712⟩,⟨(R u54 Z2567 54),Z6322,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z270,Z4215,Z7547,Z270⟩,⟨(R u93 Z1058 93),(R Z4884 u115 115),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1937,(R Z5630 u124 124),Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z6767,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z450,Z4427,Z7769,Z450⟩,⟨(R u57 Z1239 57),Z5268,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R Z5720 u115 115),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,Z6931,Z3326,Z3326⟩⟩,⟨⟨Z599,(R Z4571 u115 115),Z599,Z599⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5366,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2401,(R Z5818 u115 115),Z2401,Z2401⟩,⟨Z3609,(R Z7128 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,Z7391,(R u1 Z36 1)⟩,⟨Z873,(R Z4793 u114 114),Z873,Z873⟩,⟨Z1765,Z5487,Z1765,Z1765⟩,⟨Z2757,(R (R Z6434 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z322 71),Z4262,Z7612,(R u71 Z322 71)⟩,⟨Z1114,Z5199,Z1114,Z1114⟩,⟨(R Z1974 u118 118),(R Z5655 u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z6802 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4462 u124 124),Z7822,(R Z489 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5286 u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2186 u108 108),(R (R Z5745 u115 115) u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3385,(R Z6982 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z705,Z4606,Z705,Z705⟩,⟨(R u93 Z1582 93),(R Z5385 u115 115),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2430,(R Z5842 u114 114),Z2430,Z2430⟩,⟨Z3647,Z7181,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R (R Z7440 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z932,Z4834,Z932,Z932⟩,⟨Z1819,(R Z5588 u100 100),Z1819,Z1819⟩,⟨Z2825,Z6630,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),(R Z4289 u114 114),(R Z7689 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5218,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R (R Z5675 u100 100) u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3200 126),(R Z6845 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z529,(R (R Z4491 u100 100) u114 114),Z529,Z529⟩,⟨(R Z1364 u28 28),Z5309,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2236 u108 108),Z5770,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3456,Z7038,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R Z4652 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R Z5404 u114 114),Z1614,Z1614⟩,⟨Z2450,Z5974,Z2450,Z2450⟩,⟨Z3708,(R (R Z7244 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4026 u114 114),Z7471,(R Z165 u20 20)⟩,⟨(R u84 Z1010 84),(R Z4863 u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1903,Z5610,Z1903,Z1903⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6723,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z387,Z4338,(R Z7741 u28 28),Z387⟩,⟨Z1210,(R Z5249 u100 100),Z1210,Z1210⟩,⟨Z2058,(R (R (R Z5696 u100 100) u114 114) u124 124),Z2058,Z2058⟩,⟨(R Z3259 u125 125),Z6895,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4529 u114 114),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1392,(R Z5346 u114 114),Z1392,Z1392⟩,⟨Z2332,Z5795,Z2332,Z2332⟩,⟨Z3521,Z7075,Z3521,Z3521⟩⟩,⟨⟨Z777,(R (R Z4688 u114 114) u124 124),Z777,Z777⟩,⟨Z1659,(R Z5441 u124 124),Z1659,Z1659⟩,⟨Z2495,Z6114,Z2495,Z2495⟩,⟨Z3759,Z7294,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R (R Z7349 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z4776,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,(R Z5471 u124 124),Z1726,Z1726⟩,⟨Z2629,Z6346,Z2629,Z2629⟩⟩,⟨⟨Z292,(R Z4231 u114 114),Z7581,Z292⟩,⟨Z1072,(R (R Z4889 u114 114) u115 115),Z1072,Z1072⟩,⟨Z1951,(R Z5636 u124 124),Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z6778,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u14 Z457 14),Z4435,(R (R Z7778 u44 44) u108 108),(R u14 Z457 14)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5272 u115 115),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2126 121),(R Z5726 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,Z6941,Z3341,Z3341⟩⟩,⟨⟨(R u93 Z641 93),(R Z4583 u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5371 u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2406,(R (R Z5823 u114 114) u115 115),Z2406,Z2406⟩,⟨Z3614,(R (R Z7141 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,Z7403,(R u1 Z40 1)⟩,⟨(R Z887 u20 20),Z4798,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1771,Z5493,Z1771,Z1771⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z6518 u44 44) u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4271,(R (R Z7627 u44 44) u108 108),(R u71 Z328 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5204,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1984 7),(R Z5659 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),(R (R Z6814 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z493,Z4468,(R (R Z7837 u44 44) u108 108),Z493⟩,⟨Z1328,(R Z5292 u114 114),Z1328,Z1328⟩,⟨Z2200,(R Z5752 u124 124),Z2200,Z2200⟩,⟨Z3422,(R Z6993 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z714 7),(R Z4627 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1586,Z5390,Z1586,Z1586⟩,⟨Z2434,Z5849,Z2434,Z2434⟩,⟨Z3654,(R Z7192 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3967 u124 124),(R Z7448 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z4839 u100 100),Z943,Z943⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5593 u100 100) u115 115),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2842,(R (R Z6658 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),(R Z4294 u115 115),Z7698,(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5236,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z5680 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3211,Z6857,Z3211,Z3211⟩⟩,⟨⟨Z541,(R Z4497 u100 100),Z541,Z541⟩,⟨Z1372,Z5316,Z1372,Z1372⟩,⟨(R Z2240 u108 108),(R Z5775 u114 114),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3489,(R Z7058 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z751 71),Z4659,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5410 u115 115) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6002,Z2454,Z2454⟩,⟨Z3716,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4042 u124 124),(R (R Z7485 u44 44) u108 108),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4868,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1914,(R Z5615 u124 124),Z1914,Z1914⟩,⟨(R u120 Z2913 120),Z6728,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4350 u115 115),(R Z7745 u28 28),(R u1 Z402 1)⟩,⟨(R u120 Z1217 120),(R Z5254 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2071,(R (R Z5703 u100 100) u124 124),Z2071,Z2071⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6905,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z577,Z4539,Z577,Z577⟩,⟨Z1423,(R Z5352 u100 100),Z1423,Z1423⟩,⟨(R Z2342 u125 125),(R Z5800 u124 124),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3550,Z7079,Z3550,Z3550⟩⟩,⟨⟨Z791,(R (R Z4702 u115 115) u124 124),Z791,Z791⟩,⟨(R u1 Z1675 1),(R (R Z5448 u100 100) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2503 u108 108),Z6134,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3764,Z7301,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,Z7320,(R u1 Z6 1)⟩,⟨Z804,(R Z4715 u124 124),Z804,Z804⟩,⟨(R u65 Z1695 65),Z5456,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R (R Z6154 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R (R Z7508 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u29 29),Z4875,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1923,(R Z5620 u115 115),Z1923,Z1923⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R Z6744 u44 44) u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4356,(R Z7753 u28 28),(R u65 Z424 65)⟩,⟨(R u120 Z1223 120),Z5260,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2086 57),(R Z5711 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3306 126),Z6920,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z586,Z4562,Z586,Z586⟩,⟨Z1432,(R (R Z5357 u100 100) u114 114),Z1432,Z1432⟩,⟨(R u126 Z2377 126),(R Z5807 u115 115),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3568,Z7099,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z7370,(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4783,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z5477,Z1743,Z1743⟩,⟨(R Z2637 u52 52),(R (R Z6386 u44 44) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4245 u124 124),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z298 u78 78)⟩,⟨Z1088,Z4900,Z1088,Z1088⟩,⟨Z1959,(R Z5642 u114 114),Z1959,Z1959⟩,⟨(R u121 Z2963 121),(R (R Z6789 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,(R Z4446 u114 114),Z7800,Z476⟩,⟨(R u121 Z1277 121),Z5278,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5734,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3357,(R (R Z6955 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u14 Z657 14),(R Z4598 u114 114),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1562,(R Z5377 u115 115),Z1562,Z1562⟩,⟨Z2412,(R Z5831 u115 115),Z2412,Z2412⟩,⟨Z3620,Z7151,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,Z7416,(R u65 Z62 65)⟩,⟨(R u84 Z901 84),Z4809,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,(R Z5499 u115 115),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6574,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4278,(R Z7646 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),Z5211,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R (R Z5667 u100 100) u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),Z6832,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z514,(R Z4476 u100 100),Z514,Z514⟩,⟨(R Z1340 u94 94),(R (R Z5298 u114 114) u115 115),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2212 u44 44),Z5761,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3433,(R Z6998 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z723 7),(R Z4643 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1592 93),Z5396,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2440,(R Z5859 u114 114),Z2440,Z2440⟩,⟨Z3665,Z7208,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,Z7458,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z4847 u100 100) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1893,Z5599,Z1893,Z1893⟩,⟨(R u120 Z2854 120),Z6713,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4307 u124 124),(R (R Z7714 u44 44) u108 108),(R u71 Z365 71)⟩,⟨Z1182,(R Z5241 u114 114),Z1182,Z1182⟩,⟨Z2032,(R (R Z5687 u100 100) u114 114),Z2032,Z2032⟩,⟨Z3242,(R (R Z6870 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z547,(R Z4510 u100 100),Z547,Z547⟩,⟨Z1378,Z5326,Z1378,Z1378⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5784 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,(R (R Z7064 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z768,(R (R Z4674 u114 114) u115 115),Z768,Z768⟩,⟨Z1650,(R Z5431 u100 100),Z1650,Z1650⟩,⟨(R (R Z2479 u44 44) u64 64),Z6030,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3735,Z7272,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3817,Z7329,(R u1 Z15 1)⟩,⟨(R Z808 u78 78),(R Z4731 u124 124),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1703 65),Z5460,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z6294,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4211,Z7539,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,(R Z4881 u124 124),Z1053,Z1053⟩,⟨Z1928,Z5625,Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z6761,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,Z4366,(R Z7760 u28 28),Z436⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5264,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2112 121),Z5717,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3321,Z6927,Z3321,Z3321⟩⟩,⟨⟨(R Z596 u108 108),(R Z4566 u114 114),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u93 Z1484 93),Z5363,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2388 126),Z5813,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3579,Z7112,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,Z7380,(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4788,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5483 u115 115),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2731,Z6418,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z319 71),Z4249,Z7605,(R u71 Z319 71)⟩,⟨Z1103,(R Z5196 u100 100),Z1103,Z1103⟩,⟨Z1968,Z5649,Z1968,Z1968⟩,⟨Z3018,Z6798,Z3018,Z3018⟩⟩,⟨⟨Z486,(R Z4451 u115 115),(R (R Z7812 u44 44) u108 108),Z486⟩,⟨Z1296,(R Z5283 u124 124),Z1296,Z1296⟩,⟨Z2180,(R Z5739 u114 114),Z2180,Z2180⟩,⟨Z3378,Z6975,Z3378,Z3378⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z4602 u115 115),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R Z1579 u29 29),Z5382,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2423,(R (R Z5838 u114 114) u115 115),Z2423,Z2423⟩,⟨Z3642,(R (R Z7167 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R Z7434 u28 28),(R u65 Z67 65)⟩,⟨(R Z915 u114 114),Z4830,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1815 u100 100) u115 115),Z5505,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6606,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4285,Z7668,(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z5215,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),(R Z5672 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6841 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z522,(R Z4486 u100 100),Z522,Z522⟩,⟨Z1361,(R (R Z5305 u115 115) u124 124),Z1361,Z1361⟩,⟨Z2233,Z5767,Z2233,Z2233⟩,⟨Z3451,Z7017,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z739 71),(R Z4649 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1598,(R Z5401 u124 124),Z1598,Z1598⟩,⟨Z2446,(R Z5871 u124 124),Z2446,Z2446⟩,⟨Z3691,Z7227,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4014,Z7465,(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4857 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1899,(R Z5606 u124 124),Z1899,Z1899⟩,⟨Z2865,Z6719,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z369 71),(R Z4322 u100 100),(R (R Z7729 u44 44) u108 108),(R u71 Z369 71)⟩,⟨(R Z1206 u56 56),Z5246,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2048,(R Z5692 u100 100),Z2048,Z2048⟩,⟨Z3256,Z6882,Z3256,Z3256⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4519,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1389,Z5343,Z1389,Z1389⟩,⟨Z2323,(R Z5791 u115 115),Z2323,Z2323⟩,⟨Z3506,(R Z7072 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u14 Z772 14),(R Z4679 u114 114),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R Z1655 u94 94),Z5436,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2488,(R (R Z6086 u44 44) u108 108),Z2488,Z2488⟩,⟨Z3756,(R (R Z7283 u44 44) u108 108),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R Z7343 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4773,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,Z5466,Z1715,Z1715⟩,⟨(R u54 Z2579 54),Z6326,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z285,Z4221,(R (R Z7548 u44 44) u108 108),Z285⟩,⟨(R u93 Z1060 93),Z4885,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u54 Z1940 54),Z5631,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2951 121),Z6772,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u14 Z452 14),Z4430,(R (R Z7772 u44 44) u108 108),(R u14 Z452 14)⟩,⟨(R u57 Z1244 57),Z5269,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),Z5721,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3333,(R Z6936 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z603 14),Z4574,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5367 u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2402,Z5819,Z2402,Z2402⟩,⟨Z3610,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R (R Z7392 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z882,(R Z4794 u115 115),Z882,Z882⟩,⟨Z1767,(R Z5488 u114 114),Z1767,Z1767⟩,⟨Z2758,Z6502,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z324 71),Z4263,Z7613,(R u71 Z324 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5200,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1975 u118 118),(R Z5656 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3022 57),Z6810,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z490,(R Z4463 u124 124),(R (R Z7823 u44 44) u108 108),Z490⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5288,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2187,(R Z5746 u115 115),Z2187,Z2187⟩,⟨Z3386,Z6985,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R Z4614 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1583 93),Z5386,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2431,(R Z5843 u115 115),Z2431,Z2431⟩,⟨Z3649,Z7182,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3951 u114 114),(R Z7445 u28 28),(R u65 Z71 65)⟩,⟨Z935,(R Z4836 u124 124),Z935,Z935⟩,⟨Z1822,(R Z5589 u100 100),Z1822,Z1822⟩,⟨Z2836,Z6634,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z341 7),(R Z4290 u114 114),(R Z7692 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z5220 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z5676 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3202 126),(R Z6847 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z535,(R (R Z4492 u100 100) u114 114),Z535,Z535⟩,⟨(R Z1365 u28 28),(R Z5312 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2237 u108 108),(R Z5772 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3458,(R Z7043 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),(R Z4654 u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5406 u114 114) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z5986,Z2451,Z2451⟩,⟨Z3710,(R Z7250 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4030 u115 115),(R (R Z7479 u44 44) u108 108),(R u84 Z179 84)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4864,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1905,(R Z5611 u114 114),Z1905,Z1905⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6725,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4345 u114 114),(R Z7742 u28 28),(R u1 Z389 1)⟩,⟨(R u120 Z1212 120),(R Z5250 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2059 120),(R (R Z5697 u100 100) u114 114),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R Z3260 u125 125),(R (R Z6897 u44 44) u108 108),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z573,(R Z4531 u114 114),Z573,Z573⟩,⟨Z1393,Z5348,Z1393,Z1393⟩,⟨Z2334,(R Z5796 u114 114),Z2334,Z2334⟩,⟨Z3545,Z7076,Z3545,Z3545⟩⟩,⟨⟨Z778,(R Z4690 u114 114),Z778,Z778⟩,⟨(R u1 Z1663 1),Z5442,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2500,Z6118,Z2500,Z2500⟩,⟨Z3760,Z7295,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R Z7353 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),Z4777,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1728,Z5472,Z1728,Z1728⟩,⟨Z2632,Z6350,Z2632,Z2632⟩⟩,⟨⟨(R Z294 u78 78),(R Z4232 u114 114),(R Z7589 u28 28),(R Z294 u78 78)⟩,⟨Z1076,(R Z4890 u114 114),Z1076,Z1076⟩,⟨Z1952,Z5637,Z1952,Z1952⟩,⟨(R u121 Z2956 121),(R Z6783 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u14 Z458 14),Z4436,(R (R Z7783 u44 44) u108 108),(R u14 Z458 14)⟩,⟨(R u121 Z1270 121),Z5273,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z5728,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R (R Z6942 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z644 93),Z4586,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1553,Z5372,Z1553,Z1553⟩,⟨Z2407,(R Z5824 u114 114),Z2407,Z2407⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,Z7404,(R u1 Z41 1)⟩,⟨(R Z888 u20 20),Z4800,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1773,(R (R Z5494 u114 114) u115 115),Z1773,Z1773⟩,⟨(R (R Z2767 u118 118) u125 125),Z6530,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4272,(R (R Z7629 u44 44) u108 108),(R u71 Z329 71)⟩,⟨Z1129,(R Z5206 u124 124),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R (R Z5661 u100 100) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z6818,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z496,(R Z4470 u100 100),(R (R Z7839 u44 44) u108 108),Z496⟩,⟨(R Z1336 u94 94),(R Z5293 u115 115),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2202,(R Z5755 u114 114),Z2202,Z2202⟩,⟨Z3425,(R Z6994 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R Z4630 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1588,(R Z5391 u114 114),Z1588,Z1588⟩,⟨Z2435,(R Z5852 u124 124),Z2435,Z2435⟩,⟨Z3656,Z7195,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3982,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),(R Z4841 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5594 u100 100),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2843,Z6670,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),(R Z4295 u115 115),Z7705,(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5237,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R (R Z5681 u100 100) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,Z6858,Z3231,Z3231⟩⟩,⟨⟨Z543,(R Z4498 u100 100),Z543,Z543⟩,⟨Z1373,Z5320,Z1373,Z1373⟩,⟨Z2241,(R (R Z5777 u114 114) u124 124),Z2241,Z2241⟩,⟨Z3491,Z7060,Z3491,Z3491⟩⟩,⟨⟨Z754,(R Z4666 u124 124),Z754,Z754⟩,⟨Z1637,(R Z5411 u115 115),Z1637,Z1637⟩,⟨Z2463,Z6006,Z2463,Z2463⟩,⟨Z3718,(R Z7254 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z194,(R Z4043 u124 124),Z7487,Z194⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4869,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1919,Z5616,Z1919,Z1919⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6732,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4351 u115 115),(R Z7747 u28 28),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),(R (R Z5256 u100 100) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 Z2072 120),(R Z5704 u100 100),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3293 126),Z6906,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z578,(R Z4547 u124 124),Z578,Z578⟩,⟨(R u84 Z1425 84),(R Z5353 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2344 u125 125),(R (R Z5802 u114 114) u115 115),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3551,Z7083,Z3551,Z3551⟩⟩,⟨⟨Z794,(R (R Z4703 u115 115) u124 124),Z794,Z794⟩,⟨Z1680,(R (R Z5449 u100 100) u115 115),Z1680,Z1680⟩,⟨Z2504,Z6138,Z2504,Z2504⟩,⟨Z3775,Z7302,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,Z7324,(R u1 Z7 1)⟩,⟨(R Z805 u78 78),Z4718,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1698 65),Z5457,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6158,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4205 u100 100),(R (R Z7518 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,Z4876,Z1046,Z1046⟩,⟨Z1924,Z5621,Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z6754 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4362 u124 124),(R Z7754 u28 28),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),Z5261,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2089 57),Z5713,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R Z6922 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z593,Z4563,Z593,Z593⟩,⟨(R u84 Z1434 84),(R Z5359 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2380 126),(R (R Z5809 u115 115) u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3569,(R (R Z7103 u44 44) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,Z7377,(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4784,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z5479 u124 124),Z1756,Z1756⟩,⟨Z2719,Z6398,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z308 7),(R Z4246 u124 124),(R Z7594 u28 28),(R u7 Z308 7)⟩,⟨(R u54 Z1089 54),(R Z4903 u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1961,(R Z5643 u115 115),Z1961,Z1961⟩,⟨(R (R u121 Z2964 121) u125 125),Z6790,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z480,(R Z4447 u114 114),Z7802,Z480⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5279 u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5736 u124 124),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3372,Z6964,Z3372,Z3372⟩⟩,⟨⟨(R u14 Z663 14),(R Z4599 u114 114),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1563,Z5378,Z1563,Z1563⟩,⟨Z2413,(R Z5833 u124 124),Z2413,Z2413⟩,⟨Z3627,(R (R Z7154 u44 44) u108 108),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3895,(R (R Z7419 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z4811 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1802,(R (R Z5501 u115 115) u124 124),Z1802,Z1802⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6578,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z334,Z4282,(R (R (R Z7648 u28 28) u44 44) u108 108),Z334⟩,⟨(R u7 Z1141 7),Z5212,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5668 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3060 121),Z6834,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z515,(R Z4478 u100 100),Z515,Z515⟩,⟨Z1341,(R Z5299 u114 114),Z1341,Z1341⟩,⟨(R Z2213 u44 44),(R Z5762 u114 114),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3437,Z7002,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z725 7),(R Z4644 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1594 93),(R Z5397 u114 114),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2441,(R (R Z5862 u114 114) u124 124),Z2441,Z2441⟩,⟨Z3668,(R (R Z7211 u44 44) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4002 u100 100),Z7461,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R Z4848 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1894,Z5601,Z1894,Z1894⟩,⟨(R u120 Z2855 120),Z6715,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4308 u124 124),(R (R Z7719 u44 44) u108 108),(R u71 Z366 71)⟩,⟨Z1196,(R Z5242 u115 115),Z1196,Z1196⟩,⟨Z2035,(R (R Z5688 u100 100) u115 115),Z2035,Z2035⟩,⟨Z3246,(R (R Z6874 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z548,(R Z4512 u100 100),Z548,Z548⟩,⟨Z1384,(R Z5340 u100 100),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z5785,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,Z7068,Z3501,Z3501⟩⟩,⟨⟨(R u14 Z769 14),(R (R Z4675 u114 114) u115 115),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1651,Z5432,Z1651,Z1651⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6050,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3737,Z7273,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,Z7332,(R u1 Z17 1)⟩,⟨Z809,Z4768,Z809,Z809⟩,⟨(R u65 Z1704 65),(R Z5462 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z6298,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,Z4212,Z7541,Z247⟩,⟨(R u93 Z1054 93),Z4882,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1931,(R Z5626 u114 114),Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z6764,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4422 u100 100),(R (R (R Z7763 u28 28) u44 44) u108 108),Z440⟩,⟨(R u120 Z1228 120),(R Z5266 u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2115 121),Z5718,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,(R (R Z6928 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z597 u108 108),(R Z4567 u114 114),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u93 Z1487 93),Z5364,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2391 126),(R Z5816 u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3606,Z7120,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,Z7382,(R u65 Z34 65)⟩,⟨Z859,Z4791,Z859,Z859⟩,⟨(R (R Z1762 u100 100) u114 114),Z5484,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2735,Z6422,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),Z4251,Z7607,(R u71 Z320 71)⟩,⟨Z1105,Z5197,Z1105,Z1105⟩,⟨(R Z1971 u118 118),(R Z5653 u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3019 57),Z6799,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4454,(R (R Z7814 u44 44) u108 108),(R Z487 u78 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5284,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2183 u108 108),(R (R Z5741 u114 114) u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3382,Z6976,Z3382,Z3382⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4603 u115 115),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u93 Z1580 93),Z5383,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2426,(R Z5839 u114 114),Z2426,Z2426⟩,⟨Z3644,Z7175,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3939,Z7436,(R u65 Z68 65)⟩,⟨Z917,Z4831,Z917,Z917⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5508 u124 124),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6614 u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4287,(R (R Z7669 u44 44) u108 108),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5216 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),(R Z5673 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6843 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4489 u100 100) u114 114),Z525,Z525⟩,⟨(R Z1362 u28 28),(R Z5306 u115 115),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2234,(R Z5768 u114 114),Z2234,Z2234⟩,⟨Z3452,(R (R Z7018 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z740 71),(R Z4650 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1604,Z5402,Z1604,Z1604⟩,⟨Z2448,Z5958,Z2448,Z2448⟩,⟨Z3696,Z7232,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,Z4018,Z7469,Z163⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4858,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1900,Z5607,Z1900,Z1900⟩,⟨Z2866,Z6720,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z370 71),Z4330,(R Z7735 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5247 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2053 u56 56),(R (R (R Z5693 u100 100) u114 114) u115 115),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3257,(R Z6891 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4523,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1390,Z5344,Z1390,Z1390⟩,⟨Z2325,Z5792,Z2325,Z2325⟩,⟨Z3517,Z7073,Z3517,Z3517⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4686 u114 114) u124 124),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R Z1656 u94 94),(R Z5437 u114 114),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2489,Z6098,Z2489,Z2489⟩,⟨Z3757,(R (R Z7287 u44 44) u108 108),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,Z7346,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4774,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,(R Z5467 u114 114),Z1723,Z1723⟩,⟨(R (R Z2584 u52 52) u58 58),Z6330,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z286,Z4223,(R (R Z7557 u44 44) u108 108),Z286⟩,⟨(R u93 Z1064 93),(R Z4887 u124 124),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u54 Z1943 54),(R Z5632 u114 114),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2952 121),Z6773,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4431,Z7776,(R u14 Z453 14)⟩,⟨(R u57 Z1245 57),Z5270,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2123 121),(R Z5723 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,Z6939,Z3337,Z3337⟩⟩,⟨⟨(R Z625 u29 29),Z4575,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5368 u115 115),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2403,(R Z5821 u124 124),Z2403,Z2403⟩,⟨Z3611,(R Z7134 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,Z7396,(R u1 Z38 1)⟩,⟨Z884,Z4795,Z884,Z884⟩,⟨Z1768,Z5490,Z1768,Z1768⟩,⟨Z2761,Z6506,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),(R Z4266 u100 100),(R (R Z7614 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5201,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1976 u118 118),(R (R Z5657 u100 100) u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3029 57),Z6811,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4464 u124 124),(R (R Z7827 u44 44) u108 108),(R Z491 u78 78)⟩,⟨Z1317,(R Z5290 u124 124),Z1317,Z1317⟩,⟨(R Z2188 u108 108),(R Z5748 u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3388,Z6987,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),(R Z4615 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,(R Z5388 u124 124),Z1584,Z1584⟩,⟨Z2432,(R (R Z5845 u115 115) u124 124),Z2432,Z2432⟩,⟨Z3651,(R (R Z7184 u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R Z3955 u115 115),(R Z7446 u28 28),Z88⟩,⟨(R Z938 u20 20),Z4837,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1825,(R Z5590 u100 100),Z1825,Z1825⟩,⟨Z2837,(R (R Z6638 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z342 7),(R Z4291 u114 114),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z5221,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R (R Z5678 u100 100) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),(R (R Z6852 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z538,(R (R Z4494 u100 100) u115 115),Z538,Z538⟩,⟨(R Z1366 u28 28),Z5314,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2238 u108 108),Z5773,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3472,Z7045,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),(R Z4655 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5407 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2452,Z5994,Z2452,Z2452⟩,⟨Z3713,(R Z7251 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4031 u115 115),Z7480,(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4866 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1908,(R Z5612 u115 115),Z1908,Z1908⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6726,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4347 u114 114),(R Z7743 u28 28),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),(R Z5251 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u120 Z2064 120),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3261 u125 125),Z6901,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z574,(R Z4532 u114 114),Z574,Z574⟩,⟨Z1421,(R Z5350 u124 124),Z1421,Z1421⟩,⟨Z2336,(R Z5797 u115 115),Z2336,Z2336⟩,⟨Z3546,Z7077,Z3546,Z3546⟩⟩,⟨⟨Z783,(R Z4691 u114 114),Z783,Z783⟩,⟨(R u1 Z1666 1),(R Z5443 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2501 u108 108),Z6126,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3762,(R Z7297 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R Z7355 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4778 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,Z5474,Z1729,Z1729⟩,⟨Z2633,Z6358,Z2633,Z2633⟩⟩,⟨⟨(R Z295 u78 78),(R Z4235 u115 115),(R Z7590 u28 28),(R Z295 u78 78)⟩,⟨Z1077,(R (R Z4892 u114 114) u124 124),Z1077,Z1077⟩,⟨Z1954,(R (R Z5638 u114 114) u115 115),Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z6785,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z459 14),Z4438,(R (R Z7787 u44 44) u108 108),(R u14 Z459 14)⟩,⟨(R u121 Z1271 121),(R Z5275 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2131,(R Z5730 u124 124),Z2131,Z2131⟩,⟨Z3352,Z6943,Z3352,Z3352⟩⟩,⟨⟨(R Z647 u78 78),Z4590,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1558,Z5374,Z1558,Z1558⟩,⟨Z2408,(R (R Z5826 u114 114) u124 124),Z2408,Z2408⟩,⟨Z3616,Z7147,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R (R Z7407 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R Z4801 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1787,(R Z5495 u114 114),Z1787,Z1787⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6534 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4274,Z7636,(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z5207,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5662 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z6824,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z499,(R Z4473 u100 100),(R (R Z7843 u44 44) u108 108),Z499⟩,⟨(R Z1337 u94 94),Z5294,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2204,(R Z5756 u115 115),Z2204,Z2204⟩,⟨Z3427,(R Z6995 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R Z4631 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1589,(R Z5392 u115 115),Z1589,Z1589⟩,⟨Z2437,(R (R (R Z5855 u114 114) u115 115) u124 124),Z2437,Z2437⟩,⟨Z3658,(R (R Z7198 u44 44) u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3986,(R Z7450 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R Z4842 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,(R (R Z5596 u100 100) u124 124),Z1871,Z1871⟩,⟨(R Z2848 u56 56),(R (R Z6674 u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4298,Z7707,(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5238,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z5683 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6859 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z544,(R (R Z4506 u100 100) u124 124),Z544,Z544⟩,⟨Z1374,(R Z5321 u114 114),Z1374,Z1374⟩,⟨Z2295,(R Z5778 u114 114),Z2295,Z2295⟩,⟨Z3495,Z7061,Z3495,Z3495⟩⟩,⟨⟨Z758,(R Z4667 u124 124),Z758,Z758⟩,⟨Z1638,(R Z5413 u124 124),Z1638,Z1638⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6010,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3719,Z7262,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4046,Z7494,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4870 u114 114),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1920,Z5617,Z1920,Z1920⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6733,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4353,(R Z7749 u28 28),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R Z5257 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u120 Z2076 120),(R (R Z5707 u100 100) u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3294 126),Z6910,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z580,Z4551,Z580,Z580⟩,⟨Z1426,(R Z5354 u100 100),Z1426,Z1426⟩,⟨(R Z2345 u125 125),(R Z5803 u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3563,Z7084,Z3563,Z3563⟩⟩,⟨⟨Z801,(R (R Z4704 u115 115) u124 124),Z801,Z801⟩,⟨(R u65 Z1689 65),(R Z5450 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2505 u108 108),Z6142,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3776,(R (R Z7303 u44 44) u108 108),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37069 ok37069)
