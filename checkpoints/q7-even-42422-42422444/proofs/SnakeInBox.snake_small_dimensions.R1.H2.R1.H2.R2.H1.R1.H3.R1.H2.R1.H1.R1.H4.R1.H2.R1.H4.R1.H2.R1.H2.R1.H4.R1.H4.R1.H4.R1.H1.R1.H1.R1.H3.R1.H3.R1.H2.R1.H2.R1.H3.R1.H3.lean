import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s24829 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16643981319) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 7379517383576880857140) (lf 15369281699) (lf 15369281699)) (node (lf 47834058006599) (lf 7305766419586253045782) (lf 47834058006599) (lf 47834058006599)) (lf 16175194321)) (node (node (lf 7379382255801213173892) (lf 131956026171504) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351106279510409228) (lf 9150611986836148224064) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 936849888971980842) (lf 7449731147) (lf 7449731147)) (lf 3318163)) (node (node (lf 5570224147) (lf 1026904284635775000) (lf 5570224147) (lf 5570224147)) (node (lf 1466515) (lf 1080990362862747750) (lf 1466515) (lf 1466515)) (lf 69825364418639) (lf 3391797)) (node (node (lf 14698143899) (lf 14631370824) (lf 14698143899) (lf 14698143899)) (node (lf 1548461) (lf 882780299661443080) (lf 1548461) (lf 1548461)) (lf 1974503) (lf 3359091))) (node (node (node (lf 1335431) (lf 94566456066059) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 123157382938676) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166964805) (lf 909828290133966874) (lf 48933166964805) (lf 48933166964805)) (lf 1859795)) (node (node (lf 94567463469188) (lf 125352782102539) (lf 94567463469188) (lf 94567463469188)) (node (lf 1433647) (lf 123158725115976) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 891817192172601406) (lf 62127843434569) (lf 62127843434569)) (lf 3260687)) (node (node (lf 99516071190661) (lf 1080947481909264408) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 666607517547266056) (lf 1499191) (lf 1499191)) (lf 140752589668512) (lf 3162439)) (node (node (lf 14966595743) (lf 1835226) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372703) (lf 828753600296828940) (lf 106115691372703) (lf 106115691372703)) (lf 1630363545428901930) (lf 3441023))) (node (node (node (lf 4630683653) (lf 900819985864507403) (lf 4630683653) (lf 4630683653)) (node (lf 1450151) (lf 8855337975369133785142) (lf 1450151) (lf 1450151)) (node (lf 14027399367) (lf 7305793446681575456800) (lf 14027399367) (lf 14027399367)) (lf 16712130743)) (node (node (lf 1695879) (lf 10201251864) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 136354475212886) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 114361558040656) (lf 5839151171) (lf 5839151171)) (lf 3195163)) (node (node (lf 6715326495144419672198) (lf 105565196386356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 7305631303900850290696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15504007331) (lf 3178841)) (node (node (lf 106113677861009) (lf 136354743648356) (lf 106113677861009) (lf 106113677861009)) (node (lf 7121298999747529801888) (lf 828753600833699860) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15906676909) (lf 119856969080856))) (node (node (node (lf 581639) (lf 1053952273028038728) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 8855491097756464660534) (lf 11745468587) (lf 11745468587)) (node (lf 663627) (lf 855785095410728998) (lf 663627) (lf 663627)) (lf 1720444884563640414)) (node (node (lf 9731940489) (lf 9150404799263056248856) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 1053967672163516516) (lf 16174817457) (lf 16174817457)) (node (lf 103367511432038939215151174) (lf 936856480538820676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326247)) (node (node (lf 10330573015638421454868) (lf 126456051843126) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953526425) (lf 7674638242969750470664) (lf 12953526425) (lf 12953526425)) (lf 1892455) (lf 3408231)) (node (node (lf 12013838499) (lf 9150404810258172526636) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 7305631311597431685142) (lf 15235342531) (lf 15235342531)) (lf 69826438291503) (lf 13422878792)))) (node (node (node (node (lf 155659) (lf 810742494416699403) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 819754096684089396) (lf 12148121765) (lf 12148121765)) (node (lf 56630687948871) (lf 882787996242837526) (lf 56630687948871) (lf 56630687948871)) (lf 16174948529)) (node (node (lf 352267) (lf 126458870685798) (lf 352267) (lf 352267)) (node (lf 130303739125925) (lf 1116998269160849472) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 936849889374634032) (lf 14027448523) (lf 14027448523)) (lf 3383707)) (node (node (lf 14161191059) (lf 123159933288472) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 1117024657439916144) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123710025195727) (lf 3522869)) (node (node (lf 2214846491) (lf 128656283091016) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 8191246156226359771144) (lf 1564735) (lf 1564735)) (lf 1974501) (lf 3408249))) (node (node (node (lf 1335443) (lf 98965106901044) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 1035926878798266420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 891797394520850458) (lf 48933166964745) (lf 48933166964745)) (lf 2023543)) (node (node (lf 647199) (lf 126452897923174) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 1035937873914544200) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 891820490707484740) (lf 123709085573321) (lf 123709085573321)) (lf 3195157)) (node (node (lf 810731505810817156) (lf 105564659515436) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437260579116744491030) (lf 6493929528659879837704) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6913040483) (lf 3293511)) (node (node (lf 12819095703) (lf 16107913328) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 936849886958714892) (lf 1581121) (lf 1581121)) (lf 130307900137643) (lf 100064618266635))) (node (node (node (lf 11074084997) (lf 1080963973643681803) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 1026920777310191670) (lf 12416491657) (lf 12416491657)) (node (lf 114912455598217) (lf 999887084515426336) (lf 114912455598217) (lf 114912455598217)) (lf 206716307161176)) (node (node (lf 7600842271574581133446) (lf 128653061865496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695688749) (lf 125352782102614) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 130854232637528) (lf 14698569923) (lf 14698569923)) (lf 3178785)) (node (node (lf 819742003734659206) (lf 15033860148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107974297) (lf 7305649318299359805448) (lf 101717107974297) (lf 101717107974297)) (lf 55531981545509) (lf 3211615)) (node (node (lf 864779649745617040) (lf 136354877866086) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9445602264933327044768) (lf 792714904183635988) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 69826572574827) (lf 1080947482513244184))) (node (node (node (lf 1630343) (lf 14630838358) (lf 1630343) (lf 1630343)) (node (lf 15772016811) (lf 1116992771602710582) (lf 15772016811) (lf 15772016811)) (node (lf 663621) (lf 936849888703545382) (lf 663621) (lf 663621)) (lf 17249018081)) (node (node (lf 10805715081) (lf 8486367048604578218008) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 1080990369439416422) (lf 3557187619) (lf 3557187619)) (node (lf 48934106505241) (lf 8781587036667273412678) (lf 48934106505241) (lf 48934106505241)) (lf 3260715)) (node (node (lf 101715094462613) (lf 12214845494) (lf 101715094462613) (lf 101715094462613)) (node (lf 9150449853405433594008) (lf 891813890416492552) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 13208400242012121219142) (lf 3391851)) (node (node (lf 1351717) (lf 1008916279237083180) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 828753600967917590) (lf 1613893) (lf 1613893)) (lf 1080995317913796814) (lf 1785995)))) (node (node (node (node (lf 548899) (lf 119858310512651) (lf 548899) (lf 548899)) (node (lf 15369412773) (lf 8855301945472603127860) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 8781541974282720559126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974899)) (node (node (lf 1400971) (lf 15033491582) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 1035937872303800392) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 882802289893998640) (lf 13893198023) (lf 13893198023)) (lf 3260681)) (node (node (lf 14161240211) (lf 1117015863091724312) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 630578720528236552) (lf 103916265447573) (lf 103916265447573)) (lf 123160269275294) (lf 3277119)) (node (node (lf 2080595991) (lf 1785942) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956063) (lf 8191291192222633558024) (lf 69823350956063) (lf 69823350956063)) (lf 2040049) (lf 3506553))) (node (node (node (lf 872488965) (lf 1035926879670681652) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 8412580088802280210486) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852041) (lf 7674593220167616217120) (lf 48933703852041) (lf 48933703852041)) (lf 8121147447)) (node (node (lf 1302673) (lf 128651317035019) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1080973870188331080) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 1071964475802632260) (lf 132506252353681) (lf 132506252353681)) (lf 3162391)) (node (node (lf 47832447000599) (lf 15033794604) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503480342) (lf 7674521149379438624776) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6913024067) (lf 3457353)) (node (node (lf 35736342749209) (lf 15436873830) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926222913568) (lf 891789697939456012) (lf 175926222913568) (lf 175926222913568)) (lf 1071986469458493610) (lf 131950455947275))) (node (node (node (lf 13221601413) (lf 1080969472745799744) (lf 13221601413) (lf 13221601413)) (node (lf 1450121) (lf 1035951071812173878) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 101166076330020) (lf 1663051) (lf 1663051)) (lf 16712130745)) (node (node (lf 3288473613) (lf 774702707247513624) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446929) (lf 1117024657037197398) (lf 62126769446929) (lf 62126769446929)) (node (lf 1720468) (lf 7674737351848366751806) (lf 1720468) (lf 1720468)) (lf 3326241)) (node (node (lf 48929945346069) (lf 131953475846196) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639129) (lf 7231871349203642138632) (lf 12416639129) (lf 12416639129)) (lf 1603336999258325028) (lf 3514795)) (node (node (lf 8265006124671624741008) (lf 15704506474) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5570601027) (lf 882786896731209748) (lf 5570601027) (lf 5570601027)) (lf 62129856897071) (lf 12080021511))) (node (node (node (lf 79791760533807327459983364) (lf 131950455947350) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 1035933474257289280) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061718728716) (lf 7305793449980110340134) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 17248821441)) (node (node (lf 14027071633) (lf 981894680130682904) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 9150639028225121796196) (lf 12282405043) (lf 12282405043)) (node (lf 122610245066955) (lf 999913472794493008) (lf 122610245066955) (lf 122610245066955)) (lf 3440941)) (node (node (lf 6789122479188201341064) (lf 15033958464) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819194011) (lf 999900281473581064) (lf 12819194011) (lf 12819194011)) (lf 16040911075) (lf 3285391)) (node (node (lf 29140078338053) (lf 900814491930394668) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543875) (lf 792716003695263766) (lf 15369543875) (lf 15369543875)) (lf 1080995317645164718) (lf 1835147)))) (node (node (node (node (lf 1204357) (lf 1035922481355735084) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 1026919677798563892) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278150) (lf 999881586957287446) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1666396739890462770)) (node (node (lf 774698310208405636) (lf 1080989263955099748) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 1035947774485250120) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714439) (lf 936845485422542896) (lf 16040714439) (lf 16040714439)) (lf 3244301)) (node (node (lf 29138736029701) (lf 9150620972045170425880) (lf 29138736029701) (lf 29138736029701)) (node (lf 846777897163571348) (lf 828743704423596040) (lf 846777897163571348) (lf 846777897163571348)) (lf 141302345490593) (lf 3440961)) (node (node (lf 6375858207) (lf 15704342614) (lf 6375858207) (lf 6375858207)) (node (lf 12953575607) (lf 828744804203675660) (lf 12953575607) (lf 12953575607)) (lf 1925227) (lf 3416479))) (node (node (node (lf 1409392645) (lf 98965107228724) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 9150449851752004452406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460473106039078920) (lf 891813892027105312) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 7986798679)) (node (node (lf 1433739) (lf 98966247473176) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 14630764630) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670224) (lf 999907981276201030) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3293463)) (node (node (lf 84023517546404981246148614) (lf 131952938975276) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 828747002958528520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369789635) (lf 3244369)) (node (node (lf 1297071879269629968) (lf 1835134) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115557171361) (lf 7305586274501646270484) (lf 106115557171361) (lf 106115557171361)) (lf 15906726117) (lf 819738704125280280))) (node (node (node (lf 1105927) (lf 119860190306376) (lf 1105927) (lf 1105927)) (node (lf 10994466657705893576714) (lf 9150611981338590085174) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1053955576127045770) (lf 999889283538681892) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2105533)) (node (node (lf 5435957257) (lf 981884784525885464) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 128657894621290) (lf 12953460911) (lf 12953460911)) (node (lf 52232775721031) (lf 999903577189843006) (lf 52232775721031) (lf 52232775721031)) (lf 3211559)) (node (node (lf 18143619751945) (lf 12214517814) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288703129) (lf 8191102041038283653128) (lf 106115288703129) (lf 106115288703129)) (lf 15906676901) (lf 3457381)) (node (node (lf 2885984291) (lf 7379508371979579588652) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 936830092259754004) (lf 14161584323) (lf 14161584323)) (lf 61030076833871) (lf 12214255627))) (node (node (node (lf 10268778629) (lf 15034171531) (lf 10268778629) (lf 10268778629)) (node (lf 1351106279510458404) (lf 1026940574693621824) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 8191246172719034187814) (lf 6376005711) (lf 6376005711)) (lf 3195139)) (node (node (lf 1812111379) (lf 8855337958876459368472) (lf 1812111379) (lf 1812111379)) (node (lf 1499315) (lf 1117018060370149476) (lf 1499315) (lf 1499315)) (lf 122060489244874) (lf 3244337)) (node (node (lf 828750302635278472) (lf 131954281152576) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103366039781530) (lf 855758701897170952) (lf 103366039781530) (lf 103366039781530)) (lf 9076870067985174806694) (lf 3441009)) (node (node (lf 10773348923200854310916) (lf 9150611975841031946284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026930679425286276) (lf 101165136805910) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 202317723713616) (lf 15436144742))))) (node (node (node (node (node (lf 155653) (lf 16644104312) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 819754093999734836) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151028807) (lf 855766398478565398) (lf 56630151028807) (lf 56630151028807)) (lf 16175177937)) (node (node (lf 1138699) (lf 131956025982987) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1026926276613275712) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 101166478983210) (lf 6375989319) (lf 6375989319)) (lf 3449251)) (node (node (lf 10134659219) (lf 1053925882802651160) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1117019159881777254) (lf 1482805) (lf 1482805)) (lf 69825364418591) (lf 3424565)) (node (node (lf 14698111123) (lf 15034024008) (lf 14698111123) (lf 14698111123)) (node (lf 12953559221) (lf 8781532959386884407304) (lf 12953559221) (lf 12953559221)) (lf 2040039) (lf 3391859))) (node (node (node (lf 1597575) (lf 819754097288069172) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 8855464075059188760628) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 936849887898239002) (lf 40136939708425) (lf 40136939708425)) (lf 1859763)) (node (node (lf 253969) (lf 1053968765702455398) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 9150611991234194735176) (lf 3288719403) (lf 3288719403)) (node (lf 7583965257) (lf 936853188446388286) (lf 7583965257) (lf 7583965257)) (lf 3293455)) (node (node (lf 10268876933) (lf 1116976278928293912) (lf 10268876933) (lf 10268876933)) (node (lf 30239992635415) (lf 8191020976244990836744) (lf 30239992635415) (lf 30239992635415)) (lf 1153045214564843680) (lf 3211591)) (node (node (lf 10671579287) (lf 15302606948) (lf 10671579287) (lf 10671579287)) (node (lf 12819292335) (lf 747674509863337996) (lf 12819292335) (lf 12819292335)) (lf 1630361895557480490) (lf 3473791))) (node (node (node (lf 4630814725) (lf 100064618528822) (lf 4630814725) (lf 4630814725)) (node (lf 1515687) (lf 9150485880549023481910) (lf 1515687) (lf 1515687)) (node (lf 114912455614601) (lf 882793493800976416) (lf 114912455614601) (lf 114912455614601)) (lf 16577781943)) (node (node (lf 1433759) (lf 14630977560) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 15033417814) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 999913478834339920) (lf 1794259) (lf 1794259)) (lf 3244315)) (node (node (lf 711652314142883974) (lf 109963242962996) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076653868811560468630) (lf 7674566185375712411656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772442819) (lf 3277145)) (node (node (lf 123705863905425) (lf 15301853284) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595545776) (lf 7305658332095684329492) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1080994218402152620) (lf 123155503964184))) (node (node (node (lf 1122439) (lf 1080973870792310856) (lf 1122439) (lf 1122439)) (node (lf 11611234467) (lf 1053942376819408950) (lf 11611234467) (lf 11611234467)) (node (lf 5436432397) (lf 882806693175001126) (lf 5436432397) (lf 5436432397)) (lf 1720444884563640382)) (node (node (lf 10805715085) (lf 819738703521300504) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 1080989269927788644) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511405016791359471638) (lf 999906875724726340) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162411)) (node (node (lf 10330573011789929414664) (lf 128655075131446) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711688377) (lf 792708307113869320) (lf 16711688377) (lf 16711688377)) (lf 56631493189671) (lf 3424615)) (node (node (lf 15235063971) (lf 819749698637578284) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 720658409657204758) (lf 14161633475) (lf 14161633475)) (lf 110620845065368920025317422) (lf 13422362635)))) (node (node (node (node (lf 548875) (lf 900814488306286599) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 7379562419573154644020) (lf 11611185285) (lf 11611185285)) (node (lf 98530627489893313900199942) (lf 7674737329858134196246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 141303419117745)) (node (node (lf 614411) (lf 128657893703691) (lf 614411) (lf 614411)) (node (lf 103915460059277) (lf 119860189904968) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 101166881636400) (lf 14027448519) (lf 14027448519)) (lf 3178761)) (node (node (lf 10403111059) (lf 1026940572009267224) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 5903588682303826657288) (lf 169328347742228) (lf 169328347742228)) (lf 123710025195679) (lf 3359031)) (node (node (lf 2214846487) (lf 131954818023496) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 8781541966586139164680) (lf 35738356211743) (lf 35738356211743)) (lf 2040037) (lf 3424633))) (node (node (node (lf 1597587) (lf 98961818288139) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 1080962875072053300) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852101) (lf 738678305724858400) (lf 48933703852101) (lf 48933703852101)) (lf 8523817079)) (node (node (lf 81605370723245044590002182) (lf 1080992560946429963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8855491107652069310536) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 936856486981271620) (lf 132506252353743) (lf 132506252353743)) (lf 3227925)) (node (node (lf 30238247673875) (lf 109962706092076) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 828744803935240200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7181475939) (lf 3342663)) (node (node (lf 14966579351) (lf 16644784248) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 101164465717260) (lf 35738356162593) (lf 35738356162593)) (lf 131407411765419) (lf 105562176487435))) (node (node (node (lf 13221568645) (lf 1116992772206690358) (lf 13221568645) (lf 13221568645)) (node (lf 1515685) (lf 1080963973643943990) (lf 1515685) (lf 1515685)) (node (lf 13490495625) (lf 828753601907441700) (lf 13490495625) (lf 13490495625)) (lf 25233924214)) (node (node (lf 1187857) (lf 131951596797976) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 1053968763756265558) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 1071978769453793374) (lf 14698569875) (lf 14698569875)) (lf 3211553)) (node (node (lf 1253401) (lf 125356405981236) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 7674584199774221926408) (lf 12953526455) (lf 12953526455)) (lf 195719848542276) (lf 3244383)) (node (node (lf 1008894837821472912) (lf 15436071014) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9445602263833815416992) (lf 891813891221798932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 62129856929871) (lf 1116976279532273688))) (node (node (node (lf 1122313) (lf 15033491542) (lf 1122313) (lf 1122313)) (node (lf 15771984035) (lf 900825484362317888) (lf 15771984035) (lf 15771984035)) (node (lf 5436383245) (lf 101166210547750) (lf 5436383245) (lf 5436383245)) (lf 17249018049)) (node (node (lf 11879456905) (lf 8633941001194523066392) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 126458870612070) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882073) (lf 999907975236354118) (lf 66526426882073) (lf 66526426882073)) (lf 3309867)) (node (node (lf 88520954929289) (lf 109964048269376) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819341467) (lf 909828288926007304) (lf 12819341467) (lf 12819341467)) (lf 13208400242012121219110) (lf 3441003)) (node (node (lf 29140078338083) (lf 8486403088396713525292) (lf 29140078338083) (lf 29140078338083)) (node (lf 6778560579) (lf 7305658333195195957270) (lf 6778560579) (lf 6778560579)) (lf 1080995317913796782) (lf 1835015)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156845395979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 981894682009731124) (lf 15369281669) (lf 15369281669)) (node (lf 927851487757353094) (lf 909809594007109654) (lf 927851487757353094) (lf 927851487757353094)) (lf 811091)) (node (node (lf 1663115) (lf 15033417739) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 1080973869248593992) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 7674737344151785357360) (lf 14966972619) (lf 14966972619)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 123155503890456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 5534689829625983565832) (lf 101716973625493) (lf 101716973625493)) (lf 122610177917086) (lf 3309887)) (node (node (lf 6375596059) (lf 1835094) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672815) (lf 8781587002582412951560) (lf 69823216672815) (lf 69823216672815)) (lf 1974473) (lf 3539321))) (node (node (node (lf 1409359877) (lf 1080962874132037639) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 8486367065097252634678) (lf 12282355879) (lf 12282355879)) (node (lf 12101460473106039095364) (lf 747685504979615776) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 8523800679)) (node (node (lf 1433745) (lf 1117024658043895920) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1117002667207360584) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898670280) (lf 909835988728627270) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3211543)) (node (node (lf 47832447049751) (lf 125355869110316) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 675614716802023432) (lf 105015777091735) (lf 105015777091735)) (lf 7181459523) (lf 3490121)) (node (node (lf 35736342700049) (lf 15705309290) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691421881) (lf 936825694213242892) (lf 106115691421881) (lf 106115691421881)) (lf 1062978719843958954) (lf 136348502523915))) (node (node (node (lf 11074183301) (lf 1116998269764829248) (lf 11074183301) (lf 11074183301)) (node (lf 1515657) (lf 1080987068085960758) (lf 1515657) (lf 1515657)) (node (lf 129207314800843) (lf 7674737337554715590692) (lf 129207314800843) (lf 129207314800843)) (lf 17249018041)) (node (node (lf 5435957261) (lf 7084369463003828371480) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 131949851967574) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14094467220) (lf 891817185730150462) (lf 14094467220) (lf 14094467220)) (lf 3195173)) (node (node (lf 18143619768329) (lf 136351522422836) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622839) (lf 7305658325498614562824) (lf 16711622839) (lf 16711622839)) (lf 195719848296484) (lf 3375461)) (node (node (lf 1008911880453030032) (lf 136355548954736) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5033746499) (lf 7674737328758622568468) (lf 5033746499) (lf 5033746499)) (lf 69826572574799) (lf 12080701492))) (node (node (node (lf 9740205138888510980100) (lf 136348502523990) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 1053947873035206720) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 882796792335859750) (lf 1695823) (lf 1695823)) (lf 1157561459784024256)) (node (node (lf 14027202705) (lf 1008916277894905880) (lf 14027202705) (lf 14027202705)) (node (lf 1482931) (lf 1053967665586847844) (lf 1482931) (lf 1482931)) (node (lf 122610245066907) (lf 1071971067906162768) (lf 122610245066907) (lf 122610245066907)) (lf 3522861)) (node (node (lf 720660063086346376) (lf 125357211287616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466222563498) (lf 1071957875511640072) (lf 104466222563498) (lf 104466222563498)) (lf 16577847527) (lf 3342703)) (node (node (lf 55528894341157) (lf 94566456410156) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 855785094336987158) (lf 15369576645) (lf 15369576645)) (lf 1076488969238724782) (lf 15301640199)))) (node (node (node (node (lf 1335429) (lf 1053936877918584843) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 1080962874132316212) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 1071939182068957206) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023651)) (node (node (lf 79174300680324) (lf 1080989262411497483) (lf 79174300680324) (lf 79174300680324)) (node (lf 8707655931444491223180) (lf 1035951073020133448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040845519) (lf 999895880608448560) (lf 16040845519) (lf 16040845519)) (lf 3162383)) (node (node (lf 1243006692703223812) (lf 1035911485635477528) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 828761849185206420) (lf 7231790284410349322248) (lf 828761849185206420) (lf 828761849185206420)) (lf 141302345375905) (lf 3473729)) (node (node (lf 10805829787) (lf 16107044950) (lf 10805829787) (lf 10805829787)) (node (lf 12953575599) (lf 7305586270103599759372) (lf 12953575599) (lf 12953575599)) (lf 61030076604459) (lf 3359103))) (node (node (node (lf 2483134469) (lf 98964502642699) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 1008916279908171830) (lf 11879637157) (lf 11879637157)) (node (lf 114912455614661) (lf 936849888300892192) (lf 114912455614661) (lf 114912455614661)) (lf 7986798647)) (node (node (lf 1695883) (lf 100065759117336) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 125359358771286) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906933904) (lf 1071965575314260038) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3326231)) (node (node (lf 84023517546408279848181766) (lf 136350985551916) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 7305604282303086018568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369789603) (lf 3293521)) (node (node (lf 10625612834976808763408) (lf 126459138850916) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115557105825) (lf 675621313871790100) (lf 106115557105825) (lf 106115557105825)) (lf 15906726061) (lf 864774700399067160))) (node (node (node (lf 73735) (lf 123158725189704) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 1026920779055136822) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173398212746) (lf 828755801064947750) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1941693)) (node (node (lf 3288604689) (lf 8412535036313332006936) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 131956429504624) (lf 12953460909) (lf 12953460909)) (node (lf 52232775720983) (lf 7674737355146901635140) (lf 52232775720983) (lf 52232775720983)) (lf 3227943)) (node (node (lf 48930482233365) (lf 14631223350) (lf 48930482233365) (lf 48930482233365)) (node (lf 136902151184565) (lf 7305676339897124077576) (lf 136902151184565) (lf 136902151184565)) (lf 15369543845) (lf 3506533)) (node (node (lf 2886000675) (lf 7379517379178834346028) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 999880487445659668) (lf 15235326147) (lf 15235326147)) (lf 61030076833839) (lf 12885426183))) (node (node (node (lf 10268844169) (lf 125358956118027) (lf 10268844169) (lf 10268844169)) (node (lf 11068262641749675245580) (lf 1026943873228505152) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 936839987864404006) (lf 7449747535) (lf 7449747535)) (lf 3227907)) (node (node (lf 5570207763) (lf 900803496814116888) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 9150639029324633423974) (lf 12282388643) (lf 12282388643)) (lf 122060489244826) (lf 3260721)) (node (node (lf 828750302635262088) (lf 136352327729216) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 104465551409306) (lf 8191210127429340741640) (lf 104465551409306) (lf 104465551409306)) (lf 16175128805) (lf 3457393)) (node (node (lf 10773348927598900822020) (lf 1026915281496997932) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 999900282413105174) (lf 1630279) (lf 1630279)) (lf 202317723713584) (lf 15435874315))))) (node (node (node (node (node (lf 286725) (lf 16643981323) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 8412535051706494795828) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 8191210135125922136086) (lf 56630687899719) (lf 56630687899719)) (lf 132507057660081)) (node (node (lf 106507) (lf 136354072682616) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 8855473088855513284672) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 855785096081817648) (lf 7449731143) (lf 7449731143)) (lf 3482023)) (node (node (lf 10403094675) (lf 1080947480969527320) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 9150666053121420951658) (lf 169328347856932) (lf 169328347856932)) (lf 1576312102153994270) (lf 3473717)) (node (node (lf 981871590588432522) (lf 125357748158536) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559213) (lf 7674737322161552801800) (lf 12953559213) (lf 12953559213)) (lf 1892553) (lf 3252619))) (node (node (node (lf 1335435) (lf 819754091852234763) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 1026919679543509044) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852103) (lf 101165405241370) (lf 48933703852103) (lf 48933703852103)) (lf 1728691)) (node (node (lf 385041) (lf 1080990363466727526) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 8634112164368642523208) (lf 3288719399) (lf 3288719399)) (node (lf 7583965201) (lf 104465953390654) (lf 7583965201) (lf 7583965201)) (lf 3326223)) (node (node (lf 12147957909) (lf 98967589650476) (lf 12147957909) (lf 12147957909)) (node (lf 34638307581975) (lf 8781316786604770230280) (lf 34638307581975) (lf 34638307581975)) (lf 140752589553824) (lf 3227975)) (node (node (lf 12819095707) (lf 15436824678) (lf 12819095707) (lf 12819095707)) (node (lf 12819292319) (lf 828759097855049740) (lf 12819292319) (lf 12819292319)) (lf 131407546245291) (lf 3539327))) (node (node (node (lf 9463472261) (lf 1026920779659116598) (lf 9463472261) (lf 9463472261)) (node (lf 1368201) (lf 900819989488533558) (lf 1368201) (lf 1368201)) (node (lf 13490512009) (lf 891800693055733792) (lf 13490512009) (lf 13490512009)) (lf 136356019617974)) (node (node (lf 1695903) (lf 125354526933016) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 1035953265466703958) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 1071971072872398928) (lf 1728707) (lf 1728707)) (lf 3277083)) (node (node (lf 819738705199775878) (lf 12080300084) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288719541) (lf 720650713075810312) (lf 106115288719541) (lf 106115288719541)) (lf 15772442787) (lf 3342681)) (node (node (lf 123708011454617) (lf 128658296356966) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545760) (lf 747678907909849108) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1957999) (lf 1026904286984699928))) (node (node (node (lf 1237127) (lf 1117002667811340360) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 9150666024534118629430) (lf 129204227498147) (lf 129204227498147)) (node (lf 614469) (lf 891813892429758502) (lf 614469) (lf 614469)) (lf 1720444884563509310)) (node (node (lf 11879456909) (lf 864774697110732824) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 125359358984292) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 936857580050448454) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3195179)) (node (node (lf 88520954929301) (lf 131953610063926) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184537) (lf 855785093397463048) (lf 136902151184537) (lf 136902151184537)) (lf 61029808136231) (lf 3457383)) (node (node (lf 11476983971) (lf 7379562415175108132908) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 7305649325995941199894) (lf 15235375299) (lf 15235375299)) (lf 132507192090831) (lf 1106006)))) (node (node (node (node (lf 286739) (lf 900814492534374444) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 8412580087702768582708) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 891795195497594902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9445818464107209818288)) (node (node (lf 1155211) (lf 131956428824688) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 123158724788296) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 855780692129726512) (lf 14966989007) (lf 14966989007)) (lf 3211529)) (node (node (lf 12013723795) (lf 1026943870544150552) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 7231754255613330292744) (lf 101716973740181) (lf 101716973740181)) (lf 1008928926708908190) (lf 3408183)) (node (node (lf 4228128799) (lf 136352864600136) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 909801897425715208) (lf 69823350956087) (lf 69823350956087)) (lf 1876169) (lf 3449251))) (node (node (node (lf 1597603) (lf 1026919680147488820) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 7379562420672666271798) (lf 11745419427) (lf 11745419427)) (node (lf 44535120437257) (lf 828753601639006240) (lf 44535120437257) (lf 44535120437257)) (lf 8121147495)) (node (node (lf 1187979) (lf 1117021359509012586) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 1053952272424058952) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353737) (lf 107764488273988) (lf 132506252353737) (lf 132506252353737)) (lf 3277077)) (node (node (lf 30238650343447) (lf 11543429164) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578646) (lf 7231799291609604079624) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6778806307) (lf 3408201)) (node (node (lf 14966841503) (lf 1785982) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 1071957875780075532) (lf 175926223028272) (lf 175926223028272)) (lf 1071986469458690250) (lf 9060401163))) (node (node (node (lf 10000375941) (lf 100064887291958) (lf 10000375941) (lf 10000375941)) (node (lf 1351817) (lf 100064014549046) (lf 1351817) (lf 1351817)) (node (lf 14027399305) (lf 891813892295540772) (lf 14027399305) (lf 14027399305)) (lf 206716307161176)) (node (node (lf 1140957193) (lf 136349643374616) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 126452293746774) (lf 62126769446957) (lf 62126769446957)) (node (lf 14161584277) (lf 7305793463174249873470) (lf 14161584277) (lf 14161584277)) (lf 3244321)) (node (node (lf 18143619768341) (lf 126455917625396) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 738665111585325064) (lf 106115288719513) (lf 106115288719513)) (lf 195719848542244) (lf 3318163)) (node (node (lf 1008911880453079192) (lf 131957099724906) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1597507) (lf 936849887495585812) (lf 1597507) (lf 1597507)) (lf 62129856929839) (lf 83571944439832))) (node (node (node (lf 40133852209157) (lf 125353386082390) (lf 40133852209157) (lf 40133852209157)) (node (lf 8633859947400709554314) (lf 9150485886046581620800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 663565) (lf 999900283486847014) (lf 663565) (lf 663565)) (lf 17248952545)) (node (node (lf 14026940553) (lf 8855301930079440338968) (lf 14026940553) (lf 14026940553)) (node (lf 3691405347) (lf 1117024664016584816) (lf 3691405347) (lf 3691405347)) (node (lf 66526426767385) (lf 1071965570348023878) (lf 66526426767385) (lf 66526426767385)) (lf 3375405)) (node (node (lf 88520954912905) (lf 12885606464) (lf 88520954912905) (lf 88520954912905)) (node (lf 12684976283) (lf 936849886690279432) (lf 12684976283) (lf 12684976283)) (lf 13208400238163494748198) (lf 3457387)) (node (node (lf 55528357404707) (lf 8633977040986658373676) (lf 55528357404707) (lf 55528357404707)) (node (lf 6778593349) (lf 747680007421476886) (lf 6778593349) (lf 6778593349)) (lf 8855513644349823500462) (lf 1835143)))) (node (node (node (node (lf 1106053) (lf 1026915282100977708) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 8486403092794760036404) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 936831191771381782) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 811059)) (node (node (lf 1155085) (lf 1035953267681312868) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 109959619199048) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 891809489148756016) (lf 16040714443) (lf 16040714443)) (lf 3326217)) (node (node (lf 1220629) (lf 8855464059666025971736) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 5903624711100845686792) (lf 103915996881045) (lf 103915996881045)) (lf 141302345490641) (lf 3350935)) (node (node (lf 4228112407) (lf 15301640278) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672799) (lf 999873890375893000) (lf 69823216672799) (lf 69823216672799)) (lf 2040009) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1080962874132037643) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 8633941017687197483062) (lf 15503646887) (lf 15503646887)) (node (lf 12101424440460528091144) (lf 7305703374689027883040) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 8523800663)) (node (node (lf 1695889) (lf 131950456062064) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 125358956118102) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322158224) (lf 936857586492899398) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 126455380754476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 8191029983444245594120) (lf 105015642841239) (lf 105015642841239)) (lf 15504023779) (lf 3391821)) (node (node (lf 10625612834976808763408) (lf 16107962480) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691389089) (lf 999876089399148556) (lf 106115691389089) (lf 106115691389089)) (lf 1071985919098699946) (lf 9060728843))) (node (node (node (lf 13221666949) (lf 105562176995392) (lf 13221666949) (lf 13221666949)) (node (lf 828759099600830600) (lf 123157517156406) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314768067) (lf 891802892078989348) (lf 129207314768067) (lf 129207314768067)) (lf 140754200477880)) (node (node (lf 2214731785) (lf 7379517368183718068248) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 136347898544214) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1605780) (lf 8191246185913173721150) (lf 1605780) (lf 1605780)) (lf 3309861)) (node (node (lf 48930482233367) (lf 12080627764) (lf 48930482233367) (lf 48930482233367)) (node (lf 136901614297241) (lf 7674593206973476683784) (lf 136901614297241) (lf 136901614297241)) (lf 15369789637) (lf 3391845)) (node (node (lf 1335331) (lf 16107159664) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 891794095985967124) (lf 13356277955) (lf 13356277955)) (lf 69826572574767) (lf 12080021515))) (node (node (node (lf 9740205143286557491204) (lf 8456421387) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 1080969471202082880) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 7674737338654227218470) (lf 5436465227) (lf 5436465227)) (lf 3162371)) (node (node (lf 1204243) (lf 8412616101106624823320) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 9150666049822886068324) (lf 12148170915) (lf 12148170915)) (lf 122610245001371) (lf 3178801)) (node (node (lf 828750302635278484) (lf 126456722931776) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 104466222563482) (lf 7305766411889671651336) (lf 104466222563482) (lf 104466222563482)) (lf 16040911047) (lf 3375473)) (node (node (lf 55528894275589) (lf 1035951071141085228) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495621) (lf 891813891356016662) (lf 13490495621) (lf 13490495621)) (lf 1974385) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 1116987274648551468) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 98964502921268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 828753601236353050) (lf 1646665) (lf 1646665)) (lf 2023635)) (node (node (lf 774698310208405636) (lf 1117018060974129252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 1053965471529648200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1071953475720118320) (lf 1712209) (lf 1712209)) (lf 3211535)) (node (node (lf 10268876947) (lf 9150638986443679940632) (lf 10268876947) (lf 10268876947)) (node (lf 846776247694688404) (lf 7305577260705321746440) (lf 846776247694688404) (lf 846776247694688404)) (lf 140752589668560) (lf 3522881)) (node (node (lf 10805829783) (lf 16643981398) (lf 10805829783) (lf 10805829783)) (node (lf 12953575583) (lf 675616915825278988) (lf 12953575583) (lf 12953575583)) (lf 1630363545429098570) (lf 3383707))) (node (node (node (lf 4630618117) (lf 900819985864507399) (lf 4630618117) (lf 4630618117)) (node (lf 1368229) (lf 8412616117599299239990) (lf 1368229) (lf 1368229)) (node (lf 13490512069) (lf 101165807894560) (lf 13490512069) (lf 13490512069)) (lf 7986667575)) (node (node (lf 1302663) (lf 105563317338136) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 128657893703766) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898621072) (lf 936859785516154954) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3490073)) (node (node (lf 100615582834835) (lf 11543756844) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 828750301493461000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15772475619) (lf 3342673)) (node (node (lf 123705863954585) (lf 128658162139236) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 7305631310497920057364) (lf 106115288670369) (lf 106115288670369)) (lf 16175177957) (lf 900803497418096664))) (node (node (node (lf 188423) (lf 1026930675263766600) (lf 188423) (lf 188423)) (node (lf 10994736874783114616842) (lf 8855473083357955145782) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1053962173196812426) (lf 828759099599880230) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 17181802684)) (node (node (lf 5436088337) (lf 8486322012608304431128) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 136354476015736) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 891820484265033796) (lf 48934106488855) (lf 48934106488855)) (lf 3260711)) (node (node (lf 48929945329673) (lf 15033876534) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622745) (lf 7231916385199915925512) (lf 12416622745) (lf 12416622745)) (lf 130307497435301) (lf 3539301)) (node (node (lf 6644129827) (lf 8412535047308448284716) (lf 6644129827) (lf 6644129827)) (node (lf 13624729795) (lf 693636811892932630) (lf 13624729795) (lf 13624729795)) (lf 69826438324303) (lf 12886007872))) (node (node (node (lf 13490069641) (lf 125358956437604) (lf 13490069641) (lf 13490069641)) (node (lf 1351106279510458380) (lf 1035951072483262528) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 999890383050309670) (lf 5302214727) (lf 5302214727)) (lf 3260675)) (node (node (lf 1812127763) (lf 119856968679448) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 1053968765098475622) (lf 12282388627) (lf 12282388627)) (lf 120410617757850) (lf 3309873)) (node (node (lf 1270031589404983306) (lf 12885934144) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1581245) (lf 7305793433487435923464) (lf 1581245) (lf 1581245)) (lf 1892581) (lf 3482023)) (node (node (lf 11611185315) (lf 1035922480751755308) (lf 11611185315) (lf 11611185315)) (node (lf 47833655337027) (lf 1071957876451164182) (lf 47833655337027) (lf 47833655337027)) (lf 202317723467824) (lf 15704342539))))) (node (node (node (node (node (lf 548869) (lf 1032203) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 8855256909476329340980) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687883331) (lf 7305793441184017317910) (lf 56630687883331) (lf 56630687883331)) (lf 17248952529)) (node (node (lf 221195) (lf 125359358771211) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1035933475868033088) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 891813893100847152) (lf 7449862223) (lf 7449862223)) (lf 3514795)) (node (node (lf 12013707411) (lf 83571340132376) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 1117021358905032810) (lf 169328347856916) (lf 169328347856916)) (lf 1576329145188204574) (lf 3506485)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 891787498916200456) (lf 12685058221) (lf 12685058221)) (lf 16712081637) (lf 3375481))) (node (node (node (lf 1597579) (lf 900818890580885556) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 8855473082258443518004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 7305793443383040573466) (lf 44535120453641) (lf 44535120453641)) (lf 135255098540210)) (node (node (lf 385055) (lf 1117019160485757030) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 8855473093253559795784) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540187664) (lf 999903583229689918) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3178773)) (node (node (lf 12147925125) (lf 100067101294636) (lf 12147925125) (lf 12147925125)) (node (lf 65424633159703) (lf 5903633718300100444168) (lf 65424633159703) (lf 65424633159703)) (lf 1859683) (lf 3260743)) (node (node (lf 14966579355) (lf 15705260138) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 891813890684928012) (lf 864796144030826654) (lf 864796144030826654)) (lf 130307900334283) (lf 83571943604235))) (node (node (node (lf 10000343173) (lf 1035927978913873974) (lf 10000343173) (lf 10000343173)) (node (lf 1450149) (lf 123157516828726) (lf 1450149) (lf 1450149)) (node (lf 14027399365) (lf 936836689329520672) (lf 14027399365) (lf 14027399365)) (lf 2039929)) (node (node (lf 1695919) (lf 126454038577176) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 1080989262411497558) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 122058139484248) (lf 1728659) (lf 1728659)) (lf 3326235)) (node (node (lf 819742003801809030) (lf 14631206964) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416639157) (lf 8191075019440519381000) (lf 12416639157) (lf 12416639157)) (lf 1876069) (lf 3162463)) (node (node (lf 123708011454609) (lf 131956831289446) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595480224) (lf 7305703368091958116372) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 62129856929895) (lf 1035911486239457304))) (node (node (node (lf 1368199) (lf 109960223506504) (lf 1368199) (lf 1368199)) (node (lf 15772000427) (lf 1080963974583681078) (lf 15772000427) (lf 15772000427)) (node (lf 5033730061) (lf 909828290939273254) (lf 5033730061) (lf 5033730061)) (lf 17249018097)) (node (node (lf 14026940557) (lf 8412580072309605793816) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 1053968771675144294) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 8191291226307494019142) (lf 66526426882121) (lf 66526426882121)) (lf 3244331)) (node (node (lf 84122774184073) (lf 136351656640566) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 882806691161735176) (lf 16711622809) (lf 16711622809)) (lf 65427854647335) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 900814489246040108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 738672808166719510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407411994831) (lf 1785867)))) (node (node (node (node (lf 548883) (lf 900814488306286603) (lf 548883) (lf 548883)) (node (lf 12148056197) (lf 8486367063997741006900) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768226848774) (lf 8191246163922941165590) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 974947)) (node (node (lf 1269899) (lf 136354475335800) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 1026930672914841672) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 7305793455477668479024) (lf 16040730831) (lf 16040730831)) (lf 3227913)) (node (node (lf 14161207443) (lf 1080987066072694808) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 7305541231908302716936) (lf 99517816152213) (lf 99517816152213)) (lf 1008928926708908190) (lf 3424567)) (node (node (lf 6375612447) (lf 13422805064) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956079) (lf 936823495189987336) (lf 69823350956079) (lf 69823350956079)) (lf 16712081609) (lf 3473785))) (node (node (node (lf 7158066364012550996100) (lf 1035926879402246196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 1008911881861595190) (lf 12282290339) (lf 12282290339)) (node (lf 48933166948361) (lf 7305658338692754096160) (lf 48933166948361) (lf 48933166948361)) (lf 8121147479)) (node (node (lf 1187975) (lf 128651921178730) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 9150666034429723279432) (lf 7449468971) (lf 7449468971)) (node (lf 123709085524113) (lf 999906881764573252) (lf 123709085524113) (lf 123709085524113)) (lf 3293461)) (node (node (lf 47830836387863) (lf 14631141420) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512780695877238806) (lf 7305586267904576503816) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7181492323) (lf 3424585)) (node (node (lf 1318945) (lf 15302656100) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 7674737324360576057356) (lf 175926223028256) (lf 175926223028256)) (lf 1071986469458690218) (lf 15033491467))) (node (node (node (lf 11074117765) (lf 123158187737099) (lf 11074117765) (lf 11074117765)) (node (lf 1515697) (lf 1026943872557416502) (lf 1515697) (lf 1515697)) (node (lf 936859236700815496) (lf 936849888569327652) (lf 936859236700815496) (lf 936859236700815496)) (lf 25233924184)) (node (node (lf 2214731789) (lf 7379472332187444281368) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 1117021358502264918) (lf 62125695672337) (lf 62125695672337)) (node (lf 1720516) (lf 882809986475393086) (lf 1720516) (lf 1720516)) (lf 3277089)) (node (node (lf 13745439023113) (lf 128654940913716) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 828753600028393480) (lf 136902151184567) (lf 136902151184567)) (lf 1603336999258325028) (lf 3342687)) (node (node (lf 1008911880453079184) (lf 136355146301546) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4765294659) (lf 101165002588180) (lf 4765294659) (lf 4765294659)) (lf 69826572574823) (lf 11543085067))) (node (node (node (lf 9739988966106397196292) (lf 126452897726550) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 900825487046672448) (lf 1417261) (lf 1417261)) (node (lf 565261) (lf 1071957877524906022) (lf 565261) (lf 565261)) (lf 17248952513)) (node (node (lf 11879587985) (lf 864774699795087384) (lf 11879587985) (lf 11879587985)) (node (lf 3691405331) (lf 1035953267077333092) (lf 3691405331) (lf 3691405331)) (node (lf 1549287205854838808) (lf 999910174259609674) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3391789)) (node (node (lf 101715631349909) (lf 14631305280) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819259547) (lf 101164197281800) (lf 12819259547) (lf 12819259547)) (lf 13208400242012120989734) (lf 3539307)) (node (node (lf 55528894275619) (lf 9150485875051465343020) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495683) (lf 828759098526138390) (lf 13490495683) (lf 13490495683)) (lf 1080995317913600174) (lf 1835019)))) (node (node (node (node (lf 1138821) (lf 1026915279751708683) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 900818889976905780) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 8191291199919214952470) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 679987)) (node (node (lf 9887652990688889487364) (lf 1053967664244621323) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 123159933681736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 8191246178216592326704) (lf 14966972615) (lf 14966972615)) (lf 3195149)) (node (node (lf 29138736029715) (lf 9150611964845915668504) (lf 29138736029715) (lf 29138736029715)) (node (lf 846777897163571364) (lf 6124985639985762959368) (lf 846777897163571364) (lf 846777897163571364)) (lf 123710025113761) (lf 3408193)) (node (node (lf 6375596055) (lf 15435874390) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 1071931485487562760) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1117024664420122824) (lf 3219847))) (node (node (node (lf 4630585349) (lf 1116991672695062580) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360931) (lf 8855301946572114755638) (lf 100617059360931) (lf 100617059360931)) (node (lf 12101460469257547055112) (lf 792721501253402656) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 8523800631)) (node (node (lf 1302667) (lf 136348502573176) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 126458467762262) (lf 11879702699) (lf 11879702699)) (node (lf 1080978823360086160) (lf 108863999901766) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 128654404042796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 8781325793804024987656) (lf 135802505322647) (lf 135802505322647)) (lf 15772459235) (lf 3178833)) (node (node (lf 1297054836638023696) (lf 16644833400) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 106115691323553) (lf 828744804740546580) (lf 106115691323553) (lf 106115691323553)) (lf 16175177963) (lf 10201653272))) (node (node (node (lf 13221798021) (lf 109960223178824) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8855464076158700388406) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 936838888352776228) (lf 981897982089117834) (lf 981897982089117834)) (lf 2105581)) (node (node (lf 3288473609) (lf 819738700836945944) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 125359359737956) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721043) (lf 936853182003937342) (lf 52232775721043) (lf 52232775721043)) (lf 3162407)) (node (node (lf 48929945346057) (lf 109963377180726) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 747672310840082440) (lf 12953526453) (lf 12953526453)) (lf 15906676933) (lf 3424613)) (node (node (lf 2617548835) (lf 16644030584) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 8191246162823429537812) (lf 13624713411) (lf 13624713411)) (lf 69826438324327) (lf 12214919222))) (node (node (node (lf 9740205143287027277830) (lf 9329164374) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 105561572687936) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 891803991590617126) (lf 5436465223) (lf 5436465223)) (lf 3187075)) (node (node (lf 1543675923) (lf 8486403077401597247512) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1080989263351119972) (lf 12148170899) (lf 12148170899)) (lf 120410684874907) (lf 3211569)) (node (node (lf 828746454143238280) (lf 128655746220096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 104466222497946) (lf 7674701293364533772296) (lf 104466222497946) (lf 104466222497946)) (lf 16577781959) (lf 3408241)) (node (node (lf 10773132750418740527108) (lf 123156846067756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369543813) (lf 936849887629803542) (lf 15369543813) (lf 15369543813)) (lf 62129856716849) (lf 15301640203)))) (node (node (node (node (lf 1204359) (lf 94567060717612) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 119858848055348) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 891813891624452122) (lf 44535120453701) (lf 44535120453701)) (lf 2023603)) (node (node (lf 94567664820362) (lf 125353386295396) (lf 94567664820362) (lf 94567664820362)) (node (lf 8707709976289488437388) (lf 1117015866312949832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7583965263) (lf 882809992917844030) (lf 7583965263) (lf 7583965263)) (lf 3244303)) (node (node (lf 12147925139) (lf 9150666008041444212760) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163456660) (lf 7674512142180183867400) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709957996704) (lf 3547567)) (node (node (lf 12819112095) (lf 1032278) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372719) (lf 720652912099065868) (lf 106115691372719) (lf 106115691372719)) (lf 1630363545429098538) (lf 3408255))) (node (node (node (lf 2483200005) (lf 900819990092513334) (lf 2483200005) (lf 2483200005)) (node (lf 11879637129) (lf 8486403093894271664182) (lf 11879637129) (lf 11879637129)) (node (lf 110514274869385) (lf 855771896036704288) (lf 110514274869385) (lf 110514274869385)) (lf 16712130791)) (node (node (lf 1433735) (lf 109961363914776) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 131956428636246) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 111063023157322) (lf 1728595) (lf 1728595)) (lf 3162395)) (node (node (lf 100615985504407) (lf 100067638165556) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 7231844327605877866504) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504007363) (lf 3359063)) (node (node (lf 123708011454623) (lf 131956697071716) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 720657310145576980) (lf 141300197695649) (lf 141300197695649)) (lf 16175177901) (lf 83571944112152))) (node (node (node (lf 319495) (lf 1035937874518523976) (lf 319495) (lf 319495)) (node (lf 10994736874783047434250) (lf 1035927978309894198) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436432453) (lf 792724799788285990) (lf 5436432453) (lf 5436432453)) (lf 69826438225983)) (node (node (lf 5436219409) (lf 8855256894083166552088) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 1035953273654001764) (lf 12953460881) (lf 12953460881)) (node (lf 52232641372183) (lf 8191246189211708604484) (lf 52232641372183) (lf 52232641372183)) (lf 3309863)) (node (node (lf 48930482233353) (lf 125356540198966) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622837) (lf 7305703361494888349704) (lf 16711622837) (lf 16711622837)) (lf 1062975421309026468) (lf 3359079)) (node (node (lf 11476967587) (lf 8855256905078282829868) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 828750302432985110) (lf 14161600707) (lf 14161600707)) (lf 69826438324271) (lf 12885426187))) (node (node (node (lf 13490135177) (lf 128657491050507) (lf 13490135177) (lf 13490135177)) (node (lf 1351104630041640972) (lf 1080987068757049408) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 891813892698193962) (lf 6375989323) (lf 6375989323)) (lf 3293443)) (node (node (lf 3422740499) (lf 123155503562776) (lf 3422740499) (lf 3422740499)) (node (lf 1466531) (lf 9150666050922397696102) (lf 1466531) (lf 1466531)) (lf 1826911) (lf 3375413)) (node (node (lf 1270031589404983306) (lf 13422477384) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1548469) (lf 7674728314962298044424) (lf 1548469) (lf 1548469)) (lf 16712081639) (lf 3539313)) (node (node (lf 12148056227) (lf 1116987274044571692) (lf 12148056227) (lf 12148056227)) (node (lf 56629748359235) (lf 7231979443291280621590) (lf 56629748359235) (lf 56629748359235)) (lf 16175194349) (lf 16107044875))))))
set_option maxRecDepth 524288 in
private def p24829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c72384c71f0e111bce38f86f28e671d4439947658efa1db23afc77d0ec91cc63be87308eb31df43ac46198f3a18623a7c79d0ecd1d363ce875e8e2b1c543b947458e2a1d3a3a1c7150e891cf638a873c8dab1d3436a46d38ee21d0a367c7710d9d19e63cb86788cfb1e5c36946198f021862009c67d002519ee33d80128cf319e400946758cea004a6bbc05f1aed05f60c4817c9bff0dfc6a642bd81220af210dc069043534960788d2488af024c22b40a1811a028222cc09308b11176049845c8473019c11c426d812209b220ac069082905060328140828f01940a3414980ca0522040c0630101027e046809e828b01940a2414380ca050a088c08f022106160478184882f01a420b441980d21062694c3dd1a5133e60338cf89b770b146dd4dfd82be06da0bec08701f205f26fdc543005d36be01980d71b5e1a34354c7970d52046a6fcc04d1b1137de06b8dae9beb040c08784d08def0a9c06d83ab05a51b8e371825e8dcb1bdc3724df3808a03846c4409b811a038c04d4df18ab60fe220dc069083537be13b81f68e2703c425b43c98e9a1c4a1e0c3c90cb20f0235fc7950d7d1b7e04280d104ee00ec04b467f802619fc36f4ded81ee053409a4deb820a00ba6f4c19d0191379e09e81129a27012c6894de5858217ca350c27701a235d2113c05f044d02ae35080aa9bc703cc24680c89bc30b6406446ad8ee21ab20dac3ab0369377e390868a8eff1dfc38f871d0761377636087229bb717d425b4dd9888e12da3b0c5690f061d826c8cd91015535de1558d769baf024415b80c89bab03bc0e54d978156365c09b4dd3864a00326e7c47500b60f4c6e74dd180b6373e213840c8d4b1a94055469b81561a6c3ca868b00e5373602d8153026d372e34787389b931a6c0554dc79af2089a3c1c7990f0618626c0c05b1b01368634786f880ef035402d80769b0300d403746b982a60354152800d80b61ae43a686df044a00340028d808d73016c34986b91b4136466c8822a8e231dc43884dc58d6a1b0a6c2c0130156361433c46eb8e9a1baa395c7150e551a7634e80aa9a3f02ac2538d1f0d351a6602d80cd012e01c4347869884b3022412c4dc3838a14926e0c78b0e3119fe3a6867e9a7718ac325478b8f1a1e2a351c6a301551b8e3718d3b05a536fe1838dbd822a13426b5c23b067535966b283048f371e743cd8d6a9b77123c064409981c202626dcc25b015636143724db78f2a1b8a36dc7850db536d6366868f8f0a1a3a6d7c05f1b5d36ce6b2864a9b631b9437b82d49a63011c6984daf806601ba6b3cd670c951a5e3cb86968deb1bd416a46898ea61a243cd86649b5b340c3a94dab87d2133a6d2c08900be076c6d2825b0db236563cb86e49b23365436d445b8126116a04cc08d008a0262394c935129a07cc4dd46d78b92272a340c0930912116a33bc6d70dbe19dc340868b0e52364234fc69f015536466c880728e4b1e143924da98896133a6d3c6df0e9a1ca26d2c1db044d368e1e984df0821368603780030269367e04b82d30d2e1bde3cb86f69b3b024c6cdc489019136666cb80aa9b27364c05546b58f0a1ad26cbc6b51b2b1e1434f4d938d4234bc09a46fd8d021bf26c8c00708190276046809c8d631e543584d8f80ba00d406a81531b1b01bc3bdc0ab0ef61a2a362c7710d89362e21d83f89b13023404d4d7f9afe1b5a6c3c7950dad1b063cb86c08e431e543904d858f2e1a726c1c6c9036d1ade35b87710db9360609a806f0d6235fe3ca868a9afb1e5c3544d7b8d021b7a3b4c7990ed135e636f80ab0d021a8a6bbc1db044935d616986f581561bd43bdc7950d351a16342877a9ae718ac6b186629ae30fcc2674d6f892e144a683c62b1a0d358e6b1879a9adb01ec0bc4d6b8c5619926b4c64d1acf0c1c6b2c7890e031e6438046838f161a0c38c83ac9ac71a243c3864c9ac30b1c1d64d5f8c7210142704d5d85e20c626adc115060d3566320866b069e19526abc62b0c9907860f0802e9aab18dc332470b8f3a1c2a6a8c37f1aa11c0e38183af0d061c626a9c79b0f3a1bfa6a8c35d1a99353e17383069a9b0bcc09283188d7b04c419646878d0e1af2387c6830e1e0cb239fc79d0e7d352e3c687029a930b440d983b0857b0af41364d478cc217e425ec79b0f3a1dd2259c4b3016a12f26a2c637071a0caa6a1c37506f2350604881df057e09b268ec3dd1a3934fe1ab8d3d87060c5a69dc7950de934e61c083789a6f125c0d5850c9a6b0e1432e4d33816a03140e5441380d2104a698c06301d205b40404d2f8ee21ada696c37f05e60c5a695c0bb018200ba0f0c1e103c6189a694c0690922104a693c49b01911d1e3ca874683a702bc05e81ce839b074c05881cc9a4b145c24684ba9a470eec690c0ef05c5347e3ca87369a3b024c24884568a37146c32e4d1b8a2a197268cc6710cb9344604983d71a21345e245806908760f5420a4d158342145c246850e9a27018c07684490101344624484568437122c2218412840f086c103802e9a1f192c2a68d0d8f121d563cc87549a17189430e81a3034a0cf2684c4a9095e0322683c64b0cc634163c38d038f3a1e6a680c62f09d619321aac66906aa1952088c111030933fe318864c99fb1314263802e99f70b342fe4cf983ca0af411c4cf7948e139c51d4279859a09e267ac4050865) (q (ReplayFast.packedGroup 6 0x3d0e3198f42982f019403480c1015e12ec6788c1719ce10a426e88569e87173c6a34f4180ca01a46638cb917f610a426e859510ad3cfe06080bd0a213cf65b7815516553cee06080af09693ce605e80af03952dee0328063166a0c945bd4ccb997215946654f3780ce019432082f9067d3cd61d68f338e3a1e92798c37f0cb93cbe1be83c69e5b019c03282f1067d3b7e06080af1dbd3cae3488727084e102c00380709e530a943c646778cee089a793c6210c4a079a792c38106e93c8e1e7842108153c860eb8f1f8566089a78ec04501c2020278dc01d0046009c0168f1999fa134a20ac49908293c5e05a80b30be53c561eb84569e270aa4068869e9e2301740cb86a29e1f0f943134f0d815e02b41eb8055005d05960b281429d270df47494f0b8046005425683f89e13019403181c502e53c1e3c48f058eaa152a781c37d0cb93c0631686489a6b19c469a4eff89a2135426283f89dfb19041a986549df714ac2a54ef987da152a77bc6110c9539d62958e750b393bd617b811f06393bce2e3852f0b393bc61c683ae9ddf01440504e0f812602447074eed87860b1c2fd4eeb969e318c2118c649dd3316c633859b18dd3b9e3a887789ce339c43ae4ee5811a02442e0821705393b8e10482969dc3128c2fc4edf8c0212ea76ec61d0ca93b6e0e283ca9db3340c3314ed78b7a197276ac5b30b6a16dc2f84ed3897e36aa768c7590e093b3e1b0835702513b36295854c8d7b18f435e4ecb8126023c26184fc8ae315c43134ec98d0a17e2387c70f0f413a261c28e889d8f19ac32a4ec581120a8c351467580be075c33a4ec381fa1b0a585c0d101b62c2a760c1d703ed0a16072828501393afe31986629d7b03bc0d080c89d77126420c4eb9809202023cdc79b0f0d3ade2a98eb59a1a192a759c52b0aa13ac675380c9011e0de2757ce430b3d3ab62fd8eab8d0a1e3a717ce4d19fd0cc6717840a86530ca430883309b47166c6d14ea9886210b460440418082046a753c091057e03226cbc6790d191b0e02e8d968d5b064435646ab83221aac361817e9d4b015c0174ea383b209d412c4ea18a7e3a7e32186269d3b02d405985ee8dcb0a8c16986e504b13a6e15181d904e2096a74cc1a30216052274bc497083139e62488e789b33062c6cc813a9d2b167c1c4825706e53a4e1cc82f906e53a4668186608573071415c4e8f8a521532746c56b1d171d343a94e8985b60f2a743c209062d0d66092835906313a16335865c9d0717243314e81857e0e9a73fc4c3099d39f62db865c9cf7126c2f84e7987ba105215cc5250a420f2c15c83c49cef170432e4e758a961d443b54e738cce1972738c709060939be30a854a9cdb0bcc1bc4e6b8986134a734c4c309a1399e1f984d49ccb19c428e4e638cda1972256c66d095a1492730c2e7071a0cb272fc3830cb939761c183189cb7099c69c45a18b92168272cc66f05c20f2a72bc7890c99394e72983069cab0fa42a545398a7614e40174e538c221932728c4c309f1393e1c0865c9c9b37041d7427d859a09f2379c6f304fd392e13385ae9c93099c1b94e4783be09b2722c08b011238fa721c78b0ed5390616d83c29c7f14ac2d14e3d811a038c0644e3b81ce38e60288d889c2b03c470a4e37881a38d66ef80729c6714f42d64e31806e108c2068e2f9bbe01c2647cc91192a10bc6474c91884610a46484e2d89e60442365c0970d9606da715c195064a04d2700c3d51c0138162dc8e049b4709c40ec8da29c53014404e4dfb8a8a37ea1f0c3e107be189a713c32501ee35dc35b81349c4b136c09b4e2383ae36046bf82249c430bc418b441b892e106a70fc4790e3d387628b81d09c371bac12f4de985b60262305c0651bd1181630586050cb93866066803100dd385e06384b49c2b145c0e7428f81ca013c147809c9c270c841d34de3873a032215cc2b9035a378a693c1ad1a4d38462f885ef1c1f14f42d94e0d879e102a705c103029136ee0d480651b751b2e34b86ca9c13126c6d24e07866e0cd43134d27858a349a702c5370b65380e2db85b29c03125c2094ded8916104a6e8c3050e021c5c1d64dcd891612d214ac6070c061972149c295052619726e4c02d07f1371668984d49b071c7c6c146ad826e37140bf40138d5a004a6e3c4991b630f5420a4da78c321bfa6d2c2c50be10a6e0d4810302810a5e14d865b052d368e1518db104b5367e02780e305260272355c6ab02351b8e044827103b21b8a6c8c71d075d0f661ed83d90c4d363e0c9871e8f3b0b141d3479581a200ec13b87948683013404d43398672187c1a0422b84561e666d3840c8f2f1c441cb46e385461b8a3cac0851b3d1a8604286a08f1b017c6e3478580be364233bc0610ced1e060c58d8e8efb11e4253477388fe368a34cc0850d311dc60c58dec8edb062c6e646b983161ae23b3c4771ba11d8e1558da480e7016c039406f80b601ba03ac05b00e901c602d8070844b017c112425b8112096a0bfc08702fd1036030840c812f021404b440b80c2102a208c0610821103e030840e8453017c114422b80be08aa09bc05d026d04e602e81388277017409d413580ba04d212fc08904bd0976044825c8eaf1e343b1472f8f1a1cba3a8c78d0ead1cd63cc87348ddf1e64377467b8f0a19ea355c7850d551c7e3ca8dc88ceb1e5433a471d8e3e) (ReplayFast.packedGroup 6 0x1eac45a81570862388c1908325074e1eea3d5c1d7054a035c35c87ab0f021ecc3da8d3b1a0a35523d8c06900ca303460784310a2a302a1a7c2a501ae19a4336867101520d3c42a88510f61215633880bf017a01a442a88b502ae374c7118e130f7522d6675851918892156034806517c214646074851854a035c33880bf017a01a403283ab0f760e9c19086b91c46057c60647bb99a2145466a47b190a2214c42a8d3b0c56174c6828660869f19a4336867100d210c479f847b0942146445a8851116631141d58d06807b1434095841d00d20194031834f007a2c2c3d88b8717b22e14597842b16fa092c5a481d716a219c433686690a32093c5a08b5f02aa03743dd8b4307561eac25088509687018c03480bf017a2dd41a883a68f632c2c031834f083a008c00a8b43171e107c23b8b8104962d3459f806700c62d5c0eb8065166602fc05e80590ce219b43348519049e2d145b1818b01ba0a943d58b79074e0c8411286db0d3e1ecc3da87b10bee35ca3d5c2a50316016419283ab044a1eac6bc4b439616018c1a7841d017e02f40338065084a10845aa8b3116fe13745a886710cd214641278b4316c205543dd8b7b16ba2ddc4294b7b817e02f4031885516ef0eac1a883a716ed2d7606d80590c5634ec3c38d030cc2199424283ab0f5636623ddc7bb0f9a1f2c1d58b598f3634ea5a8c023002a2cfe2928b0d165b38dc32e4b0d82de007c00a831102512c2e034806316d22dbc2128b6c807b04ac286834f00d201940318517007a2da45958b6f0bc72cf40bc8f70807b1434095834f0bc610740348063007a1c544488b0f08422c3201ec5e3015e107406084b700d2019c0318023002a00f45a984211eb22d4201ec5e3015e107406084b7172200f238ac0af16b1025613b86f4807b145c03480630c12180404a803d16fa15945c1403d80d2018c210803d16bd025628b806900c61824300809516ba10845af4095812a0214034806500c601641528b0b007a2df45968b3f170613740aa818b090a1b0c004800f082100f60318095161601a40328421007a2cbc5a0815503161b2c13b824b1691178e057841d018212dc2fa851700d2019c032806300b2008c5c38b3316ae2d140c58891162202140678b91170218243008b6316f62e5c15284850d4a1c542f1859908b2119c5c64b91815e10745acc0c1096e008c00a8f58912302bc00a8d88911b16fc32e48898c620d966d98d4e869f107406080af00d2018c5ca8b71171210945c8834f0cda12da1a7c063172a0d940338b59017a02bc290816f0f7e13b4439834f0391159e30184b68a1b143420e80c1017a223421384290ace22242888581182d159e20e80c1015e019c2b38f68911b030405e806317b63d3a2b3c1d1111e159c2b286490f0e3a44448450d911a030405e806917b633ac28684ce911b0744446888e99e702f4057816f03952f6e0e88bdb111d31d63c487011a9d223620e8023002a22341fc4bd980d2019c63b8cf318e92f5e62a843118a522362c4857d111a2224251862d0c961e3c34285f90b9e2242095c12b00d2018c58e8bd717a72f4c2188bd497af018c034812b163a2f5c0328bb917b2145c5ea817302ae1eda5ecc12b093a107406080af03a2223c25d858111122f645edc4e710d52f660e8888f0c5a19243c787870e621cfc21983e909a612fc6af886a964710a42138bd8825704ac2148bdb018202f458fce690a252c5605e801f03091f0e14a84b68257018c591841d02562c543e18b20962b018c0328b13163e2c545908f7182aa13743df4b1f8a2e158e5908425163d04ae0318b2300ca2c4c0958b151642109426e8b1f0a2e21aa095c06300ca06bc0b940098e4e1c94697869f001204da080c7330f2103fe15280590d3a1a8c79486791af6159c2b180ff0202089430c812b0f0e19243e541fb83ae0a9401a80d502a61ae403783230d161a341838d870cfa07ec7a382269edf0ac46e94f6d849e32623cec22706421e727b5c065182a02f4057814b02a6072c6234f69896a31ea7b3c66f1e053d96380830a9ec700c46c64f6197f2054c61e4f5f996a3d762118caa9eb7107479d4f598b120fe27abc15317752ef6034806517c2053c5de4f558c5619826ccc32505623662286c4c30a193d4e0eb8f289ea3008c00a85bd07f13d3e2888b949e9b0e9c5bc4ec383223b0a1d9c0bf017a0ecc1d34f4b903a20dc0f9889c9e931c041824f478a52152a7a2c1f30aa538de2ab83f8825b16dc22c40119e822da2002c011000a38da095c12d025636127a0c427085a32a279fc06900c62e542138cea9c63173c4334dd185ce37426d3c3cf1c6133ce034806700c610942188b529893369c1824c2b9da2152a5bdc06900c62e5c2b28b868f3b02f40348065182a3394192856519ae1e7467941d19e7e07425a3cbe7169a054c615485b80ce01940318b5717da054c61947c38f8621ac274885a83a33d041b1806716f631f40328c1910d60d947a080bf017a02bc5a381d11892054c1a987b9064a0e9c66c4b7b90d62dec1b2806500d2303c214859510b52dee7a0836310d613741b281571e822d1c1a98069017a019c63c80bf0f720c941d38cd4968f0d9c7a0436580d201940318b95166a13745c4434f80ca018c59a8365069e1efc421815516f60ed45a34f4180c63cfc5b88f3f1e81))) (q (q (ReplayFast.packedGroup 6 0x2d6c0eb82588ac700e408d455780c601a41b58b3b00c601a40328b2f01ee02bc00a8381013a2c3c01c86aa8a33045400a865d0aae3bfa286c06500c6194c28c81730f950ffe30e84d0864f107406080af096e0034031806900ca2cbc0e883271682053408a832700c601a4032841d002a2e1c0b984e70f96161c77f432780c601a40328b2f0a2e2e2426d8b868647188426941d180c601a40328b2f170e136c095c4e703a2223a080c78f0c9d03fe0eb822480db173c2b4403d820210ca010c02116d210bc6544021885210845b3400d807a13fc033806500c6143400683b30ac6008407f848300da2d8c5c78b3316ae037c15284df0f5a092c7888b4d1af6075c1128321064a2de40958b130a3901b607f84ff09b201b207fc06900c613fc0328b87165e136c036c86b0a3a147c329816f10e613b43df4021876613fc0348065004201b42188c0b02ae136c3df816f0a3e21aa036c06917b213fc0328ce5192a303423c82a504962f5c0368cf3188a1ebc3c0406d817a02bc28e851f0ce205bc0e44021876613fc0338065090610a42138c7b182a3264125819709be035c5858c570f5a052c03681d71ed63ca428e83ff0ca603fa006c03d09fe107406080af00ca1ae40108f5b001a10a419187c317750c8e01e800d083a143435c80211eb6108c214832309fe02f4057872d17922f4458588530296054c2f181c9177d0c8e27f80c1015e019c3e18bc4801b00f40108f5b09fe107406080af00d2019c00687c31785003601e80211eb613fc20e80c1015e01a4032800d0f862ee2006c03d0a1a1ae40108f5b09fe107406080af00d200345e38c8f161a214c32e8607096d003601e86b900423d6c27f841d018202bc034800d02ae1f0c5ea400d854a1ae406b803d032e00847ad84ff001a374c190832706461eec26d87bf06ce0d744398d6710511eee20e806917aa334c5868b130cba180c3dd4b13817e02f433883a69617120c02c819709be1eb406b82a50e3e1b0c345800300dd008635c803d083a0304057806900ca008425d8edf161610a45fa84db10d52c2e034806700ca32dc5fc8c6b1992137c2b2858110dd008635c80690a1a10740338063004600540108cb7084632b46f88254804301a401e841d00ce0194031842f085232a45e58bf510a6055c26d87bf04aa05e42ad851b0702008235cc03d083a0304057806900c62c2c5b48b6f09b210845b384b700ce018c5a7806916d2008c00a860107f21ae45b94b0b9eb62c2c396803c8f872c343e1472d89fe1cb4586c659161a1482585c03d083a0304057806900ca018c58e8b131642137c2108b1b096e018c0338b1700d22c7401180150c020fe459286b98af61ae22f1c6710cba0ee4290456380d2158c5918bd28ac701a403185631639143601e850d0bc6093c1d946b98aca21ba2f1c65909fe107406080bf015e182425d85210702348a286c03d083a0304057806900ca018c12783b30a1a2da45958b6f084218145b384bb10a6146c2f1450d8766107406080af00d2019403186090976143465b8bf5085e136c0ab8ca90f7e214c28d81788a1b0ecc20e806500c6108c2148bf9195a137c429851b02f23d843df43b380d22c2c18ac31508520d3e2138cc0862b32dc0fdc431196904ae03280631666137c435403d8256143401e81fb084e10a41d98315049e330218ac41d084610a41a780bf015e0194031801f002a1454429865d062a093c0bc86090d720b8c1c181288d73007c00a8387025114561278cac876700f40fd8429084e04ac286834f0a2a0ecc6608b0d0a490ece095850d007a07ec28a84290846019c03283151722310c6568c0918e6324406a815303161ae41528dd306420ecc66748b583f2151c1fc43158a2e2c346634021802a008418a821c90a307cc1858ed10aa514561a785150e5b107406080af0f8514562148423084e10740118015165a33820fdc12b0a1a00f41a7841d00d2008c00a81fb0a2a10bc2188cdb167e32d228ac069083a008c00a8cb719ca10b459f8cdc83f700f4032806910a23034286812b0a2a145c622815301aa32dc0fd8cdd006e01bc0328069181a145c622818b02a603540338c77017e02f434886cf03760ea41278c950d720eac19083a719a507ee032806910a23034286812b007a145428b8c4500ce31dc65b849d07d2092c2198c550e5a1d54380824f03f63252428c03d083a01a421788510e2a32a242acf59096d214e06080af1ea212da428c03d085e143409585150a2e214442a88530a2e01a403380651882301c63886b9064a0a5419083b3199921563048069191e214e2c48f0a8f7702bc3dd4851815e10743ddc0c1096d1eae45982cd10a514561a7841d018202bc0348ceb197210c46738521161a1f0a1a7c069069e1ed43d587bb0a2a093c64b47bb80d2093c649843119291ed621384290f6214547b68cc08f63331c1278c9a869f19b420e80c1015e019c1a7842708521ec43d984b719e11ece33880bf017a019428c8515188e305435c8321064a0e9c66b47b198fa145463d434f80d2019c3d5834f18f214545ec47ab996e32e4218851519690d3e1a782a50f62035c03487ab049631523d5c15708621eac0ca8dd28f5719a433880bf017a01a43dd83a70f562d641a887ca8f570d443e6434f854a1ec406b86690ce202fc05e8069069e) (ReplayFast.packedGroup 6 0xdfc1b946af8c4a0cfa356c2f306fe0dd2355c1471c1605ea354c0e7013d1a4e13886f68cef125416085ab0bd9001600286768ceb18e431786351605181e2f58aa90b8e2ab22f5c5cf0b922a922f4c3ed1549159e21884a68a371adc09d451983ae0ac41124515898613ea287c541005d0dae315836a8a1b321c644841587aa37b215ec575082907960f282bc880319b444643fd87ae133a1dfc1a9074d0ed62f480c70bd50ece1338298862b14a474785cf1d19074633e86d8826b012c22580808257072c69a81c8823718b42948f070c9501662b28f1e801b03040578065083a00340e88135025610a42138c15096a019409a81d1001a046c0958429084e305402c8c190a2e2f8c0ac831480b30194095842900c6045402c817317c605643db4059883a04ac2148065084e30542118c0910a613fc2f180bd015e07240328067025610a45f684231812109c60a824f17e20a944488b9d019a04542ab8c1308fa022c02c814b1bee1a2c38f81931cd22c545ee412b80ca018c08a8b33084a2cc409583b3166a13647348868876701940318b33022a145c0b98b2702b61eda095c86b09b204aa1b5cd630cc1088627a818482e309643758ec4826b003408d81d1022a019c09a8429084e053c0b8822118f60dac784824f1932035c6fb82a50d16361c1258c571c46075c3ce436b82e2074409a8427085208840338c7b001a053c08d836b19e20ecc2928f6d00ce31ec0a780f701ae37dc152868b0d62361c1258e2b18ae335c71181d7076a1e721d9c1d1084e10a43d987b48443003409a8221029e0c56031811500ca1432110c22102e2145c0068135029e0744211842900ce31cc671851516163242110c00d022a05c428b81d1026a053c07b8557112208840cb848309be0c9c35d87450a0908860e8800d006610a408d806718fa2ed467787b1010a0f4c6fb868b0cea092c62c4171883a030405784b503a204d42138429001a045406080bd10d6137c6788e690a1d04d609a81d109ba1f9209ac00d03a20454032806302e204d40b9822108021efa110c17100c6003408a8065026a05cc3d38b4500ce2d5c08d822106420c945bc818b00ce018c5ab8059049e2d8c15280db01561b3c05f80bd03760ea41d342218f4e062c03180f700b20ff46c980db076504d60b8811b03a200340318221171e11dc1fe8315077e146407b8059026a364c35980010d5114660318221171e003408a80c1017a065c58f8f3e862b018c0e88221171e046c00680f702e211dc18a806716ae02fc05e8321064a3d321fec06700c62d5c15283b2877f018c06f83b3849e2d8a18ac06700c62d5c02c83bd076a2d8c5bc82a501be0c940ca8d930f4e0d343d44221883a030405781d1096a018c28b8b9509be1f920b8c00d022a05c426a41f9822a13520b8c41d001a046c031814d168a008c00a8171077e0ee4596417180c600340a5814d168a02f405781c882370034031811b02e2053c0a88b6e82e307440328063165610a45fc411b8766046c0e8800d022a107406080af00ca018c25a81710a2e2dbc0bb8b7109b21efa0b8c06300ca046c59581d1001a04540b88b3d1ee22dba08dc22101ae033408d88911749046e20e80c1015e046c30484b68237107403481d1084e3d7c11080cd175200340328bf701ee019c6348033048e313c0eb80af004600541fc809d0236151c13786af0daa07e2110c00d006601bc1d9831504420744214806517f20744214806303a2003408a806502ee3ce428b8cc706d7137c3df42218d161ac4346800d00660744214811500ce0194031805902e21e9c1b58c3d17f231ac2ab8771031603dc65f847d07a608821b5c063001a045403281710f4e1a2c358868d03a2109c019806700b230ec5fb8c690ee2062c07b813707fa1004110c2210cf10c9e0cb84df026d0886110871e862b07442118429195907460e8800d00ca01a41b58bf5029e14640318115062a32dc0bb8f390a2e0c9c65c436b83a2107406080af00d2008c00a824f06d6146c64a843110aa324a28dc36b001a0744448851a8aaf39a4688451b8a36053c019841d00d21c545ec8df70d1a19f41258bd70aae2ebc2188bb08aaf075c011801504ee22d228dc0d7006601a420e8065181a10c40ae8c0b00de1a4c37e889117360194034806717d60a9406080af0046005425b83f90bea156c16a827717c90dae28c81d1001a01a41b5855687630b341d8436b883a03040578567049e01a420e806700ca323c3038c0d18ee053c07b8df70d161ac435f8e2b19a63cec28d851706d633ac6148653832605fa303c069083a0304057806700ca05742178c0718e203dc6fb868b0d6212d40348065180e019c6388e2b199a146c28b836b19be309c0c98e248aaf155c218842f19b5155e66e842d19c9146603485191872155c1278c348ac706547b74557801a14640e8806900ca2f8407b8115177a019c6d78c2e8a3301940e8800d02b2018c08a850d82e61eda193c4db0f7d07460348063001a07445c3806300d2045405e801f1cd20c9c0c28b3a864f018c0348065165e054407b86ac83a30034031806900ca2cbc5b48115083a07441938b85170e054426d84e708562e245be850d0a4a14642ab8b7500c601a40328b2f01ee019c5a98e2b0d6635f46ca82b1015e00542b18b0f1b3e02741458b4904de)) (q (ReplayFast.packedGroup 6 0x378e1cd8de29e3f16ec69a4f138b92351a787cad309ce2ac2785c3891d053c1e24e81af0a493c061c68d0694e71e7c3aa8efa946b189426748eb946a23ac0988a729dff14ac77c4ee58c5618c45334edf81ce38a276cc6691df93b2605980b1074d3b161ea84169d6312ac2588eb09d8314ac2ce4ebf94be192272cc3571cb13ad633885c31cbd3ace0988bf89d5f13fc3d94e9f9c860c5a74ac38d0759355e2e48ead1aad3a461f4811a9d1b0a542924b178b8e2c5a740c2cd19c539c605a85128a7f18c4325445d88ba1532287c53f0a1d38962a0802e8f3718ac3cd410182021532624c34b182719bc609472983e61ca22a8c1f3189212fc0f982e7060a1c143ac8dab0aa11d463a88d4b06160c1408a86151c4a134a72bc3e909a9390e0ff820f005d38de68781e91a7d38be1b08e5882031d640804171854605c2716c0df0bee0aa437a43299e520ca2620c631188134363248d0d1d991dd676c877498170e342e48c0a98930b9c6244e2b859a3cd2713cdad1d9938961f48550916b22d4711c52b0b3d2c960f98b2504fd1dfe3bf85fc8e370b3467d871b0759385605a85108e371a1438d4e13818a12d26fec38904ae1aca6bec5c9199d1c8e6be87229bef17245a14df186f23a041ba4deb859a17ea6f3c74d0ee9374e0c78c8e9ba3172431b86609b5f124c22c467b992e3aac780425983b219ec3738258856f077c15b4d9f8b9217e26ccc5351d3d364616686829af33abc3254d73892614426b2c00d0f79358e679837294bf18ac318862d14bd358629d82010abd348e318862f14052a361ba8377012233ca47fc08f01220dda479c8f309d613b454648f391e6139c47f4cf385fe0c0401747ab8f56207215bc2b704d933c61eb845899df17247aa4ce78a5e175c74a8ebe97c312fc30b8be099c73cd43314cdf8f1e128c7644cd1897e133a667cead1a75325e2e785f897c3356c2694b25964a1bc25bbce9307322f824c9c40500d91dbe0f9862b0e511c5630e87148e5334ec340cd0f0f1218547a4445d8c2239c21fec45d07fa130c5bb84fa87fb0ff44d946678ede39a22c7c5bf1c9d161e0f98bd31da23a3a1fec7290cce161c28e84890d02116426183fc8b0f1ca42bf87290b0e163c22889af1372264c4d88c971305150632185410c4d2ebe17c8baf020a0de2666c37906ea0afc13647298e52117622e83d707c6133a64dccfd099d2aee2738aba992f18d429585d7178e10143b587570ad1324e1f48c46992334343244c0f87ae2cd602a83f88e5b130c26783d707f201542684729898613ec3968729098613ec5bb8451137215ec59a89b9178e26c2394c4c309f61ca4396cb77136d1ca63968c91098613ec5bb89af0986133c73483e9022a046c60785810e51303e6078eb28687190c11a83429923130c27d894916ef324422c802d004600745bb4c918cda2eea5dcc11509a51cb62df8bb90e5a26da647c0db1ea531e608a8e688e5b16fc5dc845113721cb42c089b098eb130c02b805309a531ce17c86410c4d1a0e341864a98e30e9c1b9472d8c561cb45e34c59871a3742623ceb51df5310e2eb86330cc1310617387831cad2f0e11a8bc2986b09b41b94baf85f20de45d78184985f1014273864d0f1e1d7c2b44c298a5218b46874c2785ce18ec30c4c198a5e175c58b4c1787123582609c2e10785303e768830a98173cd45a14c0985f2301e321833e97d7030c0e44be583e62e5e5cb8cfe97c3079438a4bdd8c5a192a5edc04f01412f660e2852097af07cc5e9c2e706092f461f18f0e97930df47424bc78a5e175c2ce4bc586fa0be41cc83749787190c38a4bbd801a20fa184ced106112eee244851c8e070e343814a778c5e29da5dcc66d1c9d2ed617c8ea08f4b36443d24baf85f20e941b94b9b9a720dcc0d28184972f0b9c6b24b918c7e15e2555c38515552e36591864c971318542d14b83823a379a5bdc0c5074d2dde04984cf09a20f5c6f54b7586960ce25b0c3851d092d7e0828128957b139c55e4867801a219a5aec00d10c92d6e1c68e2e96ab00344304b5387120caa5a8c6690cb92d0e31b838d0cc52d06596888f911e1e8259fc1a30216061259dcd650c9d1c0e3818d4e966b18ac396c72d0ed52cc63b487770bf12cb631985cf0cc12c966a5830a954f17242eb8aa696473d943c44b1f87122d6258ec66d0a452c6e35581788f371e6c3264b17880a15a21b5c5c906d52c563178a1c95570b6c14f45eb8bd62aaa589cd0311192c3e2e48d72961b1c241834b0b98ea33fa552c7091a9d22d63b287a30cc5224610c855e911f1e2c69d488d8b9e3afa435c19b0191209e006882690d318ac68747e1801a1f8242ace430b411b2e06786ca8acf03642b3406d8c6601b2429c0d91e5520a60428f128f8703546fe47bb832a389a1d9c5bb07651ed601a8ec08efb03743be477380c21dca34cc0310d3108860d3822082cb06740b2435987060d623d9c38d1aa91ec60738d888f5f068470a46b385e61aca3d6c3871dc91ea60d38e2c8de7021404487fd0f9e1bcc3fb445b88b6116426183d709a500162b280048f4f02cc05a826d005a11623cec49b058203223c0c1f304fd1dc63b888170b72206a3b8c5c10b76225a3b7c11506151cb63c5864a8de739140f986f30edd1c5617c833a8dab195c35ccedd099d1ade3a8854c8d67) (ReplayFast.packedGroup 6 0x3f1e05880c5096d043e087814899e312246784fc588a213e27dfc0191f7d3f0602b802f07e21db2372c1d904e21b927dfc02b07f135d604482a304e235d27dec3091e893eee632832519413e7633485249eaf03740db4f4982163d5a785c5b91f393bb602e805f065d3b9e78e82549baf0d84609416982d22eee0818144926314245dd84f88d030df46f186b31bae0f0a307c125063d1176340860f08b91a06340864a8edb015c10e475985e634fa394c2f30c4d1b561bf831c8d8318b42eb866087cb188427d84fd07ca36ba356c50502fe1b043a445518b9e3a3c7da875507121ddc776439589460fb41c9c5f91dce152a13dc97104f61ca41c989b70b2226d432b865b13620e5416385cf06c615444d985b9135e14a42fd87770eaa152c1f486d48aa3195c32d89b1072a0b6c2fa85990b16170a1cac36307860e2444687a30d5a162c4d743938e5226c413d875912e215444da83930b7226cc69d87890f1e1da43428ef308c2325a1c9c729136225c413d87590aa226d42e787ef0fd626bc3b6834b1a0e3d245ee895d072a0e4c7e2476d935e15444da86470ed9154631985bf0b7a16dc49889af136614a42a88f0b0f1234ea394c58112e209ec3ac87289e171d547de8ecc8e5326d42c189b70c563c2c1ab89490afa26bc69d87290f121e3c49887690d0a16ec4d98fb98b92311c7608fb188be17e2785c9b50b061db42be89ae8edb26dc315865b0cae34ec3c38d030eda24c416d85bb07863c2c4d9476d936e18ac3948fba8eb325c40f48559135e1d644d88583136e18ac75b83ed0b0a260a2a8c34b06ae25742a889488eb3196c32b876d136a1d647aac591136d3d26319835706c6252439489b68edb14a431985cf1d1e3ed43aa83891a1e1ddc4db85fb06c61db23acce8f0eb21e3c69d4e3787420f026cdc389043e0cea642c75f0f451fc62518c96807b00f4324478d87063ec2356c5cf0a521d643af86850a9601b42fc841f0b2a260a13dc9711f721e243c787870eaa1a14681827b0b060d8c33589b10b1626bc3568591136a173c4468e8f0bf60e2416383c3070a3efa356cfb90f12162c4d7858313621d540f48e8e84f709ec4d786ad0ecb16244da46ad92e23ee4356858d19be260a356c589136a173c2be89b084f725c44db862b1f721e1c681878f0d0a1e243b48fc1136a1d94498872912920d5c13d8f550cc617ec27f8389058e0f043f887ed0d662f8c69686ad04ae014c0ff81050336388c017818513661324195c45509f109ee4db862b1f8226d44988729129238dc1ab8fb90f0e1c2c681878f0d0a1e2437787550fde1fb42e285c90ba617542e789b3136214f471985af04ae2f8c696826b04d2014c0f4854d0a5a3f1c3328c8507322574195832d032e1e3416785fd01a609ea642c3571a5a17143568247078232146cd85f71e913f1e3f887ed07121ab4082802f1f8711544d04e378c2a0b9471b476592e23f044da89b71f721e1c681878f0d0a1e243aa838505b63f0c3b283b313653f163c38d030f1e1a142fc8f551c9617ea3b2c5c90ec93f0e137862b12e21fbc3f581e90a9a3b3429389b304ce19fc74985c512ba17e47aa86630bf606641c98e4a9f833ee43c487550b2616044c189b11df314a477c4fbf92623ef60f98fbb9a5a25227dccd3b179226da7dbc37d07853ed64468dad1d1d3ece1a28d5c9f630d147104e4b81be11e46ba47658a561d643b28e4b0a992cc6598859c9f5f015c5df4fad8b7e3d9a387c6370e1e35526cdc19b011e03c46cd469b80b61a6a7d5c03301f203540bf8f7d00e13c8e2418f229f5311dc26e8f229f4f11f41e9840a9f4b10ec7004fa3831e1f0a7d0c10b04413e7e07384891b12007422b4f9d8a6e16ba7cdcc6b064a32927ccc53d0cfd3e5e111856a8f3312140eb87989f2b19bc73e4f93825213427c8c5ab08b112e62c984b89f1f0d840bc4eab9d56192a72cc3e9093a113a6cbcd9700e5392e71181e904ae0a62724c3811c911db616383c286471704191855e8cff16ec725451983ae19fc28c43158c660c520a6c14d0ed9364e1c18e5887670e041d94be386fe2f8a0b2c10302c90d56320835490a701746c942b98ce20ae2004c05d00111e662b2879900b11db60c58f72866310b401b80708007054c42984271a5e1db4007800306613b0e0438ec2809301240f04f8d808e0202743c3871d0d3e2e12b82969f1303b403f84b69c9b39343254f87979e2dbc0a78bf89f0b030c06285ee9f07331c26f8cb69f0304f419f4f7f8a76080411782fb03cd3df6360868c9e5713fc29046758cea3caa7bdc2f11d413de61f88f1a995f023c0488378993f327c657865f19612efe0498bbe9eef06b41ba4f75891a1442709c0b11c253d5e0d1814297c70bcc18c41418346042c0a04bbf87ae00ba590cbe3177e3d5c5904f7381ee04da5f1cf73166605645f14f73829a053c5a24f718b36096a7b7c3e308ad3db619f833b0352050a738c0b11ce135ce6b984fc8be70b142f94e618c6e39827b5c14306713da66528cc70cbe33227b2cdaf09f93d863218f510c4d3d7e19f8f5b821e189a7acc2f505ee00ba7a8c2fb1ea13d4e0d581789ea30bf40174f4f891a12d27a6cef5063a0bd40174f49998a197c6514f3f894633d279ccca519160eac61e4f35820e04243134f2b8c5a2b32447c88f1ea9)))) (q (q (ReplayFast.packedGroup 6 0x10845bf4aff95fe2df4217842b17092df666d843116f92bfe57f8cdc8023004465a508f8cd214726c5c3d51b15419609890649a670684699508d8cd21952845c7550a4e152a6fac10f06aa37d40a1410f821e382c268508987de133a756cead0c95416e2e78d069ec733c428f4eb38b9e18cc3ba4cf19cfe33c47284d8d89d63aca67cc5bf1a692c263968e50960b14a42b44affa0b6339257dcfd7096e147211cc23919f20dca208c41115fe175c58244118b92173c57d422396062c242e38b068277021402d80cd1ec5003e066803100de1a2c3588721010a016c0cb8483064e137c6c6800f0276088c20846df8db21a5c36f422b890a15941155087831e06343cd4c858a522cb4642806ca10b16cc2d69083858217c2840c6711cbd1dd63ba85f88727173c1c94db9811236e283fc26b03cd41f66168be902a62d3a161c25504730b0c11c507b834a0e9a83cc66b07060d6c18b861f0ca92c4e5898752a07716e481d50018a521e7c3d087550eae4002755c62d1d5617e283bc75700d941d60f98ffd8eaa1c047fe854ca0e711447284e039bf6380a838c2df079541be0a981551621000e23b80029ff7062c0db4fab82b23eaa6e8c3e108252fae0598bea813f038c04f4a7394e63742711c5c91c4538d624184d9081638967fd84ee9bcb108c71a8fa69adb07046b64b9b8702099c8048b9a8be737942f983728a730bc47bd8e24842f14e410b90569e9b0e1c10b8f4ca0db01343d8506b820a066c0c2506987c2105a103c4cb0992081a833c66d1cf93ece2d984951e2932466488552853b16ec13383810539354e5e98d5316850d261c1878d00a63eca090c2f10692048418d4ab98c5e18ac55c50658c9e058434387909c430e1c1048e209ad70e0c178878d068a35ac1e15063805600740944f878cae196c1e14bb797ee2f340a78b6c96333e1c58c8bb702ba2caa58cc15702a22c6282fc2f920bd34ce6998510a0c31874312833ca0bf2cfc19e83390c3a09041e0819b20bb061408284d0a0b72e042168b86a0b314f429b8596872714a41c94b3d9e7a2cf282bc5c10abd41562e28f0aa0a70fc426746f581b61bd26aac32d09b63552828c1ad0a21413e2dd82670b6541360938c750da9085610a81270639412e311861b0675412623c81990e3d411e08281848017036c005451981ee0c9428c4e1f81ba387a822c3831f65410e1da85f1092a16ca36ac2f30da941061ea8412a07f10746944bdf806e10b45ef503d888234a280fc26f05a935fe2138bde845308a401a8d7e80170aa434f400988ee062c0aa842509ba0024005901e80130554212818b09ba002281dc5370abd40e60c681b4857b0f5415e5037892613d422b4225864a089268fc18f1a3d40d606a903382be01c27b8c2af1ee10026004840aa0630074040502f883e38323a1c6bb0e8613ba207c4df081d40b60d481488c1703bc3054f5b821a3d6a6bfcd7f00e5347e23c8d1ea0570634153871ea0530224156869e84370f8410d5027888237b2752c3d91d4933860d5814297bf0364039476381be0acc213800484e309c43b14b8f8c0212da1f2c53d07c915c62b98570857b10f415e4b81971e2e042138ce0971f107c2118b8e853316fc16e8298967b30f459e815717bd34e61c08d38a04b0f7c26750238316137409d502188ee1094253485381ee214a809c0892025372e06c8431094e372c038501f8d86002480ec00f081534e669c81a506e5406e0de8520972314f45c8501981da3e321bdc0930122023c1bd862509f921e67658878a02f18942684f339e661eca80ac08d0122195c32c829ca0270ab44294f6786fa32ba708ce110b613b5617c8cae8b7b16f47b34e6d817602e404980911da9009e013801707f1194e07e86529c830e1472043778122023c1c083769bbb0244047837d06ed1dce048808f06fe39b2329c7731bba194a808c5bf1ce52c3677d8c470eba1844586500f8c5e40366488efaa0170e0454682631ac52a3601781831519402629b802b04ce0c0433f8e051a7212540c18456a00f02440498e04912317041fb8890a00b099c1c083b3053a03946c44299870e082414c500381d23ae2800ce8f0ad607a410f8254827303dc09c422983ae08a27ffc6311b662f4a58fcb1f078d3ff630a83049ff71c843a0407580ea377e6ef8fa69ff3039c7fbc489096d3fd61338e9284f709ec4dc4ff3854a089a7f8c23904a90cc606c83309c5f071471744af8c6239320e1c4af03861492713ce271d053fbe2dd853d0b5d35e629785c71af137560cd8dd498270d5c6094fb18b8e3ec47794f5f86760cfc0d48f5f0285314e0f9845c96972d2c2148c529b93006c6e44d8181ae36027bbc1a71eed3fb617483069fd70eac15387949707130c17c818317053fa602a84ce9fcf17242cf45ef893617ba7f2c105021213ea710c3471c413f8e7da89229fc31c542674005890a00127efc0cd00e53f7624584189fb7185c2714f339e663bc27ebc51d01e214822feceab0bf917be16285ee8df71b3c37d4f3d9e7a057c0a98bf896532ca40af815317e12ca67eb8b289fb312341be86049faf05545b14fd58ce23c0a7e9c02902510dbe1b784fc9fa300c404b413781fa04da7e7c6710b723c0a7e6c37d078936866d082d28c0b181407984b69f9713742774415887610527e4c03100e1) (q (ReplayFast.packedGroup 6 0x1e243aa824f0efe02f4006806900ce018c3e08d6510ba13ac7668c470f72172c66c83cf081a1e643958b5718f61a545ef47b98c961e3c34287b90bf11f060348063089e0fa4623858511291ee632587890ed2003442e852b2132311a3d5c77f001a16042c9885e8eff1f043dc80bd02ee1f74034806500c61f843e987cb113a164c127852911661f3440e87ab0efd1f363dc87d30fc2164c45981770496093c3e0889d0f9a0ecc45647d38b2a1f823bfc75116521dfc38b849d0eaa395422747cd80d2018c2e390a10eee17e424e844f07d2118473a47c18f7216342c58b5c8f731f842c687b90f9a02fc3e047518fba019403182cd16520ec205fc561018202fc44f85f10b9e1d4443647cd8f7200342c9858910b91f0600688630b1a22623dcc7b917ba1e243aa8529001a152c1f487cd0b261f023e6ce7f11011f0673f88588f731f745ee878f0d0a1e243aa85290a8e191c2b0806900c617d4747854b03d20fa43e082c7059a165c3dc844e8f832f743c786850c5a00342fd87191c611ee624e8eab192e171c40f83b3115d02f60bb835101791d460348065111e306c26c84db182105ce3168750817b05dc00680bd02e60d9c43247a59b7a353a3a8c5c71d5905ce0bb800d017a20fc1ae882705ce18c46b381151cd221620b7ccd5180902f605e87d702ee0d741b3806500c605cc08a88030c62192c3c487011a9e1f4a05ec5930fae05dc0d7816f1cd2134473384d507d2189405e801f030a05dc1b38585110a18c43ee84af0c960e243c9871d0ff21d4408d88988ea31f741d8811b1e4a205238cc06900c6046c72c85fc82ef2ef40bb87191cfe1f0238cc861177a05dc3e587e107d20fcc3e2811b0f8e2ef40bb87bf00ce01943e6886718121ee20bbc1770fc91abe422811b108d074e08d882e82ef1abc031806502f206bc0bb87dd03a6019c092883910ce208c19c838905a51abe0e9862f00c601943f08179035e05dc08a806900ce1abc19c87510f4a1c647c147a580d201945fa8bf909b22fea3a8c62f00d2018c3d7844f07d20fcc6b3864b0c2a0b9c3c48f0510891c663ee81af0e32019c5de806900c6137426d8b6918ca32e43d78cb501b2158a38cc06900ca394c8558bf28d5f1f741c48e4c83a72184032806302ee05e409281af03a621cc43087e10fba22dc433884b106e019c03283390d5e30241c484cf114e0ebc1f987a50e32227445987510cda163c7a548678fba02fc05e8321071a0e9c4334c019f362fe25dec14b017a02bc0e4806500c62cf25c8c4eb10ad219e0328c0117e6137465248619e6e16442c58bbd0b2a1f7403188670c6e0034431885d10c22d0c3d186850bf60b1c2c1900110bd218603480670b8a173c2e4885f17222182600c06900ce019460048678b2a219a5dec595177930067dd8c00983701a40328ced09be306a85bccd5180542d631284cb216709ac1bc4be592ae2f944a1411189860442421c62f0c62210a0bbc06300ca05da1acc125202e0d62858c4ff09c912862e584a10bf142be2e390990bf12e9679a84cd03c121ae047886a81a7034c5d480df1749034e06880d3191113c627884931edd342e0478d0b1ef6411a809c0f7202533961c0837299b333942fb8c94824718bc0914cd599aa137c26d8cd299ab335426e8cd897df2fcc1d58beea15b13645fa4f7b8c4e132e26584c9005d0f8e1f18f7aa157137465050a9833e073a853c47b0bee129a809c195202542963678b84a14714940d0851c8dcb18b42e38bdd1af230a4756878f0dca1a1406f85f8a1431d543b48efb08ca3bca6bcc62d1af1427e82784950cfd241627684e712094256258860c9efb05f47be90949f2316ec2a282650b5d146e24a8f908227060c2658112844b0654192851b04491e76048879c9b1f021c6c7509d89b604da523c0cd000928ee51d8a51080a291a84dc0b1018a12ea84cc45f0b39341667f8d0516850ff61fe8e50a12f150c22a85b48b4f18842d384fca12b00cc06a815900dd05460a88cc0a1270224151869e8dc323cc54f4411999231446608cb70dc231aa111c41104451e963d2888ca1230e4c24e84250a3e13fc642502f89b2136c600445ba0c6116a2bccdd10af140b626381289d5f0d4c4ad4dc1892a115a381c7031a9e06bc37f85211a063aba37dc08d052d0b4e1d78dc11a7506ee06d82d30df606ea7ebcfd703921482795c1af1e55394e1d787170e321c043c58e52855b0ac41568c5aa047043481641238c6218ac526411d823a048c0174b8583122e127d5c1891f5535b61b08d6c844b0ac4112440f8906103a004c0dd001140860aa90229bb312246ec501f81ba408270ec1a11c392f663388bd89fbf11dc8174215870e08527e4c0cd1f913f460188fde9e47136479146758c8e19d2024c063009138b623d8e2c9b9b18bc61746758c5619d22a0c2fb0a8133760718e3899b710ec6e641e180a607825c2c0cf036d064609480551cfd04de0c88136970309cc7e84b7f80ba065435146e196fe1b845d54b7f83ae01646c3868b007635fc5b786df04a2322a370c1d700b21b6c37c82b303d2087c3708c8b04aa037c2fb901f01312df602883d707f11b862b28f211b0e1a2c37080071afe2df2370c5651e421b84395876716fb09445b7409581a20252115c2b304551abe30e86ae95ff2bfc5c08429084a) (ReplayFast.packedGroup 6 0x4720e7c0b5018a073a5c8c2dd07652d761be839918912d560b2833896532a8c0944b2186660cfa58ec0b11c292c662618626962f1abc3f04afb808e134a1d1c3a3074a0322199c2f10666050c08183189167049c4594aaf823a1342551cfe909a12a5626884cf20c62cd2547c4ed15292a3627f9072948f06b406448238e32208c064490f82ca134245bcabf09d6243a459c11f005d22be338834d038a22a2456c1c706960b7c1e048a987323f32453c5250a42142c38c45398c8608d41a888a5024214e21f2ce69032204141f28f34914b0bf47c048a387320d2c5e14121841e048244cc95712d60a561bf87b31de213fc0d782951639217644c898f10ba26144a1876f1255227e0e39070913b1e1c68187890ed2388c6fe8e829133263c4c2862b10ce1dcc1798d3f041e07fc0f486af112b36ac75b488588aa413a42ec98b131e21743c786850f121da44c28867112a22144c448958b7634d44c148858c563ee2440c45f1d8121ce769861890e3170c7ea486f86c2217a436c2f306ae3a1a435c3610571219e4b58957131e262c69d87930e3a0e3468385c50b9e172474a82cd1256261c7cc898890cb0e0c60940c1838a0302431c4550b59218634185d31ba5217e3388eda90bb192c69d86311489216e1668e9488b7116c6d748599cd239fc7df819090af1abc268484b9fca0642423c19d028d211605a80c50391210e55188f509d62a3a41fc3e910732f8462043439e920d0a41bcb29186d20be1188f26905b015c1fc471b94da1c6c5574827985228522bcc6210c4a15e23ebc2df0fad208e0e38524800b001485a481f800a2e9240ec0051e311e76002879c903300144354815800a342a265c0050995078600281e0823b001408e480d800a380a401c0051e99081e0028206842f001410b450f800a143a29cc0050a711fe60028d9c8feb001475247ed800a3eba3f2c00520151f860028f608fbb001454647d7800a37823e9c0051f811f360028c9a8f9700146b14681800a1a023e4c005177d1f1e0028de28f8b00147ac47c1800a3ac23dfc0051ea11ef60028e428f73001467947b7800a3af23ccc0051d4d0ae600282b88f0b001471e477f800a349a064c00501911c660028d08805f001401746af800a33f219ecf49067917f61de867e809f0284777804f207512e63bb8dea86570014265832b005d10364a181f313090f1618082f302510ef60028dfa8723001474f4229800a07fc72185431ef5058612b905481830d841e040bf824a39a2031c5bb0cb9008e66f8648803f040c0a140159eb6050a002c023000a018c83c8063000a0d8c3f680bf0c3a005400f82291f2502fe0318ec70009008e002806306c6018c2ca800500c619ac32a861d099e156c011801507f101a62978b1680c702fc3db880300d2005400f80bf00c604a43f284eb0181018e002835700c6019e1798e5c80c700140348063048e1e32032c2b3148d018e40180bf000a0d5c03482e1058e210c031878500ca1f243f6840d0f8a1c642c287c680cb02fc3c2884300d2001417082c709d61fb4438840d10da1c642c2886e80c7210c32687910d0e1f5c05f87b7022a00141ab806900ca018c59e800500ce06bc1db8f9b02c1074e275906481830014032806316320ef459040bf87221fb2057c671038a0f12034c0bf00d2007c00a80af02521f8422384d4815f01a406080af0bfa1dfc11484b91e7502fe03487ed000a0e0c1ab86710796145c14a80c115f600141ab806300ce09540f482110f3216140e986af0c9501a605f88030fc20014033806306ae163412a81d303d201a2357c7890eaa1aba034c06900c6113c1f48eb70fe9074e3148f2d03a51abe3fa8e8f0ff1074e318862d0b0a211a05fc8030fc202fc0348063089e0fa42c6858503a620b205fc8030fc202fc002806700ca018c357834b16ea09542c983890b1a16140f4845d1132227c82d88948d5f01a4031844f07d216342c286ae817f200c3f0858d00c601a42c28593089e0fa4318864b0f121c043aa87bd0f7202fa3dec0bf1df61ef42dd8f4711451ef60028d350fd902fe44c80bf11291ee65eb811b10311eae65b8c6b0aca33222fec5fd0fd91e662c9858d0b0a227445388b3000a0e0c1ab87ed00ce018c12a81e9000a19c42a888b68f0b1e1427684e70f7d1e165c887bc8eff001400f80151d9d0036006831c8ea3405c18e45fd9e120012206c229000a19c400f80151cce0fcc0948e5f099e18942ac8d3c872300140328063038a3e3a114c00500ca018c0e2817882ef171c6f540bd88ee102a006c62509a5001600680c1015e1dfc3d58799000a217c3a884b7081900163ee8177001a1dfc3d58799017a02bc2ca824b0b0a1f1c3fd88a7081a1274437862f1a0213ac2fe878f0f0e0b2c16886851a0617e400287b91c3a216c4548b590ba61ecc1c88784800b01a40328063000a2e1c26f8b32800b01a40338065000a31dc6068c55026208a2002c06700ca001426f8bec8f7301a40338063172a31f40028cea8f33218c2c288a48ea3160c2c28864881b00343bf8751081a21bc2c288568ea315f42c6885e881b10340bb862f0c961e4c38e824f0efe02f43cc85850f8e1d440bb824f0efe092c2c288190766228a3ccc1770c5e192c3c9871d049e02f40068d6516aa092c3a883b3101910360bb862f0c96))) (q (q (ReplayFast.packedGroup 6 0xfa44ae859f99a23102200cc4902e50a664a684a1137507b64af81ed12ad085e0b98401070e04bc52f829904ae085c4d886490f121da4297859f0bae26e2200c5bf070e398a10bc401136505ce323821706d22394106812f14be19243c7875f0d66177c4b0817312c9177e32487870e161eb43ee82e71dda09bc4bc87ff0bbe27523eec26f106a284441985df14551eb610686490f0e340c3c7875f02e61fec507832f972e2c2c4cb832f118d05ce2978d790b8e05cc12b856b058e0a5c10f8ee68d67297c324894f12c62c2c08a8999138a0c8c1f489cd0f1e1cc479f8988842f23940978647041a1eb4322800d07e20fdc2aa87dd0f8a1aca006c3871dea085c093800c91cb191c097859690732e5c1f48549107122de8128416913b19b484a489981be429a438c0cd1701183e06e860e800703540014335866a408a42dc6351aa920fe7d985ae8a33017c28c480380b6365a340c7730d011ab60c986ac8fcb00dc6f247dd8f5a200a3e5c0db20551bce0c78e1e86f70dec3ee46398b764012307c18f0371085e3d6821686ef0ddc3f245dd91fe1f2a034c63900d10cbe01f870b05ce3bb4197412f8b0a15f40974329894633ea097c329025e1584307864f0f121d542ee89571dfe257a2eec4a1172e2c2c318864f0bba1e1a307c1210652348c32487890eaa252c77f89428bbb00fc38582e71dda23144ca86f3065d128632787890e021d54295883f1df50cce4a089511b5e2552194c12f0242253c2be893718a626f2097c12f0c9e1e243aa857d0652135473483e910b50ca6090811512922c2c4ae412f9892219c624857d0242048c2ee812f09aa0fa46238332825f04842be8c490bba191c32787930e3a1e3c34287890ed21c043aa812306d235945fc805d04de04541948d6916163fb430a8eff14b628c446d8a4914ae35240978fe71aae12840b84329989215f40908eff065117764a7836b07db045473489a686d72c2c4b14333937e270c4af8daf12e50ca65128a05144636bc50642f787022272130cbbb028a0bdc72e41e789da0ca2090c12103ce0d741c382090c1d079e090857d0b0238842c2885d041234b4121824f04a61b5443682f30ee60e1c13783030ac23bd4093882f0a1e2eec31381e70c5215dc45988710666192c12b82610f121e1c3aa87691a06177444c8d8d07da0fa458481d109fe22dc1b5900d137d22de47587b312c50fb642e83e708a20fb42d08e3f137d0fb64648977133226f44b1813107da0e345ff489d9a7231c244ccdc307da268a438c86d05e638841c383731dc63b246c4485b95b23bec56b41d198062f9c5f88bed16660a9c0eb87b503a2089a090c57d02411ace26686268637189426384c50f7a0c6a090c5810241186630c84ce852b048c19986490f121d543c38d030f261c7429c85dd052a25ca2eec9c31dfe274229cc899131d0cce19984ed09ce2302199c6471302210c4c48c931cfd0ca627388e483db25644b183ed201d025604280948243354419981211a160484772864b0f121da46ce85610a7226fc4b2864b0f261c743c3870b133627344bc8939119627540988d0d1a0a2d6c1c68e9503da177484381b3065114e6772864b0f0e340c45b8d09135225e44ea838d0f660b4c27f81af1ec50c4e0ff820f0626215a090c6b310b60d1c696877306fe0d1c6ae81ff05e2190c11a88a5024214e428788151999216e359833385e2190c1a3823506760cfc0d4837f06651ace6a8858510ba216c4818dfd10e2048c32486b312c61e3c34285c9113a28c46f589dc8d67048c35986490f261c743c7868512ee378467d89368d6719243c38d030f121da45878daf113a0e243598257151a29e26fec85d1206274409189c31a7f0fb480649038246139c27689071202240c44e8d3a90b7161447982f30ee6048c32487890eaa216c1c88d3f099e07a41f48553135d216e32487930e3a26e44ae89711b5e216a6fdc20f00aa0c7a6f1c8b30f7a0c7a6f0ce950bee34126e9c1311fb61af21c8c3570706189426384c50721216e4b1893712ee216c4e84dc393463bec4d34d8d86e20e9c7bb85148c330fd41f788b310ad14ce6b28d8c83cf08c40f3432f822e1c2c09886bd065e075c15882270db219e429984c10c3136be2e48d04941f253c5078df7145136764558e45113535960a28bbb098e13426b1c86d0b85079e13181e6905f20bc3574d278ce2370a685c5c31faa26d2684ca4b09d6237a437c38505b621ba680c62f0c622922417c263105d33fe3578cea99fb133c81684d499e70fd402984d499df1abc6758129005e0fbc40e4ceb89a2422408e4c29830213f2180cc2912b9044e180811299bf0fd41f787c48a1706fc2854cd985e60dfc6968cd520f6350a66ac2f306fe34b47238372993713fc5844c3787e200ba546ccef151a1682594c4c3186e2ca47344c7d87e20bd44594c498cda163a61bc18308b530a65cb894888b7130c28a84fd0a12116a60dc4ff07f91e6e31586628bbf0e3468285df0f351bd61be8e2e8bbf177c67f87930e3a34142438b5b1d2a063c37a4c138f7a1b52608c10319c13026422851e8a470fc42914ab79cfe2ada602c5c11a692fce1098201005d2f7e3578aae977f2f1c27f8fc48a4714d41fb8b168a17142c2914909967a24225dec13f074a0ce25d2c34d074204fc19c4b958a76) (ReplayFast.packedGroup 6 0xfb46a741739982182464540fb9c8a3b0471f82af04b1004e177817301f6004c0f8894509ce250a0f8c3f31cfe251a0f6c4470a3903ee0b980fb066505ce0098631042e192c3c487011a9e045473484d11cce13541fb8589135226047ff81e905ce18c432587870e161e3c34284a30fd233ec0f6892e81f71624009c1b30086085c07d86310c961e243b487550f0e052c6238e4500260bb41f482e5099e135473f84c502e62544318864b0f261c743c78685124a1f441d88deb059a07c467d41b3929618c432587890e02353c08a836882e70e0465781b3023904ce1c58133065903ee318864b0f121c04021832f01f618c432587890eaa052c623801307d239fc2c98a1309ce05ca197c6310c961e24380832f01f70da408a80fa86d339a44d1432f8c62192c3c48755201a12841f48e7f0b263bfc50942998b923b8210bc2170b1a0a642be86310c961e3c4b5875f12da25e4034897485df354402142998b12085e10b8043024a1354318829885db14ac439854a842f18c410b811509aa0a661f48c4712e5085e318864b0f121c046a7894083a70e241bb41b385fe098c1bc8d39208d045e2618f650a29010e08b88c9008613ac4cc81178366010c10b81d311ae139c46a83f3022d085e0e981b311ae18bc46d8c4707d2045a0e9c043036613ac4ac41b3808606cc10b81ef07e6074a14ac8f109ce23f210bc1b30c62231462383e903a739fc46141b3808613ac276897f008613ac0e983f30365074e02184eb132a010c318864b0f1213ac0e940138c62192c3c487011a9e3ffc3c3870b05ce3bb400941ef9182139c45f40fb9a9e252a009c03f0c961e243b4852b1c8a311c0f7878301f60f44009804083db1abc31281ed04c6087c5a98ce483e30eb406e85cd0b960e2c6c1412f854e392a08bce7f11b1010e08b858d0086258c021895f008604bc52f86490f121d5477d81b187d239fc4ad41638b8e3bcc23085f88087045c2c68117042e06c402189730dca164c4bc404382c604bc08b82170362297c0f880430c921e3c342893302ee164c4df404394be19243c487551df60fa476680430ed239143c7875f05de0bb420e87910d0e135473f8115065e230a0f8c9950c921e240e9c7551df60fa40d9ce7f132106c64bb811702c626644648d65026214cc2c9824f139a2fc4166893682c706c4323812f022e085c14c816306d2265429988c48363191c0978117042e0a640b1836914be19243c487010eaa3bec41c81b10a6622e20d8c12f14be19243c487551df60fa429781170f1e1a143b485930b3e42bc50d416382c607c44b9416384120e1c52f86490f1e1d7c176829505de07c44628ef5028a19243c88687026210743a88be7022a074c0b181b1036600d43fb869a83e3297c0f8432f8262074c0b181b103661a6a177c52f0bb210242b441f18c921e243aa8efb07d2133c26a8625024e07c214aca5f0c920a543c442ed8a5e176c7cb429584120e1c3aa8751132a049c14a8efa85330a644cc864706d214cc4644299937a085c10483870ea2049c08d829587d2133c31281f183e23a1a10bc117025e297c4e28975132e26ec32487890eaa3b342958efb00860fa43fd841d0c921e2426784d5097e04543c182ef05da231c32487910d0e1e1c39f813103a6138c0b181b3079e200a0f8c4cf04121dcc12181ed8d5e098c79341739dfe286208bc12f14be19243c7875f02e607b408b8927127e258c4ab829518a616244af411783da05cc0978a5f0c921e1c39f870b042e0cbc297829912d62504494896d0fbe22f43ed8b9716160b9c61381f103d6101461784c10262045c35e867909ca175c2ec87490332141a14cc12f14be19243c3817303da085c197878f0532116c2c489830d6626d222dc12f14be19243c381ed0e16116c4a1897f117e04c4730898e865f1fec197894c88b70a640978a5f0c921e1c32381ed06d2085c0b9878f0f1216243428701080214bc35988cb133625444d48131080a309c22d8be11d323b145fa44018fba24d214cc12f14be19243c381ed042e05cc14c8401130a2f9449544018c921e243c786b3080219243c3873f0f121d5477f88c5132a268c098840521620ff2200c9bf127241d44a84217842e26220f6c1ed025e25644b0896312ae14bc6e685d712d107b6200898312e210042ef81ed02e604bc52f86490f1e20cc35987648803177c0978a5f0c921e1c68187890ed214e420045df8f5a262229cc7ad025e297c2ef897512da14bc29c45df82e607b43d6812f14be192441985df0cda0dfc76b45df8c92177c3c748338f1e1a1449a85890fbb0ca44e347ad825e297c3248787042f1cfc3858977119227144cc84051ba60e344e841ed83da26cc0978a5f0c921e1c68187890ed2085c200c98f06fe0bcc6738986842f07b44d9812f14be34fc4d741ed842e07b214ac96512b201a44b0421782e604bc10b8295080114e661785d712f90a5652f86490f261c743c38d030f121eb429c86490f121d5477c82948f5b1d544c38eff1375100642e840112e625d437289788803297c324878f0802177e2ef86b38d0a1d7c2e380691bd624b22efc6490f0e340c3c4876906fe0bcc67389d48803271c6d789ca842f04bc52f86490f121d544c489c51df226f20b9c1730b1204bc52f86490f121d5410b8401136626bc4a4852b1df6)) (q (ReplayFast.packedGroup 6 0x195430e82f304722f8c14d8d2d03d21dcc45984cf079a0fa41ea8eef045622fc196884517d61c4c2f881fa865b19a432a86290a423e7427f848d093a12dc76485eb065a23142a985db09ca0c947dd8429169d13962728b2a8bb71d4c3aa8d030eee199447788d119f62482196c8df11ba236c19688e284572cf44228beb0e2617c485183a703f601945a78b6516e62da45958325045507ee0fd859b06b633245b78cc10ec632da187c2f31d0e0b8c007830f0cda39f466c8beb1d190c3e5f1811f0ee634b40ff82f305c6083c35784cf0fea18a418783e9053608440f48e87001e176c303884517d61c4c66c823d0b2e15cc719865721460e9c46681ef1922300446d46078c520fa43038fc70b962c242848605096e3b2446681ef19223ce447346078a3e149427f86570b2e15cc71980130bbf247448f891711c229cc49145db9a5a083c3b981ff0d5e2f8c459821105e63a1c007811f05c6133c3fa83d5061e0fa414d8b3d108a2fac66c87130bb6219c4c645db967a2fac690862903d208f42cb85731c66195c85183a70bb607ec1ad8c0113c228e41668a648bb713b46488c0112bd15464338a6d14860e34559451599ae2de42138cd285c71dcc2a882e3001e0bcc6968be319b2084408f80c3018e172c2888b088a1b004c4db42e38aa20b8c2db8e731a5a083c0ff84bf0a861abc17986270b021912171cd2d03fe083c25f854300561abc00782f30c4e0b8c28a80b1163a0cac2e542e38056051435781cd0bb61154614832b163a14447ba8497018e0e9c1718b3d0bbe18fc11c850d0bd73ce460088d28bbf07342308f3912e1176e0e6802b028a24222e5c1851be10a6e0a0829b06e916d61718ff086af2be42e48af080cf0f0c11d8338801f0d5c00780668b4b425c704832a87232d541e043839ae613ea007c7730eb207fc1ab800f07060e4408f90891bc5158e4d989b5136e355c4dc4551841234b229ccbf719460c94634450d83f6260a06bc0d7176510266468bf118be20dc2b143db891a12da1e8cf1521090e1e60a8ea916650d6e5b18c99084e3252199cb9d20de2e7a007c357001d0c7e7908227054a327218ec625098a22cc18e400f801e0c661268d2c801f0e0c18f8f95001d0c3e6fd809307ae12fa130cbc50732009e7a48338801f34b43b9839109a20e0c29c8dfb04120c7c013835904220f6c3b980a103fe12fc1ea83d70722165c1308247047a416418785711c6616d432b8f8706e20f2c0cf84fd063210243cc8473001e260218cc3871305009e83c83830a7237ec2c5831f1f7e009c1c88dc90f92160c762866b06b207a4104823d048e0ccc050835b0786098432a861f06323a141e884090f8e11cc498906b06f2169400785eb0a1a01945a7855102622a2a2a8cb2f0bbe2cda286c8f911ee23d42a888fa801f003c1a740d78862109c5d8400f893a34940078b71169e2ce45b48b731656176c5b5400f801e0fb406b815709cb10a45fa40d7998e2fe465b8cc9197e176c612400f801e10a42868c651972307c5fa82a501ae136c761400f801e31aa1e8cd3316122a5c1c3c4b3069f07ec1a7433386b20e1a18fc38310da0ccc33884e50f1a34f418f877305ea42041e88c7d0b96170a1e8c3d109cb0e0c30384e50ee6083c0ff8391097e14e42c8858109a20c3c32283d88bb317645a744e58c0e0ccc338886d0706194c76b8dc909ca3a4a329c3330ce2133c30e83991ad5181e29c83330c0e1574840460790da3ad41994539899e1dcc1c844e584da02cc06180c70d010f6e2cb823d0a710cce696838303fe083c1998d9306b221940cf81cb015a12fc30383db072213942c086530c8a1ca2329c33310ca21b46a08e928c0f0ccc6c9835910ca067c0e580ad0722133a272c5910667139419982110b2d17ae51f8a45147a154452044e58242160c4db446189ca1b821bbc46106ed12fe3e284be89cb23cc27245df8aca2a62032c3ed0bbe055c5fa8b9900ca2ff22efcbab196e019466443ed98d6055c5f4402180420fb22edc5650ca50d3e65b834f16dd1766632842718d1173682185ae8b6316bc2d8809307790d6e1c1835b0cd60f2a2e5c2e10b020b0a2cfcb4d18ae109c62a400f97f232dc0078baa84eb312c5d0827518b5003e0078cc68b372d5c63b842718f50ade6538bfb064a31b2141c283056d14e61c182f10c860cec1d082f10c862c821f0c57707c234ac6e844618c0e1182161c2c3078514ce24685208a2b3ae40408127063d1026338889e802300442048f5d16d9139648884e91581138e6628cbd0b3632020fdc1fb16da10945b441fb885207ea260c1d70dbe3fca25fc8b306310fb61f68cac894318d460c4461954e2ac222dc4b31981108e2e386d688133d0420f8b6687db2dbc2118cb687a328d469e43878c820bc43c6866b06b60e0c6b583a1047a2c821bbc5eb15590cce1ad866b0caa187483c84cf1cbe156c6b1432f93022ae44d6899118322692196d09108563d0a177c8d109d627ca157c4ed09ce240212ccecb10f906c6261811707ae13f2009c0130362258a10bce7f022a0fa47378d66836306c4009895b1cfe0fcc4b4812312ae192c3c78685042e0a644b242178b1206c60d8801312bd07c62e48b308363004c09181b1188d010e0f4845c802707c40098043017e269a0f8c6310c961e243808013129e) (ReplayFast.packedGroup 6 0x4946ae831b0cb6383a080c00d0142003c1bf8d2d17c607a40808baf04ae19d432487890dde26a44b78279125d04060508d2d03d20034178800f020219d41bf86490f121e3c3c387690d0a340c113822d04522a0a06bc2f106fe34b40ff80d719aa08cc7b5422d9376339c4de422995de2bdc4fd817715e5089e32487890eaa343474789c4820302845f187731a5a07fc459820f0d5e047c0f4800d077a089c19584550c5213fc32487871a0604044e189bb165a26fa080c6490f0e1cfc3c4875509fe04042a98e8f0c260fa41f383fb09c22ada113c2f10ee608a2104c62b1b21054e10f85290ad5050624d90848227173c6f540a1868e003608982090daa0dfc00685bf05ba0a7c02681410142054c6c48f171139054e089800f0282004c11341138142003c089822d05e60dfc2f980c502a6125424d8029046108b608985c506fe003400785b71cc608b417a8d07137108b600685b706fe398c113c0b706be26da089c00f016e0d741bf82f3001a164c2c4824b022608b43368e630c0614948518beb1be2044411384cf1b9209b2116c0b706be003c006824b0226143210acccd01ae411a089c37f20ce16dc08941d186f2085482341138daa0dfc3b98ef5024e16c41de826b0b5a3f0c45940d7818609b410a40a18b02003605b835f001e035c00989d3001a035c0078013016e0d7c4eb400d8142163408980a104220dfc00780d7002602dc1af81d1044600341f88ef5062608e41168013139108e61318242801b035c0078013016e0d7c0e8822302260284108800d139208b6116838d12cd08b6319888d0eea1e8c3428deb094627ba0e8c57d0141044e00780d7016e0d7c0e840d7801e02842ed82110daa0dfc29b82f3045a0154803811f186d028600780b706be028411c811301ae090c13182090daa1dcc359424384121b54179800f05ee02cc16b8df9052d035e00989d301ae004c1218b07160627fc544817721421dda121c01303a227244e78967127637dc25e817683a3004c4bd414185e6003c104826707660b5c17b4113801e02dc3b9823901420d7c08982430daa07fc10783168227003c05b835d06fe0bcc0a0877303a21b54735811307de1ef20e8c4c3209a0bcc3b980b706be047c1de81d0845b41fc135822d044d090e179837f0ee6047c09385cb077a085413586af03a319143134141828237c40d4837481af004c06b81d115ea27e452c8af9150238ac5a142398b0a0282118ce510b95089e1b983a7042b0dcc0d2837883ef0fbc45940a1816e0d7c050859683cf39e46e385ac814302dc12980a083a32a0452c838d15f1054e06385eb1869035e1ab8af4814302dc12586d5001e02dc1af835d042a093c1258243024e0c4477a830d0ee6143c0508dc920fe08c2050c153024e3bd43b9850f05361584181831d11661a1c1f085710c4e0f5c1f486290142263406b849d1f8e09242e58cf109fe346c2e1826f0bbe07dc0e884e915a2079c56a41f78472079c56a813114d1079e6a385c9139d035e0f380d70b36167c1ad8eef19ba38e40eb831f04de3b2436c86db0a2a19f437c87b50dee2d1206bc1e701ad02861d985ad0142195c0fb849d1f8e3f5c3d788cd1276089c17185510e35089e1998b4704ee20da0fbc51d0a4a13fc0d788cd03ee29b45598f33148507de17180d683cf13940f384e915a22b542e48ace83cf247448f85c91245054e0938ef50ee6143c14d85610606004c4338123076641fc325831d11661a1c1f087930ae20f5c1f48eef0e3a16b432b81e7093a3f1c12485cb1fae24c43d784b70196054c27681ee82a7192c3c787310f121d5421c840903ee0ccc5a3827703a2054c61f8c330562089a0fbc8c51922152c6c080350a5a1a2c3468d870cfa0c7c0fb82771745079e06b852503ce139c27681af120e3bc446b4227968e0ccc41b81d70dbe089a124cec90bd612da10ac0b706be165c00780b706ba0854124837f05e61b540238081016237c408280b1030a2c7458443138ee622cc6094231816e1dcc18986d505e60dfc77a800f0d0e08c42678e7f0c3a172c0628f850af108561bf8749016e092c77a84b30486093c2b0835f001e19cc1ae83030ee60bcc1d986d5042a004c417850f0ae211843138a9f0aee035c6fc865d01660a3417b4749816e092c121824f001e0d7c1ae850d1dea12cc2b083030a7a1dcc17986d5024e1184050907f063a0f842b8874901af167c1ad859b03ae0c7c36c867d01ae00ec6f740d781ae2c4217ac97105ea26e23a4c85d153d1ca60258080838719640e146e5888e1492370c30f09a11b5e85181c90a491ace09383168d0f049c3e646819dba1342329c4050c7f13a465b46199ea62c6a05bc37f016d181e18784d28bd7031c5bd45db842240ea2dac0b3016a17c2272c4e5084a10c45c544e5972610a467444ad9d162c12196c4a3153d02de6a680b683f7247c48c8fe3122d02de0fd80b7063307fc1078773062f1abc30c430f8c4239b435742f5871a257205bc1fb001e0c5c31282f506320c3c30c80b701763b2c80a85131fad0c6618b82f50c4a07ec007830f099e186405680b7017207242568585089616d2187c1fb062e28d443c8cde83f70c640fd42e389d213b44ce423994ca04c456841fb85c6003c1798d2d1d0e07fc108830f0b06164412381fa8457067c29041fb8cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x9240804173838e0b842c982d71bba19bc306849d0956145c06482a10bc60ea40f78c5117561e540b942dd85c2083c33783c70cb6183425585130cde14820e8c11503a1083e14c820f09860b746d589af023626c216ec00d06fa419c594420f86fa375a05bc5090f8d01361338639041e013400c801d1cd60b7431180b71cb50b76827909f08ad0b5e354809f05ad0a7e7688f448243045409042118a6a22441f881e70422148a14cc57d004509ee76584c31cfe150429141e79d96130c3f041638a12114c72841278a66149201ec627172a1342011c0230b1200f4093816307e639fc4d0412784f6162433a864b0f1e1e4c342871d024e008c2c4803d02c719d4325878f0d0a1d7c3c4876904da058c787898f133e01a44e5416383ce0a640b1426d9312139c4cc403d8b1a00f2093c3f3099e39fc31090570abe195c49789a9024e25ba01ec6750046162432787890ed21e3c342826d13a200f44e58fb113a909b633a80230b12193c3c487690f1e1a143af873103ce09b4234867b0bf217244e241e7939a262c4cd8c19138d06c655e8a9c820319d4324878f0ebe0cbc4d3404f830606c2011c04f20760fcc0f780230a6e401c81d83f107ee1efc16e8bde809f40ec1f483f30b12013c33a803c809f0a5413d903b07e614dc33a858902020a7c02785b903ce0c3a080c64b0f1e1a144c581010b9e261a187c64b0f1e1a1439883e9061e10041f4840519ea11b45d8430f8c961e3c39889791e7e25d214fc6750c961e3c342829f13ce2a4c548811314d50a7e33a864b0f1e1a1414f892d0652266a14fca750fe229c214ec29d09d6139c47d429d951e241a14ac20f207509ee2c683a9052a09ea11fc23f02f10a56006829f053a0a52186c67106fa0e645e283c7037e044417ac4d115462d7a171cbd91a4e03cc1ed429f853e0b6c14e802305ea0b8c17bc2f906fa0e6474981e5004d0bd614e829f05ee0b1c32382f50ac50bde5ec8fd91a4d0bd6170829e85af19c4292429f80460b5c2e08385053e0e641a583c119ba0d0419142d780460a7417182d685e70df442f42d785f20df41cc8e9303ca009c16b825485c70d2c01142dd845e41fa14ecfcf004640ec1f883f7053a268216bc34d078205ac5ba42af9c0e05e214ec37d07323a4c135837a83df07bc27684eb12fd00f64e589d5131e267c251840500790a6e63c8364838719c429083c1035a144a090c64b0f121c040e840238b120034011858d038604841328295852a3b2c2618e691cfe2a8c0d8818306fa21ac09442959302139c4c84265875209ea011c0231dca1924090858d0afa3b943c7875f133627544c589c718322732011c57d0b1a04841328ebf0f1e1a1414a83e91cd60454011837708d217e2011ca5f001a008c211836b129d0a5675f878f0d0a1cc43c4876914be09b6136898902c7058c4c3426d8046128c2118433138a10144cc426594be260401189a50b8e269a090c589207615f432386450b7214dc80383f107ee1ee4090424f891e126c7324243920a2a4c27588f8846334c4268421584ce20fa0ddc2a7075606ea108c2651f2238142f38456841f18e4028829c83ff118c65f41c38afa16240e141f783ee1f24265836d09f9070e0e180132076401c1f883f70f71070e009903b07ee14dc2dc81c283a3256c6a789468387191c00986450241049e1d88f0719f504863138b19061e0f4413580c70b99047e0eb86df00b10406770892b1bd625aa06bc09f0d52149205bcd390309003e38c8524801b003c1bf82f3001a0d1c3218235180e35740818d511ed9028613381d0801f047c08080d71eaa003c0508d2d0ee60dfc1798e87016e08440ff8be30b8619743398641024d035e08f80a11a5a0bcc74381c306fe350c0c180b71bfe035c1c48be30ee6084410781ff03d2040418b81210b22049c584862909fe27044eb89cf0d123b32090c5c316a2165a08fc0a11a5a083c3b981ff0386132c5f1837f023e12fc10a9067024108560e180a11a5a083c3b981ff09960dfc25f845509fa37fc5f1811f05e602dc1188027043e028469681ff041e2f8c1218101042207a44e989c113ae0c544e441c381420dfc69681c317c607fc10782f31d0e0854121c773023e1abc1de8c730019070e0e180a1063234b20e1c101136e02841798d2d03fe3a1c5f1837f042a08448338596837b19640e181bc84530d048368524809b18e4026829c82030404710800c820304041088228845b00d46bf410182021604050800d020219d412182f106fe34b40ff8773041e07a46ff86af0b2608b444a8238845b19243c487870ed2340c127822d1385093e32487890eaa154c6868e8f0bd1090e1218229041e07fc08085b7001a0bc4050800f049e0c3c3b9837f17c622cc731811f039a048401383a5049a09b2013c02706e909b600f8908849f08f411441218b6e048419584551852179428842438452083c0ff81250dc107de0178455101904862d88091077a218c01741018142003417881210ee608a410781ff0202354435784d10486133c0fb8249930213b414a4243845207fc10786af020213440f486751aa239fc1f481f71d6e08e632382af108508c61b885a4845302846964127823e049c01783d90d0d089e7da8d9b062906f606481bd114d040600682f101420404090c643046a048429e86271ebe) (q (ReplayFast.packedGroup 6 0x17c0ed42d9810204d457d42d785b20b5c26742ab89462b6a0edc1db055636e216cc5c10a7608142af42d78c42224435742d197be1abc82942af89fe3c4a0e3c11120b904fe320908c81830b440e28d2717b204fc28484c3007a071c7c4861b055e0302168cfd50b720bda01ec4c31cfe2a8c1f887bf00790a6e17c833d06e902862a188850141077632181dc8503189417e8aa31f2509961848e8e84b3195c32d83ca847f045c72842379e920e0a107c6210c4a3d7a0ffcb131e8d07de1c78d8483eb0be472441f19b5a3d1a0e1c32d15d904fe0e286710a42349c24681c50386144c5d2813f047d07ae029821c83bb301c0818f6c83a318ac53b41bda0ee1de20b8c1bf1c6d058e04886fa828300a417d822f1ed9045e0a085ac809b003402641019b921db2026c04d0087010c005404d92aa002c0f48d3b0f121d542a983e90e020742005c00d009a0a644d7804d053204040de800b13461fcc4ca89bd138618bc69d87890f0e1da4681811709fe140c28083fd1ca226fc2288d7d0b922a3416882cd0b3a07740b8411785f2268c2618259188619944dd83890a822ed408b8aaf0685002e02682991386040414c804d129606f44ca862f0c961e4c38e878f0d0a1e2437787f30fee16640f88933001626fc1668cfb1bd60ec4341846d094a127c2ea818d050209f435181eb1c35002e02682990202252c0de89950c5e1fcc3fb82591346419c0b188c509d607dc08a8d67171a185430b859305320134190898503ea18bc32587870e7e1e3c3af84051b9a357c2b684870bc2140c32f80ff05a61a0c36d800a83ef0a64026836883eb16044dd41bd85320134080894b12be26544e18299009a268c173838d1cd204545858d4f03ea1bfa0b1c2f902c6130c5c18e7f154607dc6e48319046e06f20facd030e16216a0f8c2f901f504060138299009a25ca07dce49182e0eca026c00d02020be40ff8c5301f6046c02681f1134e2ae462341f1823607c4623862f0c56267a0f8c9d1138a34ec321878921162c62026c2f9009a24bc49a86430a7a2c6207dc45d03ea314c1f483eb08ca11a42a4820f009a07c44dc89a113661fac3158d3b1cd61e2408a87691ace0bac07d41f1989239fc4d389ad03e226a2107ce7f125d07fe4aa89471a76130c3c487551b56046c2a5894d0a4e190c58c41ef955e0f92080c10103de0034091820f0ac2192c3c487550e0209942a586151ace04540ff8e69135907fe08a864b0f261c743c3870b1a06009c73489a912b625bc3f381fe84cb0fa40e8420f804e004c4a08951127e18c44aa838d1b22013449241ff9ffe0b9c7808e611d2a0e343d98d450ba6065c64784ae83df00340f78a5f0c961e2438081d107d2046c4e541d189aa39fc0e841ef804e004c026820f03fd0406080802700262e44006895518a624f2080c02700262e442c0800d0b2634ec3c4875502021dbc0f7892a820304044a6424985f22c6210bc00d1291009e0138264816f14a44c94027816e22bc05b878d06960be41be8399061a0904013420f8c5634ec3c48755041e085c73441ff841e39fc748894c83df34ec3c487550ede3be449a41019df2250a05bc0b7020207b61b081c51a4e2f642468f890c310646006894682030a640808d01001a252c4d1829b12bd040614c810103da3c7c0068123165206420f6cc53125e130c091864b0f121c043d2892682e73c7c0b9410182021614006894709860a6454a41c785be0b6406484b7062d0406080886f001a0a6478f8b2914be251c0c8c64b0f121e1c3aa89a312b6269c17382ec82e72ca44a341018202071c0f68173016e0a6400682490c8e19c41be8190838f05cc08080b703de0b8c1794173820205cc0e381ed838a2f6403f8618838f04040b98c5105ae2eac05b82990ce207b417785251982428c0e38513092607fa0e3c1c705ae2eac00686710752191c7658509032203241dd82a10f2a322a177c41d0a2e11342238c3d16de133c7e887a91aca1a446128f3d214907b6006851d198e07b411584a9088211346b28cad099e32dc5b78bf91ede137c06687e5197d05ce05b82990243191c2cb410194be05cc1b080b7053200343388647020204841dc81910493268c10782ef18a6287a107cd3b0f1224bc83a8946832319740c885c2824319c43728e7f02410406338864706360ee432e85c30322092452f86490f12040410741919cd219140c881050b4e3cd218dca5f0c921e2433886e51cfe0404124820f841e24ba090c12109a905ce1b08299001a07bc42c8a5f0c921e240808173049102de2c08cf9016d0c662a2907e862f19c428543158c4a2052189c03f0a310c4606e8d1e861f223c16ec4ff0457212c73441738eaa05ca05bc0b704c905ce0b9907505b905ce5148ef9142d02de05b85ff1fa902de0b98299016e08aa16ec9fd1df227c2124c101138508ae006824882e702dc0b98389001a0df47ca8c1b16b226e205bc6f50b2607bc05b4101925e268c3b78946816f02dc2c9837d20ce040205bc1730cde02dc0d6822a816f05cc337800d06fa0b740e3865d0b6e3b2c05b83fc85bb0df40b9866f0736149425887c10ff218941b7417385ba0b840b9866f037e3cba107d07512a905ce10782e102e603044d0417382e60b76107800d053209264dc89af125e1dbc4a44173841e164c16e81730b6e) (ReplayFast.packedGroup 6 0x7a129cb4f006230b404280e718d209a4379868b065903c6042806101ce31a423c826901960aa42fb889906221ce439b8c2d0d1e1c7c6c780e9032e30745a78be91f92052c7a4400781e231940308c6d04d2039c63480e501c63174616800718ce022c1298c6f055217dc188425398ce039c6348c6d08be318c63383d301c630b40c780e518ba01840738c6908f209a4065825318b6424c392840b050f1364635425380a2319c0708b4f01ce31a4129822d050e156c14d422d969e08b4625425381ce31a423c826901961a2c34a87210e7a373c25385610bea16d2003c0e3185a063c0728c5d00c2039c634847904d2032c003868b0d2a1a3c390873d21260a2c44c8c5b079a146c637400781c630b40c780e518ba01840738c6908f209a40658253094e22642fa8c6f063e316c84980070e4a0a2a18fc51b0cee15cc5e8400781c630b40708b4f04d2001c196428b84d2039c63480e518ba226463784790196129c2fa80e1169e1d9c2b085b484a7038c61680e1169e01840738c6908f209a406587390e6e1c9412983231b1e052c83e8f491839094e0728c5d01c22d3c0738c69016a0aa41518c6f18b616ac22c87a7079a0a2c3b385610be503c6194831f18ce0f741298ba101ca03c2129cc6d06520c7c63383dd04a62d3c07580f198ba0aa415180f118dd094e0738c6908f2094c62e80ef065d094e13482530e720cf63478fd0865f30b419786910d9e0cce7d18c6a865f30b40188269065b40d4635432b816a0f5421f8412863f039c634846308be2e8463180e518ba0aa418f432981ce31a4636847900e62e8407080e501c631741298b4f185a039c6348269019608f4191c05b0e721cdc34786f3000201c2129c26901ce31a406584a7113217d41298c6e80e7039c6348c6d08f2032c042807317d201740cb86a50e8a141403ec4db18d501ce0738c6904d2032c05a80b3015a01f461680e90c162d3c62e803100e61a54235873d18c6226418fc2bd18dd0bbe073846318d101f604280e718d231b417786f300fa118c633407d80b62d3c03e8d2885df09a40738c6901961a2c235846318c6319c6948c6b087e2d3c018903284d3039c63480b5083a31ac215842518c6410463242419a3a319a078c51b18b5039e07380ed17422d3c12080f11c3105ee217842918c60af463240f18d1636dc0738ba101e230b413480a7031e06340c4818b18da318460e8be906e23e8462d8c671d46119c625817b18c509a60768b4f18d61a4436780f10f8630b2130c2211839094e2ba85b4848303b45a780f1185a08f60af8c6a82f703b4078823d02f63d2211ec10b01da03c405880ad0d560cd419b87f507b2078c40f401f803e2f0211dcbbf0d8106060c6871e82e334447fb8dc91f7e3c34734416f81aa360a0b4c16f216d050602287b080cb1234523402b8642052c0988027181a094c4238169170e31140ac8bd4804f10740c08ec5082e3f740158145070d006e00d8fd2804703e4356400f85f20df41cc8f67001a0d2c00780af0045003e17c8f6716ba003c1a588a31d2609a41358ff5178a0e640b88f870476009c03285ad047a412a032c02706960f0404f819b0b8a01942da85f10f3a072c239814b0cea192c3c38d0305de05046518c8917520664153824d02762db20a0c1111ca233ac0a0423b9ab226da0b8cd59136e091c005400f801e0904007834b05f23d9c5e2839904c1003e11d8bc505f23d9c18f8671069600347498269073235641e0817116ea003c0e0881908a6009c56e423b978a0be47b3831f0ce20d2c0068e9304d20e6411d83c102e22dd400781c11032114c4d04171863e19c47498269178a2cfc27b845302e2070440c423b86960be47b38bc5073208ec130c26106722ef459f84530fad0c7e74985a91e050c760d6879886370c347ff4319841a0a6218bd07509710c360f482988613167c5a58431084a2d2217ec64b1a7618b455442fb8432081401742ef8cc226e2170c565090a3ca216fc061011611f434f42ab854a03fa0d4c1a9003d0a6e0ef800d043907c60f88b2c85032a943ae424f8aea3aea11fc0d1212508de358872109be120c80e8326846700dc038833101aa30c20b7d02f02dd08be74b84191fba30220f5c0b31c2d060620c8417016a40c2014c2a5005105ce47d891b080a241a0b8c19d046d05061558a9681832a5426189a080cb123c2f8402386960984007c00f0b1a08d40078023001e0d2c032858b069611845ae81c308b5019660285890181008e11e802280531b7c07f400f8696060433882df0b2a0a040a08171041e077455181290052040c19c833f07120e7c1d08629001e1c6441183b70a3a093c24b8da90ce208a42c98115083a09540f481eb1e3e01940b981fb9b660c2a032c1fb044601945b9417183020b7c1cc8241115a0d2c0a086711c8208bc0f582330b2a05c400f80c920c224c401389aa8283134426a861d098e0fd40a08cee83030b7c2c2834b04c20bec177834b07320df414d861b06960b6c17b8399178a37544548657047e060482f423f85c21f5c8238453047d0bee11782df06960e641be829b0c3a0df41cc84d307ea0fbc1bd89a0841f187410742f398a62882177c39906960f041778715121e0ce2177c2df0b2a08f400589b685db044454a42e38052006410e42df9ab2228c5ae859683b7))) (q (q (ReplayFast.packedGroup 6 0xe4634800100fa10ac2188c63169e13340b382d880fb01cc03b8c65013e34a403e409f9c0239fc69b407d9ca22a5a03bcc6b007231a4212898300e731ac01c8c6900e6318c73f807d18ca113c03b809989ba01240b38be880fb117c120407780e6318c20e8c6b007231a4001807718ca11145a78009066101de0398c63083a31ac01c8c69000638947ef4073883a31ac01c8c6900020fbc225843d169e319400380579bf22e82003c0031f921a44367805709b213746368be902ca30b45c28c1d08c6001a02bc0031f92002600486908093136426e8c6d18222fa201cc03918c6012463380011bf2119c5d04049891200e473f8f6f099d00e6223800119b631940308c6b00aa000c70981eb096612d47a787f90bea11cc2478c6d18ce31bc26c86090f6231745d082a9000a2d3c6988035049a30b45f48c4b0316025201ac1671a2500162148004802b10a426e80059bbe3f22001c005185a000c5a78c6b07da05740b28bc08007000c634814b002a2f042269018806304a400fc109099d00560018c690296344c0fc4003802a0014616809f029600040028c2d006a007c0e480310146029c33883a9002a37cc0018c6504de04ac149829118ba3684116401f802a37cc002801f185900c600a8005185a027c000814b000a30b400a8035037e37cc5a780d90ce20ea40018c6508ee0184149812b18960a341488030806b000c6328061002a0014616814b0002072c0e68187033606840cf83a9183a31b46308087006a02646f4826f025e317201ac005185a00040a581cb003f06745f48015169e053c00f403198ba35d462d4003802a0014616814b00063c7421f834109a9000e00a8005185a000c00fc3411781005600f801518c6052c00083ed026a2d3a00fc14b000a30b40ce8147041e243a001c003169d00562358ba0800b00d40028bc102b631aa002c14b047a2d3c00081350206052c0d48fe10289000e0ae8c6a800300c461680151742000c6368001014e01cc1778c65003e319a000c0e718d209a40018c6d08f200545d08031185a03a45a780ef18ba0124000850500722fa419a8c61054e0012024c33d0e9500c60738c69000631b423c80010196063c0188c61066a2fa401c85050e8a1b440db815518d500e6001807d18d900c60018c6d01ce31a400a8ba10062183c1d58c5d01d60ccc5a74031800631b40c780e718d2021423c826901961b2436887470e7a141c3be865f0bea118c6378e9d18ce16ac15680730e3e0184632401581ce31a40018c6d0002032c07080e501c62d3c62e8c2d00b6005419a8c6107820eac153860f0d92412428f884e802b038c61680e101962fa483e8ffb0d9a1a3c01840039ce239fc6358003169e03845d080e718d200540568038802b039c634801500ee30b4000804900062d3c0708ba101d631743658057015b118c1eb8c66809306340c58c61066a2fa201cc0e11742000430f8625015a00ec01c8c4b1782041c024401580ee30b400086230c3e02c40a58155002a2fa2001c077185a039c63480b501662fa4635800302fa3192001c4dd000502ce00080b1021a0be40a440778002188c30f80b101d22d3c03b80f518c602b405a80b30f6e31740588785174203a45a7826901ce31a42318c6707ae1a6402bc001015a09dc62580570f7103d605a80b301621e140c94077829600541f6403598d605545f44031969e09a403b40098da613ba003d03718cd00165a78031010a09a4065869a800303f46318c6b01ea2d3c0ac8ba101c630b40af80e718d2039462e805b000e09a406580b1015a05fc6328477000a31bc15485f7113200246e5873717d2000401980350f961c7c3558bc1189631840c48103066e30741ec81e109e6411a002c159174231ac07a8b4f01c630b40af826900ee039c634817f18ca11dc0ac8ba101fa318c0288c6b01ea2d3c0718c2d02be039462e800701961a4434a86cf0e7a159c2fa800520723182002c0b5015a39c48288da50bde14942b8865909e600120bfc0fd18c602d40bec3d5021710f420940fd98d603d45a781591742038c616815f01ce31a40728c5d000e09a408582330d2a1cf444c845f18de319c1ee8575083503d60738c6901c22e8407a846b18c503d607a832b18c903d60708ba1010a03a461680eb18ba31ac00380e718d2032c0ea8c6308c6319c1eb9037183a06240dc817d02fe2f0407a80fd17d2059c67041b988ee018436386c50d7e1cf405586c9203e0b2c0dc41d581c2064e5d080e708d631a2085c0e3185a039462e80e1169e039c6348c6508ee018413480cb016a02cc01b8da700e2158434a868f0e7a042c2fa85f718de38242f68c61031a40a422f8c5b0b56319a085c0e718d211dc13480cb094d001e00381591741007e00f80ef18ba03a45a7808500c2039c634847904d2032c05a80b108d6094c6318c5b07ae0a8c22c859903aa1b9c6ca86eb0d1e1a747888fc903262fa40a58c1d0216050a0eac2730546018412d8e9b03aa312c3f6833d047e064c0cb8c1d02162fa2129c46b0a360f5c631415981ce03c62368c68803f31bc0788c5d01d62d3c0778c2d00c209a40738c690162094c0ac877d0e721a3c7e4814b003e41f20acc0f118ba03bc616818f01d62d3c0738c6908f217442ea81590e96141a0acc26901621c94347840f1f922fa40a5801f82b2) (ReplayFast.packedGroup 6 0x31b400f8c67000e11f4632848118de00ec63580051782011c5a78033206a1a4436780a908e600042338ba11f56023460e81a700720322023cc6d003e319c003847d18ca11d40518c6880771074127400798da001c023803b18d1011e04a8c6f18d6001c0bd8b4f013e10740238c61031a31b40d7801f18ce022c002800100e2318c6898175035638043ce8c6518b60ab403086a30dfa09341288c4b0d263172003c09518de011c630818d18d631b400f8c67011600145e0800100fe2d3c01980d5206a026434882ad0d9e001c3ce407f808e318404f807f013a0a9c037407f98da007c633806118ca029c634807f0091029e0308c65014700147d284431e3637b204fc0dd019e31a40a08ba0813b011c630818d003e319c045871f0d92000c01b806e8133016c04c4095812a2e8407880cf00e2318c0238c61056a0634636801f18ce022c0018fa518ca01846c1409580e2318c63680950076025a04ac04718c20ad40c68c6b003e319c0458005178202545a7805b0066035404cc77b206902560388c63008e318415a8c6d00fe31940308095012f38ec6344095831a007c633808b000603746c1407f887e3802038c0051cad011e023805d800a1352023cc6d008e01745a78449035a0004246879918b609341288c4b18ba01c45c78c6e80e3036c00f8c670002376c6d1405d808e31ac02e842900cb1054632405d81aa00145e0803318da06b40008047091a1e6462d8c6b206a1a3434b805d1742025c4388275048e317202ec68b1b6e06b4000848d0f32316c00f808d1dbe1dfc032826f1dd20a8412e404798d631b400f8c67000a2f04001800118d203c45d0808d0efe31bc0238b4f0066117c21890351b96318c34585f700a236dc62e809d050a0a3c1378c5b189607647b8404798d2007c63380470093117c6314047889609440788ba1001a31b463480dd00760004046877f18de317444c82a90bee1cec4c586fd05aa09342c4840d189500ee635841d085610946318e0118c900d619384df0d761cac706401f800a011c04a8c6d18d6319426c8035000a2f0401d8c1d01f2000c00f8c630aae31a402480a2806b0254636803b183a01fc5d08c6b08a201746348071006a319204ac4f100830014268403b812a31a4635809918da124c27a8f1518c600145e08003013e2fa407b80410d4e1c847d4803a813f02647d08c6c813301fc5d08451012a31a46f9805d969e036402e4095812a0014734409580fe2e8404a8c6d091231ac0018f151a3a115c6318c65079a108471a409589ea3e7a00cc001033a05ac0408019028501fe00280f10aae1352038c00108820f742488ff9096a19b40968e630702035a037c25118b901766358c67000a2f045a7803300060174634843100e21a2c34887210da6025403f806e812b319c001849118ca1364277407f800a39a478a406f98c63c8c0238c6480bb31ac0028bc1169e00cc001806f0d161c8402e8c631e4640f4632405d800a155a02bc005178200cc00184890916319c632842909b2377c0384049884a40fc63240479cd2347201dcd1d18c900e600182bb058a3174630803781b606d201ac005178203e424184d90d59007e79187230081002600180011fd606ec5d0826f1c51001e00181ab03422fa47fd8c2c800b00e4002803518ca001c5f480091cfe059428f81ab1add002601a8c6509160024209803518ca00148124009806a11046324007800e001400f4007806a31940028c6318d6001c2158c69099e13148134007806a319400280390012307401d8007169e011c0068129099e1874312821b0a3e125c03f8dd0800f30b40028c6318d6000c0008007006d00ee0028c63007200ec636851700ba31a201dc009183a31ac00184db0e864272004c005001239fc8354009807631b463584db006a31940028c630072000c616851f00922d3c00480368093110c4bf403b800a1ea42674037806e40d201ac00518c631ac0018421099e042401a8be909ba3f2c3a087210d6208dc7d3813718da09846334035800a133c0848e7f18c60f3c6358421000600040b28b3f185a307471a8c6d19c2059c5a7803701aa01c4003c6910d9e2e1402b400598d600e40018001013e3194030800718d238ec5d08085012a319c23e803b006a2d3c7e480cd000a1a2c34884d909ba01243678c6d17d2123428b81ab185a18645c28c1d011e03241d182a10302318201ac03b013e31940038c6918d6112401a8be909ba25fa01dc09f18ca001c6348e3b174231ac001841d08522d3c01a8d31049a09445f48c2d189631740c5803b04ee1b2a04ac00718d2027c6328c6b000202645a784290002001c6348099169e38ec5d0809f18ca000c7e486910d9e1b4c63580031f9613bc5f484d90206059463682210129026668884490e5a16247fb4007813e001a04acc1d170a30b2003c001000e0f5c6338e3908c62e82003cc6501322d3c6358425012a001c5d0409998ca31ac21280990147112c4bf409f813e31a421d8d17091601540008d8b0af612da04fc09517420f542318c670922042a04ac0011bf101f62148c6a80ef31bc1548c5c80e70a84064405d800211ac02b4039807231a4635807300ee319403e8be913060174000842b0862318c5a7824d04a20af46988c4b18ba31bc616847b055217dc0c580951c722e8203ec07318d6)) (q (ReplayFast.packedGroup 6 0xec16181e915d62ba456f8e2715cd02a62c880a9014f029c33581c51a4e3e3c0938f88815319ac32a861d013e0c0c2ca80a38b162a5204fc00d042e160c053809f0145029e33586550c3a13446ac8d651c1606ac052409f8b06162c10b8591144e28a420e866b0caa187426788310c52186c54a81c51a4e0ae404f8d6d024e376432d9085129d02960e2866b0a41028e2ca8a14812f13fc24e8e6480ab045433586808093162c502402d805a193a023c4c7098a0bec14c403d808e00f4024862f0c961e243aa8097134d012601e8990808f00f44c8803d09ce26042c689a2807b01541368055007a14ac023829d1cd239fc05f811507d22c3458a8c46807b015473f803d009226142738ac8807b01540068e69022a130c01e80131a761e243c387010ed2340c11d80a304f6029c4a540a3814626142738ac481470a640f4830b129900f601e8055001a130c33889310146029469381c517b213fc1be8605163d029612185890471028e31585c9061e027e3388d27038a1274157852080ab027c275862f1d9639a42618e7f022a01541f483ef07e6002c02781e10c36028c0528c47014e252c09288c4814f002c0f48b231a75029600581e9119202fc4a7845d1379028e4e1804d188e079c08d8afc813f3b2c73484c31cfe01541f483ef07e6002c027802f03c2078c3148995009a311c0f3811b159500f64d086471d9639a473f811507d2028c23081b1024a25244448cf7161a027c14c803d03d218a40fd40a39cfe0fa42618e691d960fbc1f989b30016013c4d781e10c52311a04fcabb1309027652e84051495026e766894e813316542c580c0812f00d476640958b22262a047c1e90089023602a906302522cd42aa8f348033401c00c4037831a00da03fc3f305ad01f600782f680ef003c5bb40678696019a03ac5bb042901ce31e8132800f01944c2858b000e01c44c68299042608044c0804f07e23b2c0174071930a0194003858b00e2083414c898c80e316242be83b506ee263414c824b17b632c42378bac800f162c4c685891316003c14c81e9041a084c100897f0c5e01c4003857d00e5001e007829903d2401c4bf862f0c961e24380830505d60ba418587930e3a1e1c681878f0ebe16244c5852305a201d4405880f13ca27ac4678b2d0b9e223408c8d490332140400381f680eb0a640f4800f00a625aa039c62f0c961e2438085b90a6e35842af81e904260c2c08a860680e329bc02989f080df16244c54065930a29142c58a431a761e3c3428589131615f451f85cf1a0e2d040cc8841107a0a640208c97041a0a9c252849f13b602ac6f5879680c712347c4405d8a52173c3cf87a10f461d543ab86851e8e01b420f85f880af18ec2e7805680b71d5c0a94057871a3a02029c64b0f121e3c377868500a309e40b08dea8093156c14c4047806a21a2022c2db02c60ecc1c28d59178a3a4c4518b5d07320d2c1318f8707860f04555867101c6066c0e583b5022233ac00584b30386088c662401980320a52020c5cf199d00ee1c280628073173c05b8de70bf100d60f4800a8067003c026403187e6399c0298030805b1e24380830b128d008e4c684e91339007e0cc8396803b003450340198a6e413c1028219201211540174015801e253a004c99d080a2632003c4070a6215a2002c02d003a0872001c43d1d890006001800100e210f463140038002000c20983df0081000e0018c630002007c633848b008d000e0008415001231a2000c007185a00140008019000605ac6e24003969e00540028bc10066008c00f8c6718ca000c03a4019803e319c0118c6500323e9c39386d3000613bc6354019800e30b4000841d00321762011c007185a31940028c6b09b231b40048c691cd2345200ac07d18c900060028bc117d203dc00f8c6718ca11f40038c2d00060024634800118c6119c5d080151dd600d463681a10a2e3dd200ac007185a011404d400197d200246348c65000e30b40008039174200545a78449007631b40cb802301a201ba01dc5171e9d008e00a8b4f18d613742248005178203dc00f8c6708fa0184045800300023dcc36186b504a2008c62e84b71052123c6374015803e319c001801518d500e604b8009803e319c0038c2d08c6117c5d08cdd18c5001e0018007031e002463480dd036e1b3401d800901e22e8402b8c6300a200e41ea83f90afa3b1201dc00918d2319401d842518d500ee00f8c6707a61c940048c69007602f201cc00918d2007c633804900b6319420e8007031e00145e0843f18d600e45a7405b883a00240038c69031e007c633800307a631ac26c80bd0e4e1b3c7ab4057803e319c004804788be31a201dc287000d0026004805c804718243008076801300245f480051782001c011814d0d6a1b34001803b014a3fea01dc00700122fa40118005178203dc00f8c6708fe063c04580030d86033c71d8ba08047137c032400980122d3c0118c1d011e068c63580d500b6007c633800708fe063c04580030002015c039816e80472d3c0028f7d1781002600f8c67000e11fc0028bc118d600ec0048023183900260478065000e007c633847f031e022c001800100c209341288c4b18ba036c0048d8318c20aa46dd8c6e807713640324039806640d46da87c2800f007c6338c6d000e11f423a8c6518d200e47d28c628073) (ReplayFast.packedGroup 6 0x17f42e2879b1a1e228203ac0150f261c74380802f010e07a407d862505ca188c18380751771021e0178701006621ec22e809280670a540f4830505ca00645cd402f813a1e240178033012600541d480130eaa021c1f4811b0a961fec2938643049221fa043c4cf0066130c43f4033812600bc0198e44805f00bc44b80870b1222aa043c093005e225c14c8015116234ec3c486ef010a022413e820d103500be049802f00671dac3c58096805f00bc3fd8033014615f44504033812600541d48013005e1fec321808b011200cc2bd85a30a4e092443d4033812600541d48013005e1fec041808b0112226c14c81e90b46185444182f91b3200f41038b3b106900be04580890a5e168a00ac093002a00bc5ee87fa805f024c017804d002a15f40498d3b114100be00a87df0126192c31688a30ff500563ef87890ed200bc0438033001a1da404580891f5a00541be8f95112e168c29785810ff500563b486ef01260214044804d1c8a02943c080148067024c44d80331b39021e00687890ed21c0404385bd012620d40588848810f003c5ae88351156021c0f4808b01122e24182402f8fbe00bc3c4809f0152024c02680ad112e3c7c44340b38cc622342e28fef0ff502c61868bd2815b024c18c809e81530e14049804d0ed2022c04485a1114239dc3388892813f024c02687890ed2022c044809f0b422284049829903d21da4044808b0b42208437780a7810a022413f409f8126013404f87711faa204a04fc7890dde0224042827f03d2023e0058092810f0a64049402f81261e243b487df013e39140178c53001a0052017c7df0f121d5404f87691c8a02940178093001e253c047845c805f020c043808b06920d14178878d208a080c0f48e8f0a9a1fec29386430c4e00bc18a8c20805f190c79a83e3005d029604980331035027e05280a7014a0df4007809f0ee234644454045841a011204fc7890dde024c0428089013d029e04980891af215f43fd40a5801e225c45080a38126022c04488551a75027e186827e813b024c04bc03d0c9d024e04e8093013e1ffa049c7e7010a024c3ef80970f9e022413e86ed0e9e1bc46a588050116130c7348115100e353c2d087d90ffa31cc59285370fed027e04b87cf100a021404485890afe1fdc3fd878103e614a435b86f0812f025c403409d801a1f5204bc0970b7620141c08b510fdd025e04b87fd070220142e487ef0cd239dc3fb852b072a16543f140978702201480887fe8127009c4024091801a0bcc3b7821680c7024404980b90176384202ac5af1b8216ca024cc8719420eac61c403b8f520bd201cc29f17ad009e1b18591001a018c6ac8027009202740318d59004e282401d8a031292165450084050072025c642402780c6009c45c8063014e2522013c595004e151c0a5866b0caa187454a40278b2a052c031803b00aa160c6ac858b143226140988026813b0034051809f00c600ec02a85831ab2281c45c8131013a009e20284e9004e30345dd8bd48147018c1ac8950813f018c0068a1a80c7018c04f409d8b2a262a031c591013a018c01d85830b2a162c7628985158e101431f8915014e2b8a04ec3e900c601546ac80a30b22027442889de813b19ac03180a31ab216445258a67007614a42a383e90caa18a430d85830b2a02944c581e9013a153c3a9874d09422c1453085c50cfd029616d866b1d120e142ca86550c3a160c6ac8dc904620b0a051c2e7007614a41f4805518560c1a031c03b00aa027c1f480a500c60a047a3406381460c0c03184ff0b1602a41158ab4815319ac04f80a300c616542c585f5130a160c76284ff0076195430e84050c7e24344858e6502e213e2031c03b00c62cb43d186850b9e16542c58ee1130902962ca8063013e0fa401d80a5015207c404b83928153160c04f8ec5014600ec6ac80650b16236c3298a48814b162c031809f07d200ec2c18d59149e14a47a387530e9a28ec03640a38076018c2e7866b0caa18a430e809f07d216542c580a304a202941c486630f3e1d547a385f5014e26ba052c2310781028e2c5859500c6027c05180a50b063b1401d85cf058e0fa42fa84b30bf61ddc1a787551e8e2612051c66b013e162c2ca803b00c6173c1f486550c52028c1c486630f3e1d547598f4709462612051c66b1f6d018e2ca809f0076160c76280a300c62a8456186531225018e33580ad04a2028c03182e70076015432a861d09a234c412c8b6113ee162c05440ad8146027c2fa80ad0382263c3358583013e3b142fa86550c3a0d3c6928dd909f226b2056c66b0b063b1432a861d1ab2186458d817921363a6427d834f152d02a657281f304c902966ac80a5038a1862051c5f5014e19ac32a861d0606028a031c58b1ab2295401d8d5914b614a404f83e90cd6152c3a9874d0caa18a45268595148a10142b6821f160a17140348a630bea1d6c399884d00c602a424e8cf506fa13a415c88e280c700ec6ac8a4d080a01ac031843709d2238a054cd5914b602a40f481f304aa0b6c4f140a99ab2291433585831d8a0c0c32a861b061219fc080409f8cd61ae2031cd2700c6029201dc66b0caa1874267803b07d202a404f80550b0635642c58a5115be27d417381f31f7900ee335865507fe19ac7448e4107120b6c2c585950b220e1405486550c52160c6ac8d311b92)))) (q (q (ReplayFast.packedGroup 6 0x106037800d01060104033808703d2015463a804680ab01bc03380710a6e16e404880951cd2015204ad00703be215a048c067010601bc0068071200e006c045c6af0ab6133a043c08300ce003400384ed117207a47ff88ba80e3020c03381e9001a01c4479830080e3019c03780710025020e033806f0ab6020c03381e9001a01bc26a8115099e39fc31084c50ab2021c01e802c810f401c02a81df05a1020e033821300dd01c67ea855d1cfe00aa033c29900dd0176734802a808701c41bd403180ba2cb2015c031135600ac4d0835512b6268401586690322022c4d6804300b70e3437f87011a061c5c02d87b28087353c08a84d106ce1874846402b8056230a018c00d0062013400f8789001607a47fe8946806300344a38ab913460a642c481e91352192c3c4878f0e021cc418581151cce13544c8857d000e0fa42738f3f134900ae006814b0056001c0338043001600c44d140438322010c033c9ab010e00ae033802b135600344a3857d0086268a033c02b135613b44c889ab134a2ae4326878f0ebe1e243aa80671df2268a033c083001a251c2c489a900d2269c14c820d002224ba015c99109d2019c4d0841d0296160c11789a5080a32dc0158eae8117019c4b740878b2a001a033c9a10ce2021c01389ab00160e645e2837d167e019a043c0271356020e4ad8083001a0c6c4a34083809a268a037c06f009a257a039c04d138501be0068321009a06ca032cadf012227d2029c42b000f014c003405b9e560eba003c007130d015e1c6870d0e2e1e7c6a286bd00e60eb43d98b430566036c280809c80a7160c0294007931e001c495806500a60e045a88982800f015c045898b0b9e016c037806500a62f2402d808b1316015c51682f900a61904003835303e6089a037c317000d016e032805317920034505863300ae022c4c585cf059a338c1c48a0105f2020c02986411316173c3198deb06a61de402d833a80af015c0378985001a014c2c3808681171644029405780a6015c04a4087804e282a032c00d12860194041c98500df162c029406580a60254037808713e20194537805320ea2a8438b87770762020c67d408780a60254043806f00a6022c1a985830142028c2e783168147014c09f8a9a8143014c09f89e8811701bc49582cd03e631644ab408780ca25aa037c98300de3b64029406f80de196c02990111316019432b898f0b9225fc4ab896b130218d4605838d1aa639a416388b503d208a47c5406f8b762622032c02700a72634029800d130601944c2804d00de285c4a7801f0f121d543c786850ed2022c043898a80df2634032806e81173bec2e488811b3d01be021898480cb263403285470636001a032c00d1285014e032806f131a00344c280530116217417c800d04ce396c69c82ec80a7263442e82f900a6099c72d83811a72071c7348e7f01422cd2045c92b18a6250a029c98d10ba0d44029859680e309ac1b9406f80ca2634037898d001a26144a1845d03d22e44495406f930a021c0484065931a003403280a300de007c3c786850f121bbc038829903d2014404540a380ca0c842a38007131a003418c89d88117003c5054065931a003404587890e02151c032829903d22f4c4a1408b931a151c29f806480ef084c14c402585fe42ca00bc025002e401c10e4047928e2e5c4ad4041a0c63de2017cb410332010464b82a7059e11e40178396806f063415380370d9e022a00fc00d1a76192c3178a1d003e27cc02380431591011e325862d1a7618bc56688770c9e00f41088047099d007e00f8d3b0c9618bc569864f007a314c564807180220a62017c3c900ed007e325862d0c5e34ec2c08acc802307a401786f10ef20144008825704fe11b400781e90afa00bc3bc8975192e25f2008c1e9005e1bc43bc8f0b0b8a17e4008846d04fd00460f4802f0de21de40288c531c0a3c2c2e285f9093a00442fd82c9003d004619083dd07ae1634125824d002201c200fc00f0426080429b90070b3207a401787a10642074432587890f1e1c043af83050c2a0ba412f86e70dd21b6c3888d770ad6028c3cd801f111d028e58b8a86805f352c3c5802e802b0054429409f802a0b8204ec0151b05026e00a8b7e812f00541894093802a38b2047c0150cf1022e00a80aa8113005434f4077802a1a8a029c64300ee02244c2805301120c840034053801a262c50b8a0b13b218ac1668d7d129e0c340294089801a190c03b8561131608d45e180010712022450b8a0b04122762044c0151316314c22e89f113ca18ac6838b5910c20b4a043c00b001a07a42c08089010e1e2417e40898b0207a4336800d0b6e022422e800d1c9e2762044cc53104d021e3aa809b1d9a41d462489ec810b17ac8284083835e12747ce4075996e00d600188b680670a2414d4015812600543c48032802b005404980339a76192c3178874805f3bdc1824015801a005401986ef012602140448809006a09fa00ac0330f0e340c0068949070200bc13385bb002a024c731882b12a220ec31780b307120e340fa882480671c043778085011200cc03a808f03d20c2c08a8e6b04fe204203ac0330126002c1f486ef03d2020c2ad807481071c0418286150eaa153a03ac0a7102d00ce0178701012600cc3c38d03010601d400581e918ea0c1430a82e50c22396c72481830712) (q (ReplayFast.packedGroup 6 0x9141268c4f002e32ac5be8cbd0052030c1e9800103ae3efc1288c89064200dc61d814901b600045fb853903160b1404f8cc4806f00040eb806102d605b45fb8539179a03dc162803f011e331436c80588053009c660801b16da00ec01e8321005205ac02785388053009c01e832108fa330400d8b6d04a2322400082a5005230ec06d803717ee14e426e8ec3074e06946114037804e11f40308029077e00dc651403d9982006c5b682511912000401d82ab0dba34bc01e8c3b20422fdc02ac16700b900f6014816b02da2fdc5e684dd027100be1e982a5005e036c61d816b02da2fdc04b8bcc805f35ec36d847d05be026c0c68bf702d630ea012c0051982006c5b6859104a2034c5d48c8900c200ec1268c4f005e091400082a503ae130436f80ff00b2009466283b50b3200f416082c51902328c0ed838b0dc500f6013832100020a942f88e7b0bd6330c6518539033205ac35083ab187500ee0028cc1008a00cc65a801b002e2db46558f1d0e5209445d48591048a09342da8c890002313c08f8cc48067011401a40298052015c01d8033176d00ee01d8c3b00522db40b2803d179900ee014803b16d900a6002800d0052052c7ce80988053001402a8321029616548018f1d048a09446278ba9000200a46444055800a03a40a58595108e3e345fb8151179900ee0af8cc08057031405a80c7091a00aa005c027000a08bc334908f1f3a1b5c01d80e900aa0174048800b0b16303a032d08d0009015e2ca800480a3162c00240399292294c01c8ae280571fe40154027804e0012027c19f074d013600087ab1996136c85640478092005c79c40458b060012021c591000901063998706807b0574660403397ee33040ab815516da34c461d403180262da2004c0090a3900be5d48c8904ee313a016cec90bd612ea015c0910105001e21a8006804b100c0034023883e001a010c425000d007e2138006803710a40034019885a001a00bc421000d004e2188006802313a4003400f880a001a005c4fd00550026284802a800b003401984c31d960014004800f0c86150402281ee8013004c0048033098600bc190800b003e07b41be80110712005c831801b15460dea00bce6900650046009800b003e00bc008801700660c8400481ed008204c417382dd0e1d002e1738011005a00cc2618017010e0e3438b8057075d00262c08005800a16240128033098635c4003803d002e173c31980110012128c3f88d470eea1ddc3bc84ff0a02140c39a872f0eae394400c80690ade1144293800b056200841f48f3f086a11c4011813a8043394422a85b91d9639ac2af8fe517e5006601e800900d900160188593005e00c4336803d000a005c0198019000e010c2eb800b0b6e3cc477c802100261d740f987090ccd010e003803d002e18cc77c8009095900c601e8005002e00cc01780250062130c02383891d96133c55183e907de1ee47a381f107261d4c27f849d0e9e394428e84510cb23bcc021800a803300bc624803d0066005c31980250b9e013400384a30fe2351c3bb84ff0eaa1da47288ef908a200145e38019001501362618ecb00fe133c0028aa307de074c0234031800a00f40038c9b0061011e6d581fe808b13245da4005800a2702020c0051199008e002802280130014004403d800a2722019c005135500be00289b6805b00144004025800a274a010c0051275007e002897a802f00144eb4013800a254a008c0051339003e00289668017273c002c00b002200340078581002616240028417049a092c003834f00ce0082008c593001f005c00581e9008e007c3c48701001a00ac261800f12a236f4185400f802e011c17c800f003e009401584c31b32002c3c78685002200bc4e589d102ee25f2008c1e9004a005c023801f0f1e1a143c486ef001e003400880511281009600b8047004a401c050829900ee022a012c017002600340058201125e3b2c73f804f0fa5005e026800d001607a4037801f0f121c044d186671295004e00985bb002e002c10581fd001a164c0318cff19de215c1e281051cb5004e1c08017001e002c10581fd03d20034009803d1daa1abc26784d119de0454027802c802f002c10581fd0702010476a86af05f2083400b8ea107f22074005820b03fa0e0476a86af05f23a8411a811d0496077200bc025002e163a012c00b041a048200bc00b041a0134090866d135d003e00b837d001a00940208ed50696011400783991d262f1403e81e505320ce41008283027a2cfc3e983911cd500962c68017802e2d742c98040802f005c1be800d004a3c7c4378d3500160a241058e9300820274091803d19fa19241f787870bba340c1c480331d060252019c017004a002c69a82891d2601ca012c04d135d005e026837d002e007c00780711d26228c17c87890f0e095c3b48d0315c201946738d7913a9005e02689af001a002c171800500820df43388f0319e6170c019821d002e1774012886b073a00ec1158184805f028c4ba87db005d028e69d878f0d0a044c1668d7d138901c61a58070814309ac7bf403781b600da04ec04d1379025602689be805f007c3c78685064200bc82d404d809a0246261802a809b002c0f4804d003e1e243aa8dab0aa5021e3808dbe810713e4015407187320df4057807c80cf111c416405595fe113c00340478b1a) (ReplayFast.packedGroup 5 0x12740048051008a010c006800507d2022c762809f001600840098b6904a20914643800100be006402480851972063c00f80971b4a32ea00fc5f70072024a00cc02500e1002e0048045000a3b1404f80dd000612740288043196e018423b800b04a2012c126824519163144208800103ae16d4040814b1f7e00646d29083194a3ce4641818d1ae90066062849b012e05246638ca517f2137c1124005800612740048045000a32b40118cb708323a5c24c80970a3e3da44dc400580061274004804500a6008465484191d2e025c28f801e8007011403b805700060014029802119520be483440058006011402b8cad004601d2001c04500ae0064122800100be01dc00288a500f2093412880510086020c32b8321093a0024001809f01ba009c23b80211916314420882a505560ed436d86df00c60ef40448bab031e2df408b8cc6804f037402f8321190e313415282ab0db61b7c5d38b7d196611d4044818b00aa2fd200cc0190016000c0188cb6800b026c006800480330064029801316cd0066656801916dd007e0108ca90932125c64f89b88017008400f8b6e8013002c04a800b0056002200ac02b002d002e02b80430e26002c0a58057008a005c037816b02da09441268245002a322c5e780df08322fe400b80450086104465b8da5210611dc6528c012026320a00ac04500ae005c037800b02da00541ff8064802b015c010804500de0914000800b02da05ac0a58043002a36948418033014231fc5fa87bb1795005602b8021008a01bc122800104a2002c0b6816b01d2052c013803501420ac400a403380ae00ca00ac0a117ea32ec5e58c87064a065423d801480df01bc5b78019003e32b46d88cb680df014c009802116ce36c45b4400b8146015c022800d001601ba051c05700861c4a00ac0df0029028665080211949002603f8008813f30f40108c38813b026c259409980522c6a013c027215100b6013802c810b009c04240058132001204dc13f0009025e01385ea812b009c0e7408f9bea0012045cf9d0009021e0138ec881073bf4002407f8cd2001203ec651000901de320800480e7009c53e4071804e25b2037c027039901b601388e680d3009c4764067804e23ba02cc0271421013e01388e8807f009c542403d804e28ca01dc027146d00de32a8004805f009c53f402986ce0012012c027129229fc53d89b9145e29f464286370b9e0b9c29484d70ec1005e0028595000a160c01a8005198200ec65a801b002e2db46558251191200942c58245049a2df40008c4f197a00a401b82ab005e328c16282bf198a3204271856504e100de0028cb51982006c5b6803b0b16))) (q (q (ReplayFast.packedGroup 4 0x1440228b1b167a013c0368067001e14a42e781bd0bf100160218005010e000400b8097096d00160008017000a03b402183db0002005c00280ed0012010c00580150975001e84d810e800b000400b80090086001430c8099213601fc80d4005800a000c6b28006801701fc290400780123ce40008017008a3f74024801b008e014459e8173000e13745f78b26800f265c1c98900800b000400b8009008603cc25984b700fe049a001c001002e010c002909b005a000c0228035021e294c00080170086426c7ba8007071a26e2003c04302d22afa002c003008a010c006807f006e18740028b01144e297417384d100b6356a002c07f006e18740008017008a3f74001800900a2010c26784d10a42049c1f48115000a295c00e8a4b10a2003c4ef8cb70022237c30c8e3b00f609341288297063a0122002c07f006e187426881150006010c0068005001e286c3818ad2800b01fc01b861d099e000400b80451fba002461c8cb7000a052c0af8d1316d10016021800d12a201fc01b861d09a2045426783e90012148400180010086353c382805b0e622484003806b0c31000e000801700120114021800d007e00ec02c800300fe00dc7ee80710c3a003c65b801100d2148426784d10c320fa408a806b1a9e01040034003808600ba000c0570006) (ReplayFast.packedGroup 2 0x3c00585cf000e004407684bb091e006467640078086000400b8009000d002e4dc80098002005c0218fc7011e004c00882450002005c076800500120114021803d001612dc04b848d056d004e00882450002005c076800500e201147ee8043096e123c246804c801713fc0054011800a01c400180010012)) (q (ReplayFast.packedGroup 1 0xc0008091011a133a000c07d0001000e014800180ae000400b8043013a0014022800900e6000400b80430012426c0028071008a3f740018051001a) (ReplayFast.packedGroup 0 0x2b805d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24829 : (runProg 6 (evenMask 217) (s24829,get4 s24829 0) p24829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h78 h84 h93 h102 h106 h107 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24829 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4113 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),Z5315,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1770,Z7258,Z1770,Z1770⟩,(R u116 Z2910 116)⟩,⟨⟨Z189,(R Z4638 u45 45),Z189,Z189⟩,⟨(R (R Z1102 u30 30) u54 54),Z5641,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z7647 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326⟩,⟨⟨(R u1 Z402 1),(R Z4870 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5867 u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2418,Z3564⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4994 u14 14) u45 45) u78 78),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6859 u108 108),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u116 (R u84 Z2699 84) 116),Z3833⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4251 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,(R (R Z5402 u48 48) u127 127),Z928,Z928⟩,⟨Z1820,(R Z7356 u28 28),Z1820,Z1820⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4691 u127 127),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1129,(R (R Z5692 u48 48) u127 127),Z1129,Z1129⟩,⟨Z2036,(R Z7734 u28 28),Z2036,Z2036⟩,Z3386⟩,⟨⟨Z480,(R Z4902 u127 127),Z480,Z480⟩,⟨Z1341,(R Z6744 u108 108),Z1341,Z1341⟩,(R (R Z2503 u108 108) u110 110),Z3642⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1585,(R Z6961 u28 28),Z1585,Z1585⟩,(R (R Z2743 u54 54) u61 61),Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4323,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5451,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1850 116),Z7461,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4742 u14 14) u78 78) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R Z5800 u48 48) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),(R (R Z7759 u28 28) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3443⟩,⟨⟨Z540,(R (R Z4939 u14 14) u78 78),Z540,Z540⟩,⟨Z1392,Z6786,Z1392,Z1392⟩,(R u121 Z2548 121),Z3725⟩,⟨⟨Z801,(R (R Z5045 u14 14) u78 78),Z801,Z801⟩,⟨Z1653,(R Z7097 u28 28),Z1653,Z1653⟩,(R u126 Z2816 126),(R Z4018 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4498,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1051 93),Z5503,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u46 (R u38 Z1926 38) 46),(R Z7588 u28 28),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4811,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),(R Z5839 u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2210,(R Z7808 u108 108),Z2210,Z2210⟩,Z3506⟩,⟨⟨(R Z569 u28 28),(R (R Z4961 u14 14) u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1437 84),Z6834,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2613,Z3786⟩,⟨⟨(R u65 Z845 65),Z5220,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z7195,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2843,(R (R Z4074 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4191,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),(R Z5326 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1782,(R Z7268 u108 108),Z1782,Z1782⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4654 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,(R Z5652 u127 127),Z1109,Z1109⟩,⟨(R u71 Z2007 71),(R Z7692 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3341⟩,⟨⟨(R u65 Z422 65),(R (R Z4876 u45 45) u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5872 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2429,Z3570⟩,⟨⟨(R u7 Z707 7),(R (R Z4998 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z6866,Z1553,Z1553⟩,(R u116 (R u84 Z2705 84) 116),Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4278 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z5411 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1827,(R Z7379 u108 108),Z1827,Z1827⟩,Z3018⟩,⟨⟨(R u7 Z315 7),(R Z4706 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5701 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R Z7741 u28 28),Z2061,Z2061⟩,Z3413⟩,⟨⟨(R Z487 u78 78),(R (R Z4924 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1362 u28 28),Z6753,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u57 Z2509 57),Z3649⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5033 u14 14) u45 45) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R Z6996 u28 28),Z1606,Z1606⟩,Z2755,Z3915⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4359,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),(R Z5475 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1857,(R Z7483 u108 108),Z1857,Z1857⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z333 71),(R (R Z4747 u14 14) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1186,(R (R Z5806 u107 107) u127 127),Z1186,Z1186⟩,⟨(R u121 Z2126 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3469⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4945 u14 14) u48 48) u78 78),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1423,Z6799,Z1423,Z1423⟩,Z2570,Z3752⟩,⟨⟨(R Z805 u78 78),(R (R Z5049 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1657,(R Z7124 u108 108),Z1657,Z1657⟩,Z2827,Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4590 u45 45) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1064 93),(R Z5508 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u46 (R u38 Z1935 38) 46),(R Z7592 u28 28),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z365 71),Z4833,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),(R Z5844 u48 48),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2251,Z7826,Z2251,Z2251⟩,Z3522⟩,⟨⟨Z575,(R (R (R Z4965 u14 14) u78 78) u127 127),Z575,Z575⟩,⟨Z1443,(R Z6841 u28 28),Z1443,Z1443⟩,(R Z2634 u52 52),Z3803⟩,⟨⟨Z864,(R Z5251 u48 48),Z864,Z864⟩,⟨Z1712,(R Z7217 u28 28),Z1712,Z1712⟩,(R Z2872 u127 127),(R (R (R Z4092 u14 14) u45 45) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4223 u45 45),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),Z5349,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1791,Z7277,Z1791,Z1791⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4670 u48 48) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z5675 u107 107),Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R Z7708 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3355⟩,⟨⟨(R u65 Z431 65),(R Z4887 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,(R Z6727 u108 108),Z1326,Z1326⟩,(R (R Z2452 u107 107) u127 127),Z3610⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5021 u14 14) u45 45) u78 78) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1563,Z6875,Z1563,Z1563⟩,(R u116 (R u84 Z2710 84) 116),Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4296,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),Z5437,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1836,Z7418,Z1836,Z1836⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z320 71),(R Z4719 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5706 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,(R Z7747 u28 28),Z2076,Z2076⟩,Z3422⟩,⟨⟨Z503,(R (R (R Z4930 u14 14) u48 48) u78 78),Z503,Z503⟩,⟨(R Z1366 u28 28),Z6759,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u57 Z2521 57),Z3656⟩,⟨⟨Z764,(R (R (R Z5037 u14 14) u48 48) u78 78),Z764,Z764⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7018 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2769 u125 125),Z3963⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5489 u48 48),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1871,(R (R Z7527 u28 28) u108 108),Z1871,Z1871⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z337 7),(R Z4783 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1202,(R Z5814 u107 107),Z1202,Z1202⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z7777,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3475⟩,⟨⟨Z550,(R (R Z4949 u14 14) u78 78),Z550,Z550⟩,⟨(R u84 Z1428 84),Z6810,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2585 u54 54) u58 58),Z3763⟩,⟨⟨Z809,(R (R (R Z5053 u14 14) u78 78) u127 127),Z809,Z809⟩,⟨(R u1 Z1668 1),(R Z7148 u108 108),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2832,(R (R Z4057 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,(R Z4610 u107 107),Z163,Z163⟩,⟨Z1077,(R Z5620 u107 107),Z1077,Z1077⟩,⟨(R (R u38 Z1947 38) u54 54),Z7605,(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z369 71),(R Z4841 u45 45),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),Z5858,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2332,(R Z7843 u108 108),Z2332,Z2332⟩,Z3530⟩,⟨⟨Z593,(R (R (R Z4984 u14 14) u48 48) u78 78),Z593,Z593⟩,⟨(R u93 Z1487 93),(R Z6845 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u116 Z2640 116),Z3823⟩,⟨⟨Z881,(R Z5257 u127 127),Z881,Z881⟩,⟨(R u106 Z1746 106),(R Z7244 u108 108),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R Z2876 u127 127),(R (R (R Z4096 u14 14) u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4234,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z5384 u107 107),Z909,Z909⟩,⟨(R Z1816 u107 107),(R Z7287 u108 108),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z294 u78 78),Z4682,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,(R Z5682 u45 45),Z1124,Z1124⟩,⟨(R u71 Z2022 71),(R Z7723 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3375⟩,⟨⟨Z454,Z4896,Z454,Z454⟩,⟨(R Z1337 u122 122),(R Z6738 u28 28),(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2490,Z3616⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5025 u14 14) u78 78) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1580 93),(R Z6907 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2719,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4310 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5441,Z969,Z969⟩,⟨(R Z1844 u52 52),(R Z7446 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z325 71),(R (R Z4735 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5795 u45 45) u107 107) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u102 102),(R Z7751 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3428⟩,⟨⟨Z517,(R (R Z4934 u14 14) u78 78),Z517,Z517⟩,⟨Z1388,(R Z6769 u28 28),Z1388,Z1388⟩,(R u121 Z2541 121),Z3691⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R (R (R Z5041 u14 14) u48 48) u78 78) u127 127),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1644,Z7046,Z1644,Z1644⟩,(R u126 Z2803 126),Z3990⟩⟩,⟨⟨⟨Z88,(R Z4482 u45 45),Z88,Z88⟩,⟨(R Z1044 u29 29),Z5497,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1920 u102 102),(R Z7561 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z341 7),(R Z4805 u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),(R (R Z5819 u45 45) u48 48),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2194,(R Z7791 u108 108),Z2194,Z2194⟩,Z3500⟩,⟨⟨Z557,(R (R (R Z4957 u14 14) u78 78) u107 107),Z557,Z557⟩,⟨Z1432,Z6815,Z1432,Z1432⟩,(R u116 Z2599 116),Z3780⟩,⟨⟨(R u1 Z817 1),Z5196,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z7163 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2837,(R (R Z4063 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4624 u45 45) u48 48),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5626 u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z7615,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3319⟩,⟨⟨(R u1 Z392 1),Z4846,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5862 u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R Z2342 u110 110) u125 125),Z3547⟩,⟨⟨(R Z597 u108 108),(R (R Z4988 u14 14) u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6852 u108 108),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2665,Z3828⟩,⟨⟨(R Z887 u20 20),Z5301,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1761 u102 102),(R (R Z7253 u28 28) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4102 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4114 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z5318 u107 107),Z895,Z895⟩,⟨Z1771,(R Z7261 u108 108),Z1771,Z1771⟩,(R u116 Z2916 116)⟩,⟨⟨Z194,(R Z4639 u45 45),Z194,Z194⟩,⟨Z1103,(R Z5642 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R (R Z7648 u28 28) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3333⟩,⟨⟨(R u65 Z415 65),(R Z4872 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5868 u127 127),Z1288,Z1288⟩,Z2420,Z3566⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4995 u14 14) u48 48) u78 78),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 Z1539 126),Z6862,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u116 (R u84 Z2701 84) 116),Z3835⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4254,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z5405,Z935,Z935⟩,⟨Z1822,(R Z7357 u28 28),Z1822,Z1822⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z304 7),Z4694,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5696,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u38 Z2042 38),(R Z7736 u28 28),(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z3388⟩,⟨⟨(R u106 Z481 106),(R Z4903 u127 127),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1355,Z6745,Z1355,Z1355⟩,(R Z2504 u110 110),Z3644⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5030 u14 14) u45 45) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1590 93),(R Z6967 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2744 u54 54) u61 61),Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4334 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5452,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1851,(R Z7464 u108 108),Z1851,Z1851⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4743 u14 14) u45 45) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5801 u48 48) u107 107) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7760 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3445⟩,⟨⟨(R Z541 u107 107),(R (R Z4940 u14 14) u78 78),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1393,Z6788,Z1393,Z1393⟩,(R u121 Z2550 121),Z3729⟩,⟨⟨Z802,(R (R (R Z5046 u14 14) u78 78) u127 127),Z802,Z802⟩,⟨Z1654,Z7100,Z1654,Z1654⟩,(R Z2821 u102 102),(R Z4022 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4502,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1054 93),(R Z5505 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u38 Z1928 38),(R Z7589 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4812 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R Z5840 u48 48),Z1232,Z1232⟩,⟨Z2213,(R Z7812 u108 108),Z2213,Z2213⟩,Z3517⟩,⟨⟨(R Z570 u28 28),(R (R Z4962 u14 14) u78 78),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1438 84),(R Z6835 u108 108),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2629,Z3787⟩,⟨⟨(R u65 Z847 65),(R Z5221 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z7198 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2848,(R (R Z4075 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4205,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z902 84),Z5340,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1787,Z7273,Z1787,Z1787⟩,Z2924⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4659 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,(R (R Z5672 u45 45) u107 107),Z1110,Z1110⟩,⟨(R u71 Z2010 71),(R (R Z7693 u28 28) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3351⟩,⟨⟨(R u65 Z424 65),(R Z4877 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6716,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2431,Z3572⟩,⟨⟨(R u7 Z710 7),(R (R Z4999 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,Z6868,Z1559,Z1559⟩,(R u116 (R u84 Z2707 84) 116),Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4279 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R Z5416 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1829,(R Z7407 u108 108),Z1829,Z1829⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z317 7),Z4711,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5702,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z7743 u28 28),Z2064,Z2064⟩,Z3415⟩,⟨⟨Z496,(R (R Z4925 u14 14) u78 78),Z496,Z496⟩,⟨(R Z1363 u28 28),(R Z6754 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2512 57),Z3651⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5034 u14 14) u45 45) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R (R Z6997 u28 28) u108 108),Z1614,Z1614⟩,Z2761,Z3923⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4362,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5478 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1860 116),(R Z7491 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z334,(R (R Z4748 u14 14) u78 78),Z334,Z334⟩,⟨Z1191,(R Z5807 u107 107),Z1191,Z1191⟩,⟨(R u121 Z2128 121),(R Z7767 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3470⟩,⟨⟨Z546,(R (R Z4946 u14 14) u78 78),Z546,Z546⟩,⟨(R u84 Z1425 84),Z6801,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3753⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5050 u14 14) u78 78) u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1658,(R Z7130 u28 28),Z1658,Z1658⟩,Z2828,Z4042⟩⟩,⟨⟨⟨Z141,(R (R Z4594 u48 48) u107 107),Z141,Z141⟩,⟨(R u93 Z1067 93),(R Z5589 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u38 Z1937 38),(R (R Z7593 u28 28) u108 108),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z366 71),Z4834,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R (R Z5846 u48 48) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2252,(R Z7827 u108 108),Z2252,Z2252⟩,Z3524⟩,⟨⟨Z577,(R (R Z4979 u14 14) u78 78),Z577,Z577⟩,⟨(R u93 Z1476 93),(R Z6842 u28 28),(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R Z2635 u52 52),Z3805⟩,⟨⟨Z869,Z5253,Z869,Z869⟩,⟨(R u38 Z1718 38),Z7220,(R u38 Z1718 38),(R u38 Z1718 38)⟩,(R Z2873 u127 127),(R (R (R Z4093 u14 14) u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4227 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R Z5355 u45 45),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1813 u107 107),(R Z7279 u108 108),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4671 u48 48) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z5677 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z7713,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3357⟩,⟨⟨Z436,(R (R Z4888 u48 48) u127 127),Z436,Z436⟩,⟨Z1328,Z6731,Z1328,Z1328⟩,(R (R Z2453 u107 107) u127 127),Z3611⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5022 u14 14) u48 48) u78 78) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1571,Z6877,Z1571,Z1571⟩,(R u116 (R u84 Z2711 84) 116),Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4301,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z5438,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1839 u52 52),(R Z7419 u108 108),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z321 71),Z4722,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5707 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u102 102),(R Z7748 u28 28),(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3424⟩,⟨⟨Z512,(R (R Z4931 u14 14) u78 78),Z512,Z512⟩,⟨Z1373,(R Z6760 u108 108),Z1373,Z1373⟩,(R u57 Z2524 57),Z3658⟩,⟨⟨Z775,(R (R (R Z5038 u14 14) u48 48) u78 78),Z775,Z775⟩,⟨Z1633,(R Z7027 u108 108),Z1633,Z1633⟩,(R Z2770 u125 125),Z3967⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4462,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5491 u48 48),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1911,Z7547,Z1911,Z1911⟩,(R u116 Z3115 116)⟩,⟨⟨(R u7 Z338 7),Z4800,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u20 20),(R (R Z5815 u107 107) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7778 u108 108),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3489⟩,⟨⟨Z551,(R (R Z4950 u14 14) u78 78),Z551,Z551⟩,⟨(R u84 Z1429 84),Z6811,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3775⟩,⟨⟨(R Z810 u78 78),(R (R Z5054 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u1 Z1672 1),Z7153,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2833,(R (R Z4058 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4614 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,(R Z5621 u107 107),Z1079,Z1079⟩,⟨Z1977,(R Z7608 u108 108),Z1977,Z1977⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z370 71),(R Z4842 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5859 u127 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2334,(R Z7845 u108 108),Z2334,Z2334⟩,Z3534⟩,⟨⟨(R Z594 u108 108),(R (R Z4985 u14 14) u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6847 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R u116 Z2644 116),Z3825⟩,⟨⟨Z882,(R (R Z5284 u107 107) u127 127),Z882,Z882⟩,⟨(R u106 Z1752 106),(R Z7248 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2877 u127 127),(R (R Z4097 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4239,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,(R Z5387 u107 107),Z910,Z910⟩,⟨(R Z1817 u107 107),(R Z7289 u108 108),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4683,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1125,(R Z5688 u48 48),Z1125,Z1125⟩,⟨(R u71 Z2023 71),(R Z7727 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3382⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4897 u127 127),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1338 u122 122),Z6740,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2500,Z3617⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5026 u14 14) u78 78) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1581 93),Z6910,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2735,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4311 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R Z5447 u48 48),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1845,(R Z7448 u28 28),Z1845,Z1845⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4736 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R Z5796 u48 48) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2081,(R Z7753 u28 28),Z2081,Z2081⟩,Z3430⟩,⟨⟨Z518,(R (R Z4935 u14 14) u78 78),Z518,Z518⟩,⟨Z1389,Z6772,Z1389,Z1389⟩,(R u121 Z2542 121),Z3694⟩,⟨⟨(R Z783 u48 48),(R (R Z5042 u14 14) u78 78),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1646,(R Z7049 u108 108),Z1646,Z1646⟩,(R u126 Z2807 126),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4486 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5498 u127 127),Z1046,Z1046⟩,⟨(R Z1921 u102 102),(R Z7568 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z342 7),Z4807,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),(R (R Z5820 u45 45) u48 48),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2196,Z7798,Z2196,Z2196⟩,Z3501⟩,⟨⟨Z559,(R (R (R Z4958 u14 14) u45 45) u78 78),Z559,Z559⟩,⟨Z1433,Z6822,Z1433,Z1433⟩,(R u116 Z2602 116),Z3782⟩,⟨⟨(R u1 Z823 1),Z5210,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z7167 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2838,(R (R Z4069 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4627 u45 45),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1099 u54 54),(R Z5632 u48 48),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1987 7),(R Z7623 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3321⟩,⟨⟨(R u1 Z396 1),(R Z4848 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),Z5864,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2344 u110 110) u125 125),Z3548⟩,⟨⟨(R Z598 u108 108),(R (R Z4989 u14 14) u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6853,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u116 Z2693 116),Z3829⟩,⟨⟨(R Z888 u20 20),(R Z5302 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1765,(R Z7254 u28 28),Z1765,Z1765⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4103 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4115 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z5321,Z897,Z897⟩,⟨Z1773,Z7262,Z1773,Z1773⟩,Z2920⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4642 u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5644,Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z7688 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3335⟩,⟨⟨(R u65 Z418 65),(R Z4873 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5869,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R Z2423 u45 45) u48 48),Z3568⟩,⟨⟨(R Z647 u78 78),(R (R Z4996 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 Z1541 126),Z6864,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u116 (R u84 Z2702 84) 116),Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4255,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R Z5407 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1823,(R (R Z7358 u28 28) u108 108),Z1823,Z1823⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z305 7),Z4698,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5698,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u38 Z2046 38),(R (R Z7737 u28 28) u108 108),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3390⟩,⟨⟨(R u106 Z482 106),(R (R Z4921 u14 14) u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1358,Z6747,Z1358,Z1358⟩,(R (R Z2506 u108 108) u110 110),Z3645⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5031 u14 14) u45 45) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1591 93),(R Z6982 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2749,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4346,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5453 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1854 116),(R Z7470 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u71 Z331 71),(R (R Z4745 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z5802 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7762 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3446⟩,⟨⟨(R Z543 u107 107),(R (R (R Z4943 u14 14) u78 78) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1421,(R Z6789 u108 108),Z1421,Z1421⟩,(R u121 Z2551 121),Z3732⟩,⟨⟨Z803,(R (R Z5047 u14 14) u78 78),Z803,Z803⟩,⟨Z1655,(R Z7103 u108 108),Z1655,Z1655⟩,Z2825,Z4026⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4506,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,Z5506,Z1056,Z1056⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z7590 u28 28),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4829 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R (R Z5842 u48 48) u127 127),Z1235,Z1235⟩,⟨Z2214,(R Z7823 u108 108),Z2214,Z2214⟩,Z3519⟩,⟨⟨Z573,(R (R Z4963 u14 14) u78 78),Z573,Z573⟩,⟨Z1439,(R Z6839 u28 28),Z1439,Z1439⟩,Z2632,Z3789⟩,⟨⟨(R u65 Z849 65),Z5235,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z7208,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2854,(R (R (R Z4086 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4206,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),Z5346,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1788,(R Z7274 u108 108),Z1788,Z1788⟩,Z2928⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4662 u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R (R Z5673 u48 48) u107 107),Z1112,Z1112⟩,⟨(R u71 Z2012 71),(R Z7701 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3352⟩,⟨⟨(R u65 Z427 65),(R Z4883 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,Z6723,Z1317,Z1317⟩,(R Z2449 u107 107),Z3574⟩,⟨⟨(R u7 Z713 7),(R (R Z5000 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,(R Z6870 u108 108),Z1560,Z1560⟩,(R u116 (R u84 Z2708 84) 116),Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4290,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z944 84),Z5431,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1831,(R Z7413 u28 28),Z1831,Z1831⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z318 71),Z4714,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5704 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2073,(R (R Z7744 u28 28) u108 108),Z2073,Z2073⟩,Z3417⟩,⟨⟨Z499,(R (R (R Z4928 u14 14) u78 78) u107 107),Z499,Z499⟩,⟨(R Z1364 u28 28),Z6756,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2516 57),Z3653⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5035 u14 14) u45 45) u78 78) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7000 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2766 u125 125),(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4368 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5480 u107 107) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1863 116),(R Z7524 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R Z4749 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,(R (R Z5810 u107 107) u127 127),Z1197,Z1197⟩,⟨(R u106 Z2171 106),Z7769,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3471⟩,⟨⟨Z547,(R (R Z4947 u14 14) u78 78),Z547,Z547⟩,⟨Z1426,(R Z6802 u108 108),Z1426,Z1426⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3756⟩,⟨⟨(R Z807 u78 78),(R (R Z5051 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1659,(R Z7132 u28 28),Z1659,Z1659⟩,Z2829,(R Z4046 u127 127)⟩⟩,⟨⟨⟨Z156,(R Z4598 u107 107),Z156,Z156⟩,⟨Z1072,Z5596,Z1072,Z1072⟩,⟨(R u46 (R u38 Z1939 38) 46),(R Z7594 u28 28),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z367 71),Z4835,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1250 57),(R Z5850 u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2262,(R Z7829 u108 108),Z2262,Z2262⟩,Z3527⟩,⟨⟨Z583,(R (R (R Z4982 u14 14) u78 78) u107 107),Z583,Z583⟩,⟨(R u93 Z1481 93),(R Z6843 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R Z2637 u52 52),Z3806⟩,⟨⟨Z871,Z5254,Z871,Z871⟩,⟨(R u38 Z1724 38),(R Z7223 u108 108),(R u38 Z1724 38),(R u38 Z1724 38)⟩,Z2874,(R (R (R Z4094 u14 14) u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4230,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,Z5358,Z907,Z907⟩,⟨Z1814,(R Z7283 u108 108),Z1814,Z1814⟩,(R u57 Z2946 57)⟩,⟨⟨Z247,Z4674,Z247,Z247⟩,⟨Z1121,(R (R Z5679 u107 107) u127 127),Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R Z7714 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3359⟩,⟨⟨Z440,Z4891,Z440,Z440⟩,⟨Z1331,Z6733,Z1331,Z1331⟩,Z2488,Z3613⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5023 u14 14) u78 78) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1572,(R Z6878 u108 108),Z1572,Z1572⟩,(R u116 (R u84 Z2712 84) 116),Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4303,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z5439,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1841 u52 52),Z7437,(R Z1841 u52 52),(R Z1841 u52 52)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z322 71),(R Z4726 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R Z5790 u45 45) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2078 u102 102),(R Z7749 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3425⟩,⟨⟨Z514,(R (R Z4932 u14 14) u78 78),Z514,Z514⟩,⟨Z1379,Z6761,Z1379,Z1379⟩,(R u121 Z2535 121),Z3672⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5039 u14 14) u48 48) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1638,(R Z7031 u108 108),Z1638,Z1638⟩,(R Z2771 u125 125),(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4466 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),(R (R Z5493 u48 48) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1914,(R Z7548 u108 108),Z1914,Z1914⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u7 Z339 7),Z4801,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1205 u20 20),(R (R Z5816 u107 107) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z7779,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3495⟩,⟨⟨Z553,(R (R (R Z4951 u14 14) u78 78) u127 127),Z553,Z553⟩,⟨Z1430,Z6813,Z1430,Z1430⟩,(R u116 Z2589 116),Z3776⟩,⟨⟨Z811,(R (R (R Z5055 u14 14) u78 78) u127 127),Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z7154 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2834,(R (R Z4059 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4619 u107 107) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1082,(R Z5622 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z7613,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3317⟩,⟨⟨Z387,Z4843,Z387,Z387⟩,⟨(R u121 Z1270 121),Z5860,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2336,Z3545⟩,⟨⟨(R Z595 u108 108),(R (R Z4986 u14 14) u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6849,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u116 Z2645 116),Z3826⟩,⟨⟨Z884,(R Z5293 u48 48),Z884,Z884⟩,⟨(R u106 Z1753 106),(R Z7250 u28 28),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2878,(R (R Z4098 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R (R Z5389 u107 107) u127 127),Z915,Z915⟩,⟨Z1818,(R Z7322 u28 28),Z1818,Z1818⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z296 u102 102),Z4686,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1127,(R Z5689 u48 48),Z1127,Z1127⟩,⟨Z2030,(R Z7729 u108 108),Z2030,Z2030⟩,Z3384⟩,⟨⟨(R u106 Z470 106),Z4899,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1339 u122 122),Z6741,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R (R Z2501 u108 108) u110 110),Z3619⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5027 u14 14) u78 78) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1582 93),(R Z6913 u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2740 u54 54) u61 61),Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4321,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5448,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1847 116),(R (R Z7449 u28 28) u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z4738 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R Z5798 u48 48) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u102 102),(R Z7754 u28 28),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3437⟩,⟨⟨Z522,(R (R (R Z4936 u14 14) u78 78) u127 127),Z522,Z522⟩,⟨Z1390,(R Z6783 u28 28),Z1390,Z1390⟩,(R u121 Z2544 121),Z3696⟩,⟨⟨Z791,(R (R Z5043 u14 14) u78 78),Z791,Z791⟩,⟨Z1649,Z7075,Z1649,Z1649⟩,(R u126 Z2809 126),Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4490,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1047 u29 29),Z5500,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1922 u102 102),(R Z7578 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z343 7),Z4808,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1221 84),(R (R Z5821 u45 45) u48 48),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2198,(R Z7799 u108 108),Z2198,Z2198⟩,Z3503⟩,⟨⟨Z561,(R (R (R Z4959 u14 14) u48 48) u78 78),Z561,Z561⟩,⟨(R u84 Z1434 84),Z6831,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2605,Z3783⟩,⟨⟨(R u1 Z830 1),Z5216,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1698 65),(R Z7184 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2839,(R (R Z4070 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4628 u45 45),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5633 u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z7627 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3323⟩,⟨⟨(R u1 Z398 1),(R (R Z4868 u45 45) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5865 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2346 u110 110) u125 125),Z3550⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4990 u14 14) u78 78) u127 127),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6856,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u116 (R u84 Z2696 84) 116),Z3830⟩,⟨⟨(R u84 Z891 84),(R Z5306 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1767,(R Z7256 u28 28),Z1767,Z1767⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4107 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4119 u14 14) u78 78) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,Z5324,Z899,Z899⟩,⟨Z1779,Z7265,Z1779,Z1779⟩,(R u116 Z2921 116)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4651 u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5646 u127 127),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z7690 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3337⟩,⟨⟨(R u65 Z421 65),(R (R Z4875 u107 107) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5871 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2425 u45 45) u48 48),Z3569⟩,⟨⟨Z705,(R (R Z4997 u14 14) u78 78),Z705,Z705⟩,⟨(R u126 Z1544 126),(R Z6865 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u116 Z2703 116),Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4266,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z5409,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,Z7370,Z1825,Z1825⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z314 7),Z4702,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),Z5699,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u48 48),(R Z7738 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3412⟩,⟨⟨(R u106 Z486 106),(R (R Z4922 u14 14) u78 78),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1361,Z6749,Z1361,Z1361⟩,Z2507,Z3647⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5032 u14 14) u45 45) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),(R Z6994 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2751,Z3895⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4350,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5474 u48 48) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1856 116),(R Z7479 u108 108),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z3071⟩,⟨⟨(R u71 Z332 71),(R (R Z4746 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R Z5804 u107 107),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7763 u28 28) u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3449⟩,⟨⟨(R Z544 u107 107),(R (R (R Z4944 u14 14) u45 45) u78 78),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1422 84),Z6790,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2560,Z3750⟩,⟨⟨Z804,(R (R Z5048 u14 14) u78 78),Z804,Z804⟩,⟨Z1656,Z7121,Z1656,Z1656⟩,Z2826,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4510 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5507 u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u38 Z1931 38),(R Z7591 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z364 71),Z4832,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5843 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,Z7824,Z2250,Z2250⟩,Z3521⟩,⟨⟨Z574,(R (R Z4964 u14 14) u78 78),Z574,Z574⟩,⟨(R u84 Z1440 84),(R Z6840 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2633,Z3801⟩,⟨⟨Z859,(R Z5249 u107 107),Z859,Z859⟩,⟨Z1706,(R Z7211 u108 108),Z1706,Z1706⟩,Z2863,(R (R (R Z4091 u14 14) u45 45) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4207,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z904 84),Z5347,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1790,Z7275,Z1790,Z1790⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4666 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5674 u107 107),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z7705,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3353⟩,⟨⟨(R u65 Z428 65),(R Z4886 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z6724,Z1322,Z1322⟩,(R Z2451 u127 127),Z3575⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5001 u14 14) u78 78) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1562,(R Z6874 u108 108),Z1562,Z1562⟩,(R u116 Z2709 116),Z3862⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4294,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),(R Z5436 u48 48),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1833,Z7416,Z1833,Z1833⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z319 71),(R Z4718 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),Z5705,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2074,(R Z7745 u28 28),Z2074,Z2074⟩,Z3418⟩,⟨⟨Z500,(R (R (R Z4929 u14 14) u45 45) u78 78),Z500,Z500⟩,⟨(R Z1365 u28 28),Z6757,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2518 57),Z3654⟩,⟨⟨Z758,(R (R (R Z5036 u14 14) u48 48) u78 78),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7017,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2767 u125 125),(R Z3947 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4443 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5488 u48 48),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1866 u108 108),(R Z7526 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4772,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,(R Z5812 u107 107),Z1198,Z1198⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z7772 u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3472⟩,⟨⟨Z548,(R (R Z4948 u14 14) u78 78),Z548,Z548⟩,⟨Z1427,(R Z6808 u28 28),Z1427,Z1427⟩,(R (R Z2584 u52 52) u58 58),Z3757⟩,⟨⟨(R Z808 u78 78),(R (R Z5052 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u1 Z1663 1),(R (R Z7133 u28 28) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2830,(R (R Z4055 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4602 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R Z5597 u127 127),Z1076,Z1076⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z7596 u28 28),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z368 71),(R Z4837 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1251 57),(R Z5856 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7837 u108 108),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3528⟩,⟨⟨Z584,(R (R (R Z4983 u14 14) u45 45) u78 78),Z584,Z584⟩,⟨(R u93 Z1485 93),(R (R Z6844 u28 28) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2638 u52 52),Z3809⟩,⟨⟨Z873,Z5256,Z873,Z873⟩,⟨(R u106 Z1740 106),(R Z7238 u28 28),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R Z2875 u127 127),(R (R (R Z4095 u14 14) u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4231,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z908,(R Z5362 u127 127),Z908,Z908⟩,⟨(R Z1815 u107 107),Z7284,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z268 u14 14),Z4679,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1123,(R (R Z5680 u45 45) u48 48),Z1123,Z1123⟩,⟨(R u71 Z2021 71),Z7715,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3373⟩,⟨⟨Z443,Z4892,Z443,Z443⟩,⟨(R Z1336 u122 122),Z6735,(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2489,Z3615⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5024 u14 14) u78 78) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1574 u29 29),(R Z6880 u108 108),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u116 Z2713 116),Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4306,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,Z5440,Z954,Z954⟩,⟨(R Z1842 u52 52),(R Z7440 u108 108),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z324 71),(R Z4730 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R Z5791 u45 45) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u102 102),(R (R Z7750 u28 28) u108 108),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3427⟩,⟨⟨Z515,(R (R Z4933 u14 14) u78 78),Z515,Z515⟩,⟨Z1386,Z6763,Z1386,Z1386⟩,(R u121 Z2538 121),Z3689⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R (R Z5040 u14 14) u48 48) u78 78),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1640,(R Z7043 u28 28),Z1640,Z1640⟩,(R u126 Z2800 126),(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4478 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5496,Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z7557 u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z340 7),(R Z4804 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R (R Z5817 u45 45) u48 48),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2190,(R Z7787 u108 108),Z2190,Z2190⟩,Z3498⟩,⟨⟨Z555,(R (R Z4954 u14 14) u78 78),Z555,Z555⟩,⟨(R u84 Z1431 84),(R Z6814 u108 108),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u116 Z2598 116),Z3778⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5056 u14 14) u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z7155,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2836,(R (R Z4062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4620 u107 107) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1088,(R (R Z5624 u107 107) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R Z7614 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3318⟩,⟨⟨(R u1 Z389 1),Z4844,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5861 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2339,Z3546⟩,⟨⟨(R Z596 u108 108),(R (R Z4987 u14 14) u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6851,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u116 Z2647 116),Z3827⟩,⟨⟨(R Z885 u20 20),(R (R Z5297 u48 48) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 Z1758 106),(R Z7252 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2888,(R (R Z4099 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4250 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z5396 u45 45) u127 127),Z917,Z917⟩,⟨Z1819,(R Z7355 u28 28),Z1819,Z1819⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4690 u127 127),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1128,(R Z5691 u48 48),Z1128,Z1128⟩,⟨(R u38 Z2033 38),(R Z7733 u28 28),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3385⟩,⟨⟨(R u106 Z476 106),Z4901,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1340 u122 122),Z6743,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R (R Z2502 u108 108) u110 110),Z3620⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5028 u14 14) u78 78) u107 107) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1584,(R Z6942 u108 108),Z1584,Z1584⟩,(R (R Z2741 u54 54) u61 61),Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),Z5449,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1848,(R Z7457 u108 108),Z1848,Z1848⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4739 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z5799 u48 48) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R (R Z7755 u28 28) u108 108),Z2083,Z2083⟩,Z3441⟩,⟨⟨Z525,(R (R Z4937 u14 14) u78 78),Z525,Z525⟩,⟨Z1391,Z6785,Z1391,Z1391⟩,(R u121 Z2547 121),Z3716⟩,⟨⟨Z794,(R (R Z5044 u14 14) u78 78),Z794,Z794⟩,⟨Z1651,(R Z7078 u108 108),Z1651,Z1651⟩,(R u126 Z2813 126),(R Z4014 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4494,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5502 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u38 Z1925 38),(R Z7584 u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3231⟩,⟨⟨(R u7 Z344 7),Z4810,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),(R Z5838 u48 48),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2207,Z7800,Z2207,Z2207⟩,Z3505⟩,⟨⟨Z564,(R (R Z4960 u14 14) u78 78),Z564,Z564⟩,⟨(R u84 Z1435 84),Z6832,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2611 u122 122),Z3784⟩,⟨⟨(R u65 Z843 65),Z5219,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z7192 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2840,(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4635 u45 45),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5635 u48 48),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z7645 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3325⟩,⟨⟨(R u1 Z401 1),(R (R Z4869 u48 48) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5866,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2401,Z3563⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R (R Z4993 u14 14) u78 78) u107 107),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6858,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u116 Z2697 116),Z3832⟩,⟨⟨(R u84 Z892 84),(R Z5312 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1768,Z7257,Z1768,Z1768⟩,(R u116 Z2905 116),(R (R Z4111 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24829 ok24829)
