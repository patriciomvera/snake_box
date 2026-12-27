import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s31429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981879282806915079) (lf 57349) (lf 57349)) (node (lf 87046200935750735069642768) (lf 94564442914860) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926223028256) (lf 6125012661583527231496) (lf 175926223028256) (lf 175926223028256)) (node (lf 141303419314385) (lf 7231844337501482516506) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9740205143287027277830) (lf 8053538827) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 1080962874132201524) (lf 11208532105) (lf 11208532105)) (node (lf 1477224663142154308) (lf 8781532959386884407304) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3244301) (lf 1044931881579446308) (lf 3244301) (lf 3244301))) (node (node (lf 10805715081) (lf 1026919677798285336) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 1035933474257109050) (lf 12819243183) (lf 12819243183)) (node (lf 2023647) (lf 7674728317161321299980) (lf 2023647) (lf 2023647)) (node (lf 3162431) (lf 999903583229689918) (lf 3162431) (lf 3162431))) (node (node (lf 120407060603027) (lf 7084369465202851627036) (lf 120407060603027) (lf 120407060603027)) (node (lf 65424633159703) (lf 8486529214475047567450) (lf 65424633159703) (lf 65424633159703)) (node (lf 13208400242012121219142) (lf 8781559987581718446100) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473785))) (node (node (node (lf 1335429) (lf 94567329153068) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 1080958476085690412) (lf 6644097059) (lf 6644097059)) (node (lf 141300197695649) (lf 7453205256490795139080) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859763) (lf 7453376403172240179226) (lf 1859763) (lf 1859763))) (node (node (lf 9731940485) (lf 9060679752) (lf 9731940485) (lf 9731940485)) (node (lf 828759099600830600) (lf 1026919679140855860) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027415749) (lf 6051198665889813790732) (lf 14027415749) (lf 14027415749)) (node (lf 3293463) (lf 882806693175001126) (lf 3293463) (lf 3293463))) (node (node (lf 10403094675) (lf 8053538840) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 126450683084858) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698496154) (lf 7305631310497920057364) (lf 14698496154) (lf 14698496154)) (node (lf 3293511) (lf 130857454469230) (lf 3293511) (lf 3293511))) (node (node (lf 10477894764999764770828) (lf 85769960505372) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653869361651925158) (lf 1080990362460094566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131407143297191) (lf 7305631311597431685142) (lf 131407143297191) (lf 131407143297191)) (lf 126452897726475))) (node (node (node (lf 1409392645) (lf 98965107179572) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 1035922480751755308) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 7305658325498614562824) (lf 15235326147) (lf 15235326147)) (node (lf 2097340) (lf 828759099197227040) (lf 2097340) (lf 2097340))) (node (node (lf 647215) (lf 9329115232) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 8043645207327418089526) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 6272568601973985820684) (lf 7449731147) (lf 7449731147)) (node (lf 3211559) (lf 1044943976341749798) (lf 3211559) (lf 3211559))) (node (node (lf 99516339626117) (lf 119854821228568) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 981890278326222912) (lf 1466419) (lf 1466419)) (node (lf 6510223393) (lf 8781397857995132813332) (lf 6510223393) (lf 6510223393)) (lf 3293521)) (node (node (lf 1302559) (lf 8412697168098940895260) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 8781280757807751200776) (lf 12953559221) (lf 12953559221)) (node (lf 15973761194) (lf 7231889371298733047830) (lf 15973761194) (lf 15973761194)) (lf 126452897726488))) (node (node (node (lf 1105927) (lf 1080963975187660854) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 98962489425972) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 855785093397463048) (lf 15369543813) (lf 15369543813)) (node (lf 3318163) (lf 1044942876427452448) (lf 3318163) (lf 3318163))) (node (node (lf 7600842271574581133446) (lf 981870486713761816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846773498580123788) (lf 981884782378696758) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 62127843434569) (lf 828752500785184780) (lf 62127843434569) (lf 62127843434569)) (node (lf 3244337) (lf 891813893100847152) (lf 3244337) (lf 3244337))) (node (node (lf 13745439023113) (lf 774704904257503260) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447603) (lf 119854821228616) (lf 103916265447603) (lf 103916265447603)) (node (lf 1876069) (lf 127555698065428) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 12819095707) (lf 8043591158634331406380) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705591) (lf 5682272789415183171592) (lf 69823216705591) (lf 69823216705591)) (node (lf 16175194319) (lf 1044939577221431318) (lf 16175194319) (lf 16175194319)) (lf 85771235885084)))) (node (node (node (node (lf 548869) (lf 94567060471852) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 94566456180780) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421857) (lf 7674539163777948139528) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153054011731804368) (lf 7231871359099246788634) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 352267) (lf 105562176749632) (lf 352267) (lf 352267)) (node (lf 12416508041) (lf 8412697181293080428596) (lf 12416508041) (lf 12416508041)) (node (lf 12175256455500754599946) (lf 8781541966586139164680) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3211535) (lf 7305766427282834440228) (lf 3211535) (lf 3211535))) (node (node (lf 14027071633) (lf 100059450884120) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 6443040826) (lf 16040452267) (lf 16040452267)) (node (lf 2023575) (lf 828744804740546580) (lf 2023575) (lf 2023575)) (node (lf 3408193) (lf 936856486981271620) (lf 3408193) (lf 3408193))) (node (node (lf 981870491076804746) (lf 8412535038512355262492) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 101717107957927) (lf 1035947769116541018) (lf 101717107957927) (lf 101717107957927)) (node (lf 128108608643271) (lf 1071984264596013076) (lf 128108608643271) (lf 128108608643271)) (lf 3219847))) (node (node (node (lf 1204363) (lf 864790088797028363) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 8486484153190006341676) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 6125057697579801018376) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121147495) (lf 7231862355198526914592) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293049477) (lf 119856096346202) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936280432230536) (lf 1080962874669400116) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13960298692) (lf 828743704692031500) (lf 13960298692) (lf 13960298692)) (node (lf 3490073) (lf 999900283486847014) (lf 3490073) (lf 3490073))) (node (node (lf 12013756563) (lf 1026926274868150296) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 125352379449402) (lf 12953460911) (lf 12953460911)) (node (lf 1826911) (lf 8781370836397368541204) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 7674737351848366751806) (lf 3457353) (lf 3457353))) (node (node (lf 86322065875085) (lf 8412580074508629049372) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076653868811560468630) (lf 5682227753418909384712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076843046387410583718) (lf 6272631657866327261206) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 94567060045848))) (node (node (node (lf 4630683653) (lf 864791188308672523) (lf 4630683653) (lf 4630683653)) (node (lf 11611185315) (lf 819754092120686644) (lf 11611185315) (lf 11611185315)) (node (lf 1017924579749298371) (lf 1044926382142177288) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1720444884563509310) (lf 855785095008075808) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302673) (lf 125353386246244) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458404) (lf 864791192066850870) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 1044917586317459468) (lf 14027448523) (lf 14027448523)) (node (lf 3326247) (lf 1044931881982099498) (lf 3326247) (lf 3326247))) (node (node (lf 810733704834072708) (lf 131948912312344) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959873587) (lf 981890280339488832) (lf 3959873587) (lf 3959873587)) (node (lf 6778806339) (lf 7231916391796985692180) (lf 6778806339) (lf 6778806339)) (lf 3277151)) (node (node (lf 6375612447) (lf 1026906483659112476) (lf 6375612447) (lf 6375612447)) (node (lf 12685058205) (lf 6051198663690790535176) (lf 12685058205) (lf 12685058205)) (node (lf 69826572574823) (lf 7231916392896497319958) (lf 69826572574823) (lf 69826572574823)) (lf 9329115160))) (node (node (node (lf 581639) (lf 105557411708939) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 98964100038708) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151028807) (lf 936849886690279432) (lf 56630151028807) (lf 56630151028807)) (node (lf 3482023) (lf 1044946174962384928) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 1080949679992307736) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 100063611977782) (lf 3288719403) (lf 3288719403)) (node (lf 62127843385361) (lf 7305658327697637818380) (lf 62127843385361) (lf 62127843385361)) (node (lf 3391797) (lf 7674701315354766327856) (lf 3391797) (lf 3391797))) (node (node (lf 1261021641035644936) (lf 774704906270769180) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 99517816152213) (lf 8456503368) (lf 99517816152213) (lf 99517816152213)) (node (lf 1603336999258325028) (lf 1044939577087213588) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309935)) (node (node (lf 14966841503) (lf 8855247897879028072492) (lf 14966841503) (lf 14966841503)) (node (lf 96114251527134608588390430) (lf 6272568599774962565128) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16040911023) (lf 8781532967083465801750) (lf 16040911023) (lf 16040911023)) (lf 85770967646236)))) (node (node (node (node (lf 548875) (lf 1026915279751708683) (lf 548875) (lf 548875)) (node (lf 864779649745649808) (lf 8412580083304722071596) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691323553) (lf 6051252706886319079432) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153054011328954544) (lf 7231916395095520575514) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1400971) (lf 105562445381696) (lf 1400971) (lf 1400971)) (node (lf 15637815461) (lf 981883683269722164) (lf 15637815461) (lf 15637815461)) (node (lf 13893198019) (lf 1044949471886704648) (lf 13893198019) (lf 13893198019)) (node (lf 3326223) (lf 7674737337554715590692) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 100063611633688) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8053653562) (lf 1450033) (lf 1450033)) (node (lf 135254830006422) (lf 8191029990041315360788) (lf 135254830006422) (lf 135254830006422)) (node (lf 3547567) (lf 936857586492899398) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 819740902544556060) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107859607) (lf 1080989262411497568) (lf 101717107859607) (lf 101717107859607)) (node (lf 131407277777063) (lf 7305604289999667413014) (lf 131407277777063) (lf 131407277777063)) (lf 3408255))) (node (node (node (lf 1597587) (lf 981883684142137396) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 1026915279752134700) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 7231862342004387381256) (lf 4765294659) (lf 4765294659)) (node (lf 2023655) (lf 828753601639006240) (lf 2023655) (lf 2023655))) (node (node (lf 253969) (lf 119856096542810) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 100060390441014) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13960249484) (lf 7453151215494289850380) (lf 13960249484) (lf 13960249484)) (node (lf 3391773) (lf 7674701309857208188966) (lf 3391773) (lf 3391773))) (node (node (lf 29139004465171) (lf 105561572507672) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686381) (lf 131949449314362) (lf 16174686381) (lf 16174686381)) (node (lf 105785658228184424664121374) (lf 7674584206371291693076) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244363) (lf 7674737355146901635140) (lf 3244363) (lf 3244363))) (node (node (lf 103914654638229) (lf 864776898818342940) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526453) (lf 6272523563778688778248) (lf 12953526453) (lf 12953526453)) (node (lf 16175145191) (lf 7674584207470803320854) (lf 16175145191) (lf 16175145191)) (lf 9060171800))) (node (node (node (lf 11074084997) (lf 100060390408203) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 819754094670823476) (lf 125905692565667) (lf 125905692565667)) (node (lf 1459205866317692932) (lf 7305676339897124077576) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 3162371) (lf 999900283084193824) (lf 3162371) (lf 3162371))) (node (node (lf 1433739) (lf 125353654730852) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 1026920777310076982) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 7010456379322219577356) (lf 13893198023) (lf 13893198023)) (node (lf 3260715) (lf 999900283755282474) (lf 3260715) (lf 3260715))) (node (node (lf 10256524826167014998022) (lf 125352782102552) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12282388643) (lf 1026926276210622528) (lf 12282388643) (lf 12282388643)) (node (lf 1876195) (lf 1044931880505704468) (lf 1876195) (lf 1876195)) (lf 3490145)) (node (node (lf 4228112407) (lf 85770363469852) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 7010429355525432049672) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826572574767) (lf 855785094336987158) (lf 69826572574767) (lf 69826572574767)) (lf 810733704162213916))) (node (node (node (lf 1630343) (lf 119856096297018) (lf 1630343) (lf 1630343)) (node (lf 10847144912193109417990) (lf 8412580087702768582708) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736546106405347334) (lf 7231979435594699227144) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 3178761) (lf 828753601907441700) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 94561892663320) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 1035927977907241014) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 7305703363693911605260) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3359031) (lf 1044942877501194288) (lf 3359031) (lf 3359031))) (node (node (lf 32437673631771) (lf 810733699665920028) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163571364) (lf 131949449314376) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 127558718603460) (lf 1044942875622146068) (lf 127558718603460) (lf 127558718603460)) (lf 3457393)) (node (node (lf 35736342732825) (lf 7084369473998944649260) (lf 35736342732825) (lf 35736342732825)) (node (lf 105565935550638) (lf 7231799291609604079624) (lf 105565935550638) (lf 105565935550638)) (node (lf 202317723713616) (lf 1044943975268007958) (lf 202317723713616) (lf 202317723713616)) (lf 810742499986800684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958476085460999) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 981879282807144492) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171361) (lf 828750301493461000) (lf 106115557171361) (lf 106115557171361)) (node (lf 679987) (lf 936849887898239002) (lf 679987) (lf 679987))) (node (node (lf 9887580933094851559428) (lf 125353386082376) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416589961) (lf 98964100350004) (lf 12416589961) (lf 12416589961)) (node (lf 1663171) (lf 1071984263790706696) (lf 1663171) (lf 1663171)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391))) (node (node (lf 1812127763) (lf 119852807700504) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 1080983764853276730) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245001371) (lf 7010456383720266088468) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162439) (lf 936859785516154954) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 85768349892636) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642742935) (lf 126452293746784) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407143526567) (lf 6493974572352735019030) (lf 131407143526567) (lf 131407143526567)) (lf 85770966892555))) (node (node (node (lf 872488965) (lf 98965375418420) (lf 872488965) (lf 872488965)) (node (lf 29140078338083) (lf 94566456492076) (lf 29140078338083) (lf 29140078338083)) (node (lf 5570617411) (lf 8781388844198808289288) (lf 5570617411) (lf 5570617411)) (node (lf 25233924214) (lf 7674593220167616217120) (lf 25233924214) (lf 25233924214))) (node (node (lf 385035) (lf 131950455947360) (lf 385035) (lf 385035)) (node (lf 11611234467) (lf 1035927976698921014) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 8781316788803793485836) (lf 6376005711) (lf 6376005711)) (node (lf 3326241) (lf 1044942876830105638) (lf 3326241) (lf 3326241))) (node (node (lf 10182836931262867980292) (lf 8456306712) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 1026926274868215872) (lf 12953460881) (lf 12953460881)) (node (lf 122610177917086) (lf 7305658332095684329492) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178833) (lf 1044946177512521798) (lf 3178833) (lf 3178833))) (node (node (lf 846764701413228692) (lf 1080949679992668188) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1414164371814629402) (lf 7305541231908302716936) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16040878251) (lf 7305658333195195957270) (lf 16040878251) (lf 16040878251)) (lf 119856096296984))) (node (node (node (lf 13221601413) (lf 100062001020939) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 819754096684089396) (lf 12148056197) (lf 12148056197)) (node (lf 15369543875) (lf 7305703361494888349704) (lf 15369543875) (lf 15369543875)) (node (lf 3227907) (lf 1044939577892519968) (lf 3227907) (lf 3227907))) (node (node (lf 1695879) (lf 9060728952) (lf 1695879) (lf 1695879)) (node (lf 103915728511117) (lf 100064014434358) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 7231844329804901122060) (lf 16040714439) (lf 16040714439)) (node (lf 3457325) (lf 1044943976610185258) (lf 3457325) (lf 3457325))) (node (node (lf 12282159251) (lf 6715389547731715719196) (lf 12282159251) (lf 12282159251)) (node (lf 169328347856932) (lf 105561572966464) (lf 169328347856932) (lf 169328347856932)) (node (lf 15504007363) (lf 891813891221798932) (lf 15504007363) (lf 15504007363)) (lf 3424613)) (node (node (lf 10805829783) (lf 1035913684658733084) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956087) (lf 7674512142180183867400) (lf 69823350956087) (lf 69823350956087)) (node (lf 13503584177088541343790) (lf 999900282413105174) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 981870490002604060))) (node (node (node (lf 9739988966106397196292) (lf 9328918586) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 864790092957876276) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 1044939576281907208) (lf 44535120453701) (lf 44535120453701)) (node (lf 3293449) (lf 1044928583044513828) (lf 3293449) (lf 3293449))) (node (node (lf 9731940489) (lf 94566053412888) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 105557948629050) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 936849886958714892) (lf 6107586627) (lf 6107586627)) (node (lf 3391803) (lf 882809992917844030) (lf 3391803) (lf 3391803))) (node (node (lf 85232590831888008332066826) (lf 8855247889082935050268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846777897163456660) (lf 1035947767908532314) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1892455) (lf 1044943975133790228) (lf 1892455) (lf 1892455)) (lf 3375481)) (node (node (lf 35736342700049) (lf 819749698637578284) (lf 35736342700049) (lf 35736342700049)) (node (lf 105015575691422) (lf 8191029983444245594120) (lf 105015575691422) (lf 105015575691422)) (node (lf 132507192074449) (lf 1071984264730230806) (lf 132507192074449) (lf 132507192074449)) (lf 94567328596012))))) (node (node (node (node (node (lf 90117) (lf 981879282806915083) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820304) (lf 1026915279751823404) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926222913568) (lf 828747002958528520) (lf 175926222913568) (lf 175926222913568)) (node (lf 141303419314353) (lf 7305631313796454940698) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 79174032212100) (lf 9329164346) (lf 79174032212100) (lf 79174032212100)) (node (lf 15637733541) (lf 98964100153396) (lf 15637733541) (lf 15637733541)) (node (lf 1477220814650114056) (lf 7453376393276635529224) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3293453) (lf 855785095276511268) (lf 3293453) (lf 3293453))) (node (node (lf 11879456905) (lf 1035926877187244056) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 105561169854522) (lf 16040468655) (lf 16040468655)) (node (lf 1826967) (lf 7674737324360576057356) (lf 1826967) (lf 1826967)) (node (lf 3309887) (lf 127556101013566) (lf 3309887) (lf 3309887))) (node (node (lf 711654513434574986) (lf 819740898920677404) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11437512784544503578662) (lf 8855464095949909688410) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 13208400242012121219110) (lf 1044949472692011028) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506553))) (node (node (node (lf 1597573) (lf 819754091852234763) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 94566053642284) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 7674566185375712411656) (lf 141300197630113) (lf 141300197630113)) (node (lf 16510632114) (lf 7674737332057157451802) (lf 16510632114) (lf 16510632114))) (node (node (lf 95118293082253) (lf 9329115208) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044936280432230564) (lf 1026919679543509044) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027415693) (lf 6124985642184786214924) (lf 14027415693) (lf 14027415693)) (node (lf 3326231) (lf 891813892429758502) (lf 3326231) (lf 3326231))) (node (node (lf 12013707411) (lf 8456192024) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 131948912312378) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 794715) (lf 7453205263087864905748) (lf 794715) (lf 794715)) (node (lf 3342663) (lf 7305793463174249873470) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397525) (lf 85770363158556) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651925142) (lf 126452293894246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135805189808295) (lf 7674566193072293806102) (lf 135805189808295) (lf 135805189808295)) (lf 131950455947275))) (node (node (node (lf 2483134469) (lf 98964099989515) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 1080958476622889004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 7453232278088559411208) (lf 13624729795) (lf 13624729795)) (node (lf 69826438225983) (lf 7231916398394055458848) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81605370723245044590002182) (lf 9060728928) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 864791190456238134) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 6493929530858903093260) (lf 6375989319) (lf 6375989319)) (node (lf 3227943) (lf 8781541983078813581350) (lf 3227943) (lf 3227943))) (node (node (lf 10537312389) (lf 119855223881752) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 8412697187890150195264) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401457250336) (lf 6494019607249497178132) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342673)) (node (node (lf 2214846491) (lf 8486484144393913319452) (lf 2214846491) (lf 2214846491)) (node (lf 12953559213) (lf 5534689829625983565832) (lf 12953559213) (lf 12953559213)) (node (lf 15973564586) (lf 7305676347593705472022) (lf 15973564586) (lf 15973564586)) (lf 131950455947288))) (node (node (node (lf 73735) (lf 100063611633675) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 1026919677798334516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543813) (lf 882806691161735176) (lf 15369543813) (lf 15369543813)) (node (lf 3326211) (lf 8781532972581023940640) (lf 3326211) (lf 3326211))) (node (node (lf 1187857) (lf 85768349646872) (lf 1187857) (lf 1187857)) (node (lf 846771849111306380) (lf 981884782781349942) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192783) (lf 1044925282898968588) (lf 62128917192783) (lf 62128917192783)) (node (lf 3260721) (lf 936849889374634032) (lf 3260721) (lf 3260721))) (node (node (lf 18143619768329) (lf 8486276978811053899804) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973740181) (lf 125351037239368) (lf 101716973740181) (lf 101716973740181)) (node (lf 195719848542276) (lf 1071957876316946452) (lf 195719848542276) (lf 195719848542276)) (lf 3162479)) (node (node (lf 14966579355) (lf 810742497369554988) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705583) (lf 5903633718300100444168) (lf 69823216705583) (lf 69823216705583)) (node (lf 16175194287) (lf 7305793441184017317910) (lf 16175194287) (lf 16175194287)) (lf 1026906486007955484)))) (node (node (node (node (lf 548871) (lf 94564442800139) (lf 548871) (lf 548871)) (node (lf 864779649745649808) (lf 864785691287486508) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691389105) (lf 8191047997842755108872) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153054011731804336) (lf 7305658335394219212826) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 614411) (lf 1026926274868150283) (lf 614411) (lf 614411)) (node (lf 15637880999) (lf 8486484157588052852788) (lf 15637880999) (lf 15637880999)) (node (lf 1486230763019452426) (lf 7674755336560062316552) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3244303) (lf 7674701308757696561188) (lf 3244303) (lf 3244303))) (node (node (lf 14027202705) (lf 864791188308672536) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 125351037042746) (lf 12819226791) (lf 12819226791)) (node (lf 14966907031) (lf 7305586274501646270484) (lf 14966907031) (lf 14966907031)) (node (lf 3440961) (lf 127556503666756) (lf 3440961) (lf 3440961))) (node (node (lf 981871590588432522) (lf 8486322014807327686684) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 101717107957911) (lf 1080983765390327898) (lf 101717107957911) (lf 101717107957911)) (node (lf 128108608643239) (lf 5903651740395191353366) (lf 128108608643239) (lf 128108608643239)) (lf 3416479))) (node (node (node (lf 1335435) (lf 864790093830291508) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 8855419034664868462636) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933327044768) (lf 6272631650169745866760) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121147447) (lf 7305649331493499338784) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246853) (lf 1026940571136852058) (lf 10537246853) (lf 10537246853)) (node (lf 1044936280432214152) (lf 1080962875072053300) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114362766885004) (lf 7010429357724455305228) (lf 114362766885004) (lf 114362766885004)) (node (lf 3195163) (lf 127555698212902) (lf 3195163) (lf 3195163))) (node (node (lf 801725406134829203) (lf 1035933474257109016) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16174686383) (lf 125352782102586) (lf 16174686383) (lf 16174686383)) (node (lf 69825498701915) (lf 6272631656766815633428) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490121) (lf 1044943977952362558) (lf 3490121) (lf 3490121))) (node (node (lf 103914386186389) (lf 8486367050803601473564) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115288719541) (lf 5903588682303826657288) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076870068535266164902) (lf 6493992586751244533782) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 98965106622488))) (node (node (node (lf 4630814725) (lf 864791193341919286) (lf 4630814725) (lf 4630814725)) (node (lf 12148056227) (lf 7084369478396991160372) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 8781397851398063046664) (lf 1613893) (lf 1613893)) (node (lf 1720444884026638398) (lf 882806692772347936) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1433745) (lf 125352379449355) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 864791192469504054) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 8781325796003048243212) (lf 14027448519) (lf 14027448519)) (node (lf 3162411) (lf 855785095679164458) (lf 3162411) (lf 3162411))) (node (node (lf 30238247673875) (lf 8053850136) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282405043) (lf 1026926274868412480) (lf 12282405043) (lf 12282405043)) (node (lf 6778806307) (lf 7305703368091958116372) (lf 6778806307) (lf 6778806307)) (lf 3318163)) (node (node (lf 2080595991) (lf 1035913683048071196) (lf 2080595991) (lf 2080595991)) (node (lf 12684992669) (lf 6124985639985762959368) (lf 12684992669) (lf 12684992669)) (node (lf 62129856897103) (lf 7305703369191469744150) (lf 62129856897103) (lf 62129856897103)) (lf 9060728856))) (node (node (node (lf 1122439) (lf 9060286522) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 98964502691892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027628456416746422278) (lf 999900281473581064) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 3514795) (lf 1044949473497317408) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 85769960259608) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 100064014630966) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 828755799320117260) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3424565) (lf 1044939578966261808) (lf 3424565) (lf 3424565))) (node (node (lf 1261025489527685128) (lf 6715425576528734748700) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 103916265447573) (lf 1080989262411497544) (lf 103916265447573) (lf 103916265447573)) (node (lf 195719848296484) (lf 7305793440084505690132) (lf 195719848296484) (lf 195719848296484)) (lf 3342703)) (node (node (lf 8191210140627843104918) (lf 810742498980167724) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372719) (lf 6493929528659879837704) (lf 106115691372719) (lf 106115691372719)) (node (lf 1080995317645164718) (lf 7453376400973216923670) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 85769960259595)))) (node (node (node (node (lf 286739) (lf 1026915282369413164) (lf 286739) (lf 286739)) (node (lf 105563922088080) (lf 8486367059599694495788) (lf 105563922088080) (lf 105563922088080)) (node (lf 141300197744817) (lf 6125039683181291503624) (lf 141300197744817) (lf 141300197744817)) (node (lf 974947) (lf 7305703371390492999706) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 105561572507659) (lf 1663115) (lf 1663115)) (node (lf 12416491657) (lf 1026919677798645812) (lf 12416491657) (lf 12416491657)) (node (lf 14698537163) (lf 8781587002582412951560) (lf 14698537163) (lf 14698537163)) (node (lf 3178773) (lf 1044949473765752868) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 100064014286872) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 8456306746) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794139) (lf 1044917586854330388) (lf 1794139) (lf 1794139)) (node (lf 3195205) (lf 999907981276201030) (lf 3195205) (lf 3195205))) (node (node (lf 2214830107) (lf 864776894657544220) (lf 2214830107) (lf 2214830107)) (node (lf 135802102669479) (lf 125352379449440) (lf 135802102669479) (lf 135802102669479)) (node (lf 135805324288199) (lf 7674539171474529533974) (lf 135805324288199) (lf 135805324288199)) (lf 3441023))) (node (node (node (lf 1597603) (lf 98962489376775) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 1035922479141093420) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 7305649318299359805448) (lf 5033730115) (lf 5033730115)) (node (lf 16577781943) (lf 7010510433512864399392) (lf 16577781943) (lf 16577781943))) (node (node (lf 385041) (lf 125351037239303) (lf 385041) (lf 385041)) (node (lf 10994466657705893576714) (lf 981884780365168694) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 7674512144379207122956) (lf 1695823) (lf 1695823)) (node (lf 3178785) (lf 1044939578295173158) (lf 3178785) (lf 3178785))) (node (node (lf 29139004497941) (lf 6443040792) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766673) (lf 8456699962) (lf 106114751766673) (lf 106114751766673)) (node (lf 12913288357932668928030) (lf 6494001592850987663380) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260747) (lf 1044943978355015748) (lf 3260747) (lf 3260747))) (node (node (lf 103914654638221) (lf 981870486714122268) (lf 103914654638221) (lf 103914654638221)) (node (lf 105565532897460) (lf 6493884492663606050824) (lf 105565532897460) (lf 105565532897460)) (node (lf 16175145189) (lf 1044925283570057238) (lf 16175145189) (lf 16175145189)) (lf 105562176487448))) (node (node (node (lf 13221568645) (lf 981884783653765174) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 8412535051706494795828) (lf 12148121765) (lf 12148121765)) (node (lf 11953940559313576148996) (lf 1044928581165465608) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 3187075) (lf 127555698163744) (lf 3187075) (lf 3187075))) (node (node (lf 1695883) (lf 126452897874022) (lf 1695883) (lf 1695883)) (node (lf 103915460059301) (lf 1035927976699035702) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 7305604284502109274124) (lf 14966972619) (lf 14966972619)) (node (lf 3309867) (lf 127555698245674) (lf 3309867) (lf 3309867))) (node (node (lf 10256632912558071889926) (lf 126451891093528) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388627) (lf 1026926276613275712) (lf 12282388627) (lf 12282388627)) (node (lf 15369789635) (lf 8781442893991406600212) (lf 15369789635) (lf 15369789635)) (lf 3514795)) (node (node (lf 6375596055) (lf 1026906485001322524) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244511) (lf 7231790284410349322248) (lf 35738356244511) (lf 35738356244511)) (node (lf 69826438291535) (lf 882806692101259286) (lf 69826438291535) (lf 69826438291535)) (lf 819740897712504839))) (node (node (node (lf 1122313) (lf 6442926087) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 8486367063997741006900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106338197510) (lf 7305766411889671651336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 3211529) (lf 7231871364596804927524) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 981879282806915096) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 1035927978309894198) (lf 4228243499) (lf 4228243499)) (node (lf 16174948559) (lf 1044931879968833548) (lf 16174948559) (lf 16174948559)) (node (lf 3424567) (lf 7453376415266868084784) (lf 3424567) (lf 3424567))) (node (node (lf 50031738724379) (lf 8043591149838238384156) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571348) (lf 131949851967560) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 127558718603428) (lf 8781532965983954173972) (lf 127558718603428) (lf 127558718603428)) (lf 3482023)) (node (node (lf 53328528777241) (lf 819749695013699628) (lf 53328528777241) (lf 53328528777241)) (node (lf 105565935550622) (lf 7305586267904576503816) (lf 105565935550622) (lf 105565935550622)) (node (lf 202317723713584) (lf 7674755344256643710998) (lf 202317723713584) (lf 202317723713584)) (lf 810742494416699403)))) (node (node (node (node (lf 1106053) (lf 1080958477897957420) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 94564443029548) (lf 2885984291) (lf 2885984291)) (node (lf 106115557105825) (lf 7010483398720960593928) (lf 106115557105825) (lf 106115557105825)) (node (lf 1666396739890462770) (lf 999900282681540634) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9887652990688889487364) (lf 125353654517832) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637881009) (lf 98964503003188) (lf 15637881009) (lf 15637881009)) (node (lf 1794251) (lf 5534689831825006821388) (lf 1794251) (lf 1794251)) (node (lf 3211543) (lf 7231916401692590342182) (lf 3211543) (lf 3211543))) (node (node (lf 3422740499) (lf 6442926104) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672337) (lf 119854821228602) (lf 62125695672337) (lf 62125695672337)) (node (lf 14899962058) (lf 6493974571253223391252) (lf 14899962058) (lf 14899962058)) (node (lf 3211591) (lf 127556906319946) (lf 3211591) (lf 3211591))) (node (node (lf 2214830101) (lf 1026906483658801180) (lf 2214830101) (lf 2214830101)) (node (lf 135802505322663) (lf 8456700000) (lf 135802505322663) (lf 135802505322663)) (node (lf 127008828350631) (lf 828750302432985110) (lf 127008828350631) (lf 127008828350631)) (lf 100064618266635))) (node (node (node (lf 1409359877) (lf 1026919677798285323) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 1026915281496997932) (lf 55528894275619) (lf 55528894275619)) (node (lf 6644359235) (lf 6494001586253917896712) (lf 6644359235) (lf 6644359235)) (node (lf 25233924214) (lf 1044926383752790048) (lf 25233924214) (lf 25233924214))) (node (node (lf 647179) (lf 8053850119) (lf 647179) (lf 647179)) (node (lf 11745452195) (lf 100063611666486) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 5903633720499123699724) (lf 7449747535) (lf 7449747535)) (node (lf 3195173) (lf 8781532975879558823974) (lf 3195173) (lf 3195173))) (node (node (lf 99516339626131) (lf 119853210615832) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 1080969471201968192) (lf 16174817457) (lf 16174817457)) (node (lf 6510338129) (lf 7453232284685629177876) (lf 6510338129) (lf 6510338129)) (node (lf 3211601) (lf 1044949476047454278) (lf 3211601) (lf 3211601))) (node (node (lf 846764701413228684) (lf 85769960620060) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1414164371814563866) (lf 7453115184498247565320) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16040681643) (lf 7674593214670058078230) (lf 16040681643) (lf 16040681643)) (lf 9060483096))) (node (node (node (lf 11074183301) (lf 100064887046198) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 864790088797077556) (lf 15369412773) (lf 15369412773)) (node (lf 15369543875) (lf 7674638242969750470664) (lf 15369543875) (lf 15369543875)) (node (lf 3252619) (lf 8781505950983259668512) (lf 3252619) (lf 3252619))) (node (node (lf 1433759) (lf 8456699915) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 981884780768084022) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 7305631306099873546252) (lf 16040845519) (lf 16040845519)) (node (lf 3522861) (lf 8781541985277836836906) (lf 3522861) (lf 3522861))) (node (node (lf 12282224791) (lf 774704901707366428) (lf 12282224791) (lf 12282224791)) (node (lf 169328347856916) (lf 119853210615880) (lf 169328347856916) (lf 169328347856916)) (node (lf 15504007331) (lf 909828289731313684) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 12819112095) (lf 85770363666460) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956079) (lf 8191020976244990836744) (lf 69823350956079) (lf 69823350956079)) (node (lf 110621361578709332299202606) (lf 127555698081814) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 85768349646855))) (node (node (node (lf 79791760533807327459983364) (lf 125351036928011) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 981883680853655604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 7305793433487435923464) (lf 40136939708425) (lf 40136939708425)) (node (lf 3326217) (lf 828759099465662500) (lf 3326217) (lf 3326217))) (node (node (lf 10805715085) (lf 94566456066072) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 981890277923356730) (lf 7449600047) (lf 7449600047)) (node (lf 1613973) (lf 127555697999884) (lf 1613973) (lf 1613973)) (node (lf 3440955) (lf 891817192172601406) (lf 3440955) (lf 3440955))) (node (node (lf 85232590957989897410068490) (lf 810733702887145500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499191) (lf 1080983764853325914) (lf 1499191) (lf 1499191)) (node (lf 56631493189671) (lf 8781541973183208931348) (lf 56631493189671) (lf 56631493189671)) (lf 3408249)) (node (node (lf 53328528744465) (lf 864785690750566444) (lf 53328528744465) (lf 53328528744465)) (node (lf 1581121) (lf 1044917586049024008) (lf 1581121) (lf 1581121)) (node (lf 132507192074417) (lf 6125039693076896153626) (lf 132507192074417) (lf 132507192074417)) (lf 864785690750451723))))) (node (node (node (node (node (lf 155653) (lf 981879286095626284) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 1080958476085575724) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421881) (lf 7231817306008113594376) (lf 106115691421881) (lf 106115691421881)) (node (lf 132506789224625) (lf 7305649328194964455450) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 106507) (lf 105562176553024) (lf 106507) (lf 106507)) (node (lf 12416589991) (lf 98964502806580) (lf 12416589991) (lf 12416589991)) (node (lf 1477224663142154248) (lf 7674737322161552801800) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3326221) (lf 891813892295540772) (lf 3326221) (lf 3326221))) (node (node (lf 14026940553) (lf 98964099989528) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 105561572507706) (lf 11745452199) (lf 11745452199)) (node (lf 2023623) (lf 1044943974596919308) (lf 2023623) (lf 2023623)) (node (lf 3350935) (lf 1071961177267748926) (lf 3350935) (lf 3350935))) (node (node (lf 8043492070650799079562) (lf 8043600157037493141532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437512784544503578646) (lf 1026940569861783642) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 13208400238163494748198) (lf 8781587009179482718228) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539321))) (node (node (node (lf 1204359) (lf 98959939239947) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 94566456295468) (lf 11476967587) (lf 11476967587)) (node (lf 7121298999747529801888) (lf 1044923083607244808) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2023543) (lf 1044943975536443418) (lf 2023543) (lf 2023543))) (node (node (lf 10537279629) (lf 9060728904) (lf 10537279629) (lf 10537279629)) (node (lf 1044931881714614408) (lf 1035926878395613236) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13624713357) (lf 6272559594774731063308) (lf 13624713357) (lf 13624713357)) (node (lf 3408153) (lf 909828290939273254) (lf 3408153) (lf 3408153))) (node (node (lf 10403111059) (lf 981890277923356696) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 8053850170) (lf 106114751783085) (lf 106114751783085)) (node (lf 745501) (lf 7674566191972782178324) (lf 745501) (lf 745501)) (node (lf 3408201) (lf 7674728344649111994430) (lf 3408201) (lf 3408201))) (node (node (lf 88521223397517) (lf 8043645193033766928412) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076626847213796245654) (lf 5460866824533992112136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076870068535266394278) (lf 1044923084546768918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9060679691))) (node (node (node (lf 4630618117) (lf 98965375615028) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 1080958477025542188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 7674593206973476683784) (lf 15235342531) (lf 15235342531)) (node (lf 1720444884563640414) (lf 7305703374689027883040) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187979) (lf 1080989263955099748) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 8412580088802280210486) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 7305586270103599759372) (lf 7449731143) (lf 7449731143)) (node (lf 3260711) (lf 828759099868315690) (lf 3260711) (lf 3260711))) (node (node (lf 12147990677) (lf 125351037239320) (lf 12147990677) (lf 12147990677)) (node (lf 3959857203) (lf 8855419045659984740416) (lf 3959857203) (lf 3959857203)) (node (lf 1859683) (lf 7231889370199221420052) (lf 1859683) (lf 1859683)) (lf 3162463)) (node (node (lf 2214846487) (lf 981870488727535644) (lf 2214846487) (lf 2214846487)) (node (lf 12953559197) (lf 5682263782215928414216) (lf 12953559197) (lf 12953559197)) (node (lf 15168258218) (lf 1044928582104989718) (lf 15168258218) (lf 15168258218)) (lf 8053260295))) (node (node (node (lf 188423) (lf 100064887242806) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1035926877187293236) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 891813890416492552) (lf 1630279) (lf 1630279)) (node (lf 3350935) (lf 7674737335355692335136) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 1026906483658555416) (lf 1140957193) (lf 1140957193)) (node (lf 846773498580074636) (lf 1026920777310273590) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62128917192777) (lf 828753600296828940) (lf 62128917192777) (lf 62128917192777)) (node (lf 3309873) (lf 127555698294832) (lf 3309873) (lf 3309873))) (node (node (lf 18143619751945) (lf 8855211860285916020764) (lf 18143619751945) (lf 18143619751945)) (node (lf 103915996995749) (lf 131948912312392) (lf 103915996995749) (lf 103915996995749)) (node (lf 195719848542244) (lf 7305766418486741418004) (lf 195719848542244) (lf 195719848542244)) (lf 3260783)) (node (node (lf 12819095703) (lf 8412526040109193527340) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705567) (lf 6051207670890045292552) (lf 69823216705567) (lf 69823216705567)) (node (lf 132507192058031) (lf 7674728322658879438870) (lf 132507192058031) (lf 132507192058031)) (lf 1026906486276390940)))) (node (node (node (node (lf 155659) (lf 94567328907308) (lf 155659) (lf 155659)) (node (lf 88521290514576) (lf 8043645201829859950636) (lf 88521290514576) (lf 88521290514576)) (node (lf 106115691389089) (lf 1044919785072312328) (lf 106115691389089) (lf 106115691389089)) (node (lf 1085498367650955440) (lf 828755800259641370) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1155211) (lf 1026926277485690944) (lf 1155211) (lf 1155211)) (node (lf 15637733513) (lf 8855419039062914973748) (lf 15637733513) (lf 15637733513)) (node (lf 1486237360290619402) (lf 1044946173351772168) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 3260687) (lf 1044939578160955428) (lf 3260687) (lf 3260687))) (node (node (lf 7674638256168252833928) (lf 100060390408216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 126450682888250) (lf 16040452263) (lf 16040452263)) (node (lf 16577716375) (lf 7453160227091591118868) (lf 16577716375) (lf 16577716375)) (node (lf 3473729) (lf 1071964475802632260) (lf 3473729) (lf 3473729))) (node (node (lf 1286173) (lf 8855256896282189807644) (lf 1286173) (lf 1286173)) (node (lf 105015777091751) (lf 119855224127578) (lf 105015777091751) (lf 105015777091751)) (node (lf 135805726957799) (lf 828747003898052630) (lf 135805726957799) (lf 135805726957799)) (lf 3359103))) (node (node (node (lf 1597579) (lf 98965106786356) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 981879284820557868) (lf 12013854883) (lf 12013854883)) (node (lf 9445602263833815416992) (lf 6493992579054663139336) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8523800679) (lf 7674584212968361459744) (lf 8523800679) (lf 8523800679))) (node (node (lf 11611119757) (lf 119855828107354) (lf 11611119757) (lf 11611119757)) (node (lf 1400875) (lf 98964503199796) (lf 1400875) (lf 1400875)) (node (lf 13960298636) (lf 7231790286609372577804) (lf 13960298636) (lf 13960298636)) (node (lf 3244315) (lf 1071957877524906022) (lf 3244315) (lf 3244315))) (node (node (lf 1220629) (lf 1080969471201902616) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 126451891093562) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701855) (lf 6493992585651732906004) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162443) (lf 1044949475510583358) (lf 3162443) (lf 3162443))) (node (node (lf 103914386186381) (lf 8855301932278463594524) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416639157) (lf 6051162634893771505672) (lf 12416639157) (lf 12416639157)) (node (lf 9076870067985174806694) (lf 7231862349700968775702) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 98965375057944))) (node (node (node (lf 9463472261) (lf 100060390408199) (lf 9463472261) (lf 9463472261)) (node (lf 15369281699) (lf 819754093060210740) (lf 15369281699) (lf 15369281699)) (node (lf 55530236715075) (lf 6494019600652427411464) (lf 55530236715075) (lf 55530236715075)) (node (lf 17248952513) (lf 891813892027105312) (lf 17248952513) (lf 17248952513))) (node (node (lf 1695889) (lf 125353654681700) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 981884780365283382) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966989007) (lf 6272586616372495335436) (lf 14966989007) (lf 14966989007)) (node (lf 3195179) (lf 891813892698193962) (lf 3195179) (lf 3195179))) (node (node (lf 30238650343447) (lf 8456503320) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 105561170116672) (lf 12148170915) (lf 12148170915)) (node (lf 6913024067) (lf 7453277320681902964756) (lf 6913024067) (lf 6913024067)) (lf 3408225)) (node (node (lf 4228112411) (lf 1080949679992864796) (lf 4228112411) (lf 4228112411)) (node (lf 864795044384964764) (lf 6493920521460625080328) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 62129856897071) (lf 7674638250666331865110) (lf 62129856897071) (lf 62129856897071)) (lf 774704906874748956))) (node (node (node (lf 1237127) (lf 4832313355) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 8043645206227906461748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 127555697967112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3547567) (lf 1044957170078826528) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 85770362912792) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 1026920778652483638) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540187664) (lf 1044928581433901068) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3473717) (lf 7305793455477668479024) (lf 3473717) (lf 3473717))) (node (node (lf 1261025489527668744) (lf 810733698726395932) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101716973625493) (lf 125352379449416) (lf 101716973625493) (lf 101716973625493)) (node (lf 125909316706469) (lf 7453367392674450538516) (lf 125909316706469) (lf 125909316706469)) (lf 3408241)) (node (node (lf 1318945) (lf 810742499382820908) (lf 1318945) (lf 1318945)) (node (lf 106115691372703) (lf 828744803935240200) (lf 106115691372703) (lf 106115691372703)) (node (lf 1974385) (lf 7674737329858134196246) (lf 1974385) (lf 1974385)) (lf 85771236081692)))) (node (node (node (node (lf 548883) (lf 1035922481355735084) (lf 548883) (lf 548883)) (node (lf 105563922071696) (lf 864785694508711980) (lf 105563922071696) (lf 105563922071696)) (node (lf 141300197744801) (lf 6272613635771236352008) (lf 141300197744801) (lf 141300197744801)) (node (lf 974899) (lf 855785094605422618) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 105562445430848) (lf 1155085) (lf 1155085)) (node (lf 15637880997) (lf 1035926877187604532) (lf 15637880997) (lf 15637880997)) (node (lf 1695947) (lf 1044957168468213768) (lf 1695947) (lf 1695947)) (node (lf 3195157) (lf 828755801064947750) (lf 3195157) (lf 3195157))) (node (node (lf 3422724115) (lf 105557411708952) (lf 3422724115) (lf 3422724115)) (node (lf 62125695688749) (lf 119853210615866) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376087579) (lf 8781325800401094754324) (lf 6376087579) (lf 6376087579)) (node (lf 3227973) (lf 127556637884486) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 85766739279900) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841255) (lf 125352782102624) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108608413863) (lf 6051252714582900473878) (lf 128108608413863) (lf 128108608413863)) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 98965106982964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1080958476085887020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570601027) (lf 7674584199774221926408) (lf 5570601027) (lf 5570601027)) (node (lf 2023607) (lf 7231871362397781671968) (lf 2023607) (lf 2023607))) (node (node (lf 647185) (lf 125353386082400) (lf 647185) (lf 647185)) (node (lf 10994520702000933650442) (lf 100062001053750) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 8191020978444014092300) (lf 5436465227) (lf 5436465227)) (node (lf 3244321) (lf 7305793449980110340134) (lf 3244321) (lf 3244321))) (node (node (lf 10182728842672787832836) (lf 125351037042712) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132504104607917) (lf 981890277923422272) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070927) (lf 828753600833699860) (lf 14967070927) (lf 14967070927)) (node (lf 3293515) (lf 1044949475913236548) (lf 3293515) (lf 3293515))) (node (node (lf 103914386137229) (lf 85768350007324) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576050203) (lf 828739306377019400) (lf 34638576050203) (lf 34638576050203)) (node (lf 131957033582820) (lf 828753600967917590) (lf 131957033582820) (lf 131957033582820)) (lf 9060286488))) (node (node (node (lf 10000375941) (lf 100062001020935) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 8486322028001467220020) (lf 11611185285) (lf 11611185285)) (node (lf 1459221259480481796) (lf 828759097586614280) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 3195139) (lf 7305766425083811184672) (lf 3195139) (lf 3195139))) (node (node (lf 1302663) (lf 126453166358630) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 1080963973643829302) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 828750301761896460) (lf 16040714443) (lf 16040714443)) (node (lf 3391789) (lf 7305766430581369323562) (lf 3391789) (lf 3391789))) (node (node (lf 10256632915856673923078) (lf 131949449314328) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 819754100241744018) (lf 1035933475465379904) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15369789603) (lf 855785094202769428) (lf 15369789603) (lf 15369789603)) (lf 3375461)) (node (node (lf 6375858207) (lf 1026906485403975708) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 7305577260705321746440) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826438291503) (lf 891813891356016662) (lf 69826438291503) (lf 69826438291503)) (lf 85765799510027))) (node (node (node (lf 40133852209157) (lf 9060483130) (lf 40133852209157) (lf 40133852209157)) (node (lf 12282290339) (lf 8855301945472603127860) (lf 12282290339) (lf 12282290339)) (node (lf 15503777987) (lf 7674701293364533772296) (lf 15503777987) (lf 15503777987)) (node (lf 3227913) (lf 7305658340891777351716) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 94564442800152) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 1080963974181027894) (lf 7449468971) (lf 7449468971)) (node (lf 16174948497) (lf 855785093665898508) (lf 16174948497) (lf 16174948497)) (node (lf 3522871) (lf 7674737344151785357360) (lf 3522871) (lf 3522871))) (node (node (lf 50031738740763) (lf 810733701276532764) (lf 50031738740763) (lf 50031738740763)) (node (lf 828761849185206420) (lf 8456699976) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 125909249589412) (lf 7453376399873705295892) (lf 125909249589412) (lf 125909249589412)) (lf 3359091)) (node (node (lf 53328528777233) (lf 819749696624312364) (lf 53328528777233) (lf 53328528777233)) (node (lf 105565935485086) (lf 7453160220494521352200) (lf 105565935485086) (lf 105565935485086)) (node (lf 202317723467824) (lf 8191291199919214952470) (lf 202317723467824) (lf 202317723467824)) (lf 94567060160556)))) (node (node (node (node (lf 1138821) (lf 94567060668460) (lf 1138821) (lf 1138821)) (node (lf 6644080675) (lf 1026915279751938092) (lf 6644080675) (lf 6644080675)) (node (lf 106115288670369) (lf 7231844327605877866504) (lf 106115288670369) (lf 106115288670369)) (node (lf 2023651) (lf 127555698114586) (lf 2023651) (lf 2023651))) (node (node (lf 9887652997286160605194) (lf 126452897726536) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15637815433) (lf 8486529193584326639668) (lf 15637815433) (lf 15637815433)) (node (lf 14698537163) (lf 5682263784414951669772) (lf 14698537163) (lf 14698537163)) (node (lf 3227927) (lf 7305703377987562766374) (lf 3227927) (lf 3227927))) (node (node (lf 5570224147) (lf 125351036928024) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 119855223881786) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14899962010) (lf 828750302298767380) (lf 14899962010) (lf 14899962010)) (node (lf 3227975) (lf 127557308973136) (lf 3227975) (lf 3227975))) (node (node (lf 2214830093) (lf 1035913683047759900) (lf 2214830093) (lf 2214830093)) (node (lf 135802505322647) (lf 1035953266674679908) (lf 135802505322647) (lf 135802505322647)) (node (lf 135805726941383) (lf 7010483406417541988374) (lf 135805726941383) (lf 135805726941383)) (lf 9060286475))) (node (node (node (lf 2483101701) (lf 1035926879402246196) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338053) (lf 8855473077860397006892) (lf 29140078338053) (lf 29140078338053)) (node (lf 13356277955) (lf 828753600028393480) (lf 13356277955) (lf 13356277955)) (node (lf 3080313) (lf 7010528447911373914144) (lf 3080313) (lf 3080313))) (node (node (lf 385055) (lf 9060679776) (lf 385055) (lf 385055)) (node (lf 783720904639398026) (lf 100064014319670) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 6051207673089068548108) (lf 5302214727) (lf 5302214727)) (node (lf 3227941) (lf 7453376409769309945894) (lf 3227941) (lf 3227941))) (node (node (lf 10537312403) (lf 1026940568519524376) (lf 10537312403) (lf 10537312403)) (node (lf 16174686353) (lf 105561169920064) (lf 16174686353) (lf 16174686353)) (node (lf 6510338081) (lf 7674593213570546450452) (lf 6510338081) (lf 6510338081)) (node (lf 3244369) (lf 1044957172628963398) (lf 3244369) (lf 3244369))) (node (node (lf 846763051944411276) (lf 85770363273244) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414162721943142426) (lf 7674476113383164837896) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15235375275) (lf 1044926383081701398) (lf 15235375275) (lf 15235375275)) (lf 9328918552))) (node (node (node (lf 13221666949) (lf 1026920777309929483) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 98960878813236) (lf 15369281669) (lf 15369281669)) (node (lf 1876165) (lf 1044931879700398088) (lf 1876165) (lf 1876165)) (node (lf 3285391) (lf 7305793446681575456800) (lf 3285391) (lf 3285391))) (node (node (lf 1695903) (lf 810733698323546136) (lf 1695903) (lf 1695903)) (node (lf 846773498580123812) (lf 8412697182392592056374) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 7453205258689818394636) (lf 1712209) (lf 1712209)) (node (lf 3178801) (lf 855785096081817648) (lf 3178801) (lf 3178801))) (node (node (lf 819742003734659206) (lf 774704902646890524) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1387137825643986964) (lf 1026940568519524424) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1859779) (lf 936849887495585812) (lf 1859779) (lf 1859779)) (lf 3539301)) (node (node (lf 14966595743) (lf 7084360466799689891884) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956063) (lf 1044916486537379848) (lf 69823350956063) (lf 69823350956063)) (node (lf 13503584176538181550126) (lf 1071957876451164182) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 85770967449628))) (node (node (node (lf 9740205138888510980100) (lf 125353654517818) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 98962489540660) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 7674728314962298044424) (lf 44535120453641) (lf 44535120453641)) (node (lf 3178765) (lf 7231916400593078714404) (lf 3178765) (lf 3178765))) (node (node (lf 11879456909) (lf 981883680853491736) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 105559559241786) (lf 11879702699) (lf 11879702699)) (node (lf 1605780) (lf 7305766414088694906892) (lf 1605780) (lf 1605780)) (node (lf 3473723) (lf 909831590682116158) (lf 3473723) (lf 3473723))) (node (node (lf 87421711769747) (lf 810733703289798684) (lf 87421711769747) (lf 87421711769747)) (node (lf 30239992635415) (lf 119854821277786) (lf 30239992635415) (lf 30239992635415)) (node (lf 61029808136231) (lf 7674755343157132083220) (lf 61029808136231) (lf 61029808136231)) (lf 3424633)) (node (node (lf 53330676293657) (lf 94562832302124) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 8781325793804024987656) (lf 35738356162593) (lf 35738356162593)) (node (lf 141303419363537) (lf 828750302701420570) (lf 141303419363537) (lf 141303419363537)) (lf 94562832187399))))) (node (node (node (node (node (lf 286725) (lf 94564442800135) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 94566053527596) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421873) (lf 7305604282303086018568) (lf 106115691421873) (lf 106115691421873)) (node (lf 141303419117745) (lf 828753601236353050) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 221195) (lf 105557948629003) (lf 221195) (lf 221195)) (node (lf 15637815463) (lf 981883681256456244) (lf 15637815463) (lf 15637815463)) (node (lf 1477224663142137864) (lf 1044943974328483848) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 3162383) (lf 936849888569327652) (lf 3162383) (lf 3162383))) (node (node (lf 11879587985) (lf 98964502642712) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 119852807815226) (lf 12819226795) (lf 12819226795)) (node (lf 1630359) (lf 6124994653782087483412) (lf 1630359) (lf 1630359)) (node (lf 3375425) (lf 891820490707484740) (lf 3375425) (lf 3375425))) (node (node (lf 981871590655615114) (lf 819740900531290140) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11437512780695877238806) (lf 1026940570264436826) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 131407277777123) (lf 1044957169273520148) (lf 131407277777123) (lf 131407277777123)) (lf 3187075))) (node (node (node (lf 1335431) (lf 98965375107124) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 981879283209945132) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545776) (lf 8781370829800298774536) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8523817079) (lf 828752502127362080) (lf 8523817079) (lf 8523817079))) (node (node (lf 11611021453) (lf 119853210615815) (lf 11611021453) (lf 11611021453)) (node (lf 1044936279761125512) (lf 1035926878798266420) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14027366541) (lf 6493920523659648335884) (lf 14027366541) (lf 14027366541)) (node (lf 3424537) (lf 936849888703545382) (lf 3424537) (lf 3424537))) (node (node (lf 12013723795) (lf 105559559241752) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 8456503354) (lf 132503030849709) (lf 132503030849709)) (node (lf 794653) (lf 1044923084412551188) (lf 794653) (lf 794653)) (node (lf 3424585) (lf 1044942878440718398) (lf 3424585) (lf 3424585))) (node (node (lf 103914654638235) (lf 864776896805077020) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361651826838) (lf 5534653800828964536328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8781695141208057757862) (lf 6125057705276382412822) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 85770966892568))) (node (node (node (lf 2483200005) (lf 98964502642699) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 94566456688684) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15235375299) (lf 8191102041038283653128) (lf 15235375299) (lf 15235375299)) (node (lf 1720444884563640382) (lf 1044931881311010848) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187975) (lf 1080989264223535204) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 8486367065097252634678) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 7674521151578461880332) (lf 7449862223) (lf 7449862223)) (node (lf 3309863) (lf 7231916403891613597738) (lf 3309863) (lf 3309863))) (node (node (lf 12147925125) (lf 126450683084824) (lf 12147925125) (lf 12147925125)) (node (lf 3557187603) (lf 981890279936835648) (lf 3557187603) (lf 3557187603)) (node (lf 6913040483) (lf 828759098391920660) (lf 6913040483) (lf 6913040483)) (lf 3244383)) (node (node (lf 4228128799) (lf 981870489130188828) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 5903624711100845686792) (lf 12685058221) (lf 12685058221)) (node (lf 1957999) (lf 828759098526138390) (lf 1957999) (lf 1957999)) (lf 9060679704))) (node (node (node (lf 319495) (lf 100064887291958) (lf 319495) (lf 319495)) (node (lf 30239724199971) (lf 1080962874132086836) (lf 30239724199971) (lf 30239724199971)) (node (lf 56629748359235) (lf 909828288926007304) (lf 56629748359235) (lf 56629748359235)) (node (lf 3449251) (lf 1044943975939096608) (lf 3449251) (lf 3449251))) (node (node (lf 2214731789) (lf 1035913683047514136) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 1080963973644025910) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 7231871351402665394188) (lf 53331750363153) (lf 53331750363153)) (node (lf 3375413) (lf 7305766433879904206896) (lf 3375413) (lf 3375413))) (node (node (lf 1261025489527685140) (lf 774704905868115996) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103915996995733) (lf 8053850184) (lf 103915996995733) (lf 103915996995733)) (node (lf 1603336999258325028) (lf 7674701299961603538964) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 14966579351) (lf 8486313016404165951532) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 6124994647185017716744) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16040911055) (lf 1044942875756363798) (lf 16040911055) (lf 16040911055)) (lf 1035913685262712860)))) (node (node (node (node (lf 286731) (lf 1026915282100977708) (lf 286731) (lf 286731)) (node (lf 105563922088092) (lf 864785692898099244) (lf 105563922088092) (lf 105563922088092)) (node (lf 141300197744825) (lf 8781343808202534502408) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153054011731607728) (lf 7305676349792728727578) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1269899) (lf 1035933476472012864) (lf 1269899) (lf 1269899)) (node (lf 11879620745) (lf 981883682867068980) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 8191291192222633558024) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3293455) (lf 7674728330355460833316) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 1026920777309929496) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 131948912115770) (lf 16040583343) (lf 16040583343)) (node (lf 16577519767) (lf 7674521155976508391444) (lf 16577519767) (lf 16577519767)) (node (lf 3522881) (lf 909835988728627270) (lf 3522881) (lf 3522881))) (node (node (lf 18143888236565) (lf 819740902141902876) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091735) (lf 1035953265466703968) (lf 105015777091735) (lf 105015777091735)) (node (lf 131407277777095) (lf 7010456384819777716246) (lf 131407277777095) (lf 131407277777095)) (lf 3383707))) (node (node (node (lf 1335443) (lf 98965375221812) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 981879285223211052) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 828752500516749320) (lf 1597507) (lf 1597507)) (node (lf 8523800631) (lf 1044925284241145888) (lf 8523800631) (lf 8523800631))) (node (node (lf 6346382602072256233604) (lf 119854821228555) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 864791188308705334) (lf 32438747504683) (lf 32438747504683)) (node (lf 13557596300) (lf 7305577262904345001996) (lf 13557596300) (lf 13557596300)) (node (lf 3277083) (lf 7305766428382346068006) (lf 3277083) (lf 3277083))) (node (node (lf 29138736029715) (lf 105561169854488) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686289) (lf 126452293746746) (lf 11879686289) (lf 11879686289)) (node (lf 12913153249393756454942) (lf 7305649324896429572116) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195211) (lf 1071984267414585406) (lf 3195211) (lf 3195211))) (node (node (lf 88521223348365) (lf 864776898415689756) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526455) (lf 6124949611188743929864) (lf 12953526455) (lf 12953526455)) (node (lf 15638257893) (lf 7305649325995941199894) (lf 15638257893) (lf 15638257893)) (lf 100064618266648))) (node (node (node (lf 10000343173) (lf 100064618414134) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499043) (lf 8043600170231632674868) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530236715013) (lf 828755799051681800) (lf 55530236715013) (lf 55530236715013)) (node (lf 17248944320) (lf 936849888300892192) (lf 17248944320) (lf 17248944320))) (node (node (lf 1302667) (lf 125352782102539) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 100062001168438) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 828747003226963980) (lf 16040730831) (lf 16040730831)) (node (lf 3244331) (lf 936849888971980842) (lf 3244331) (lf 3244331))) (node (node (lf 84022336846697872777953286) (lf 125352379449368) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 105561572769856) (lf 12148170899) (lf 12148170899)) (node (lf 15504023779) (lf 7674638249566820237332) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 6375596059) (lf 85769960816668) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 828743704423596040) (lf 1564735) (lf 1564735)) (node (lf 69826572574799) (lf 1044931880639922198) (lf 69826572574799) (lf 69826572574799)) (lf 810733703893778460))) (node (node (node (lf 1368199) (lf 9328721978) (lf 1368199) (lf 1368199)) (node (lf 10847144912192639614982) (lf 864790090944610356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736542807803314182) (lf 1071957875511640072) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 3383707) (lf 1071984265401319456) (lf 3383707) (lf 3383707))) (node (node (lf 3288473609) (lf 810742494416699416) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 1026920779055136822) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473473078771728) (lf 828759097855049740) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3522869) (lf 7674728336952530599984) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 7084360458003596869660) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 125352782102600) (lf 103915996881045) (lf 103915996881045)) (node (lf 128108474179749) (lf 7674728321559367811092) (lf 128108474179749) (lf 128108474179749)) (lf 3441009)) (node (node (lf 53328528793625) (lf 819749694074175532) (lf 53328528793625) (lf 53328528793625)) (node (lf 864796144030826654) (lf 7010438362724686807048) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 62129856716849) (lf 8191246163922941165590) (lf 62129856716849) (lf 62129856716849)) (lf 85771236130844)))) (node (node (node (node (lf 548899) (lf 1035922481624170540) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 864785694911365164) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 6493974564656153624584) (lf 106115557171377) (lf 106115557171377)) (node (lf 811059) (lf 891813891624452122) (lf 811059) (lf 811059))) (node (node (lf 80999653353768227677749252) (lf 9060483144) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637717129) (lf 1080962874132398132) (lf 15637717129) (lf 15637717129)) (node (lf 14698504387) (lf 8781650052977196253192) (lf 14698504387) (lf 14698504387)) (node (lf 3227925) (lf 7305676356389798494246) (lf 3227925) (lf 3227925))) (node (node (lf 5570207763) (lf 4832313368) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446959) (lf 1026940568519524410) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232909840411) (lf 6493947549655459119124) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342661) (lf 1071965575314260038) (lf 3342661) (lf 3342661))) (node (node (lf 1946378261) (lf 981870486714007580) (lf 1946378261) (lf 1946378261)) (node (lf 105015642841239) (lf 126451891093600) (lf 105015642841239) (lf 105015642841239)) (node (lf 131407143526599) (lf 6125039690877872898070) (lf 131407143526599) (lf 131407143526599)) (lf 9059893259))) (node (node (node (lf 1089541) (lf 98962489376779) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 94566053838892) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 1044925282630533128) (lf 5033746499) (lf 5033746499)) (node (lf 25233924214) (lf 7305658338692754096160) (lf 25233924214) (lf 25233924214))) (node (node (lf 253963) (lf 126452897726560) (lf 253963) (lf 253963)) (node (lf 11745468587) (lf 1026920777309962294) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 1044916486805815308) (lf 5436465223) (lf 5436465223)) (node (lf 3277089) (lf 7674728331454972461094) (lf 3277089) (lf 3277089))) (node (node (lf 10182836929063844724740) (lf 8053653528) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 132503030833297) (lf 105559559307328) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967070879) (lf 7231871355800711905300) (lf 14967070879) (lf 14967070879)) (node (lf 3342667) (lf 1071984267817238596) (lf 3342667) (lf 3342667))) (node (node (lf 720662262378037388) (lf 1026906483658915868) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414164371814629418) (lf 7231754255613330292744) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16040878283) (lf 7231871356900223533078) (lf 16040878283) (lf 16040878283)) (lf 119855827861528))) (node (node (node (lf 11074117765) (lf 100064618610742) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 819754096281436212) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 7231916385199915925512) (lf 1614019) (lf 1614019)) (node (lf 3219847) (lf 7674701306558673305632) (lf 3219847) (lf 3219847))) (node (node (lf 1433735) (lf 131950456012912) (lf 1433735) (lf 1433735)) (node (lf 103915460059277) (lf 100063611781174) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972615) (lf 7010483400919983849484) (lf 14966972615) (lf 14966972615)) (node (lf 3440941) (lf 1044939578563608618) (lf 3440941) (lf 3440941))) (node (node (lf 10256632915856606773254) (lf 8456699928) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1482805) (lf 1035933475868033088) (lf 1482805) (lf 1482805)) (node (lf 1892579) (lf 882806691967041556) (lf 1892579) (lf 1892579)) (lf 3391845)) (node (node (lf 10805829787) (lf 1035913684256079900) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211743) (lf 7453151213295266594824) (lf 35738356211743) (lf 35738356211743)) (node (lf 13503521126143398363182) (lf 936849887629803542) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 85770967253020))) (node (node (node (lf 40133852274697) (lf 6442926091) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282355879) (lf 864790092555223092) (lf 12282355879) (lf 12282355879)) (node (lf 1035941177349128326) (lf 8191210127429340741640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3260681) (lf 828755800930730020) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 1035922479140667416) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 100064014827574) (lf 4228243495) (lf 4228243495)) (node (lf 131955422773392) (lf 891813890684928012) (lf 131955422773392) (lf 131955422773392)) (node (lf 3359035) (lf 1044943977012838448) (lf 3359035) (lf 3359035))) (node (node (lf 85231410240267290920763402) (lf 8412526031313100505116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 846776247694688404) (lf 1026940568519573594) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 127558718357668) (lf 7674737328758622568468) (lf 127558718357668) (lf 127558718357668)) (lf 3252619)) (node (node (lf 53330676293661) (lf 819749698234925100) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144030826654) (lf 7674521149379438624776) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141303419363561) (lf 1044949472826228758) (lf 141303419363561) (lf 141303419363561)) (lf 94561892663307)))) (node (node (node (node (lf 1204357) (lf 94566053412875) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1035922479140896812) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695665) (lf 7305631303900850290696) (lf 141300197695665) (lf 141300197695665)) (node (lf 2023603) (lf 7305793443383040573466) (lf 2023603) (lf 2023603))) (node (node (lf 9887652997285959254020) (lf 131950455947336) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15637880969) (lf 8855464075059188760628) (lf 15637880969) (lf 15637880969)) (node (lf 14698504387) (lf 5903624713299868942348) (lf 14698504387) (lf 14698504387)) (node (lf 3277079) (lf 855785095410728998) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 131948912001048) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 125351037239354) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122060489179290) (lf 7010483405318030360596) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260743) (lf 127558248497246) (lf 3260743) (lf 3260743))) (node (node (lf 1946329101) (lf 1080949679992553500) (lf 1946329101) (lf 1946329101)) (node (lf 7010591510958326464662) (lf 125352782266468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135805726941351) (lf 7231844335302459260950) (lf 135805726941351) (lf 135805726941351)) (lf 9060483083))) (node (node (node (lf 4630585349) (lf 1080962875944468532) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 1035922480349102124) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 7231871349203642138632) (lf 13624713411) (lf 13624713411)) (node (lf 2105533) (lf 1044928582776078368) (lf 2105533) (lf 2105533))) (node (node (lf 647199) (lf 8053850123) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 864791188845625398) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 6124994649384040972300) (lf 6375989323) (lf 6375989323)) (node (lf 3162407) (lf 7674737338654227218470) (lf 3162407) (lf 3162407))) (node (node (lf 12147925139) (lf 1035947767908483096) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827497320592) (lf 105561572573248) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332689952801) (lf 1044926382947483668) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260753) (lf 1071984267951456326) (lf 3260753) (lf 3260753))) (node (node (lf 846764701413179532) (lf 981870487116922908) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11584834533905444192282) (lf 1044912088490803208) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15973761226) (lf 6494019608349008805910) (lf 15973761226) (lf 15973761226)) (lf 125353386082328))) (node (node (node (lf 13221798021) (lf 1035927978913873974) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 981883680853540916) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613957) (lf 8781442887394336833544) (lf 1613957) (lf 1613957)) (node (lf 3293443) (lf 7674728328156437577760) (lf 3293443) (lf 3293443))) (node (node (lf 1695919) (lf 85765799510040) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 8855419040162426601526) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 1044923083875680268) (lf 53331750412361) (lf 53331750412361)) (node (lf 3211569) (lf 882806693846089776) (lf 3211569) (lf 3211569))) (node (node (lf 18143619768341) (lf 8043555121041219354652) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347742228) (lf 1080983764853276744) (lf 169328347742228) (lf 169328347742228)) (node (lf 1859747) (lf 999900282278887444) (lf 1859747) (lf 1859747)) (lf 3359079)) (node (node (lf 10671579287) (lf 810742495758942252) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148527) (lf 8781316786604770230280) (lf 34638576148527) (lf 34638576148527)) (node (lf 16175194343) (lf 7305766419586253045782) (lf 16175194343) (lf 16175194343)) (lf 85768349646859))) (node (node (node (lf 9740205143286557491204) (lf 126452897726522) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 1026919677798449204) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 1044942874816839688) (lf 44535120437257) (lf 44535120437257)) (node (lf 3195149) (lf 7305703376888051138596) (lf 3195149) (lf 3195149))) (node (node (lf 14026940557) (lf 98962489376792) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 1026926274868150330) (lf 11879702695) (lf 11879702695)) (node (lf 1827015) (lf 1044939576550342668) (lf 1827015) (lf 1827015)) (node (lf 3522875) (lf 936853188446388286) (lf 3522875) (lf 3522875))) (node (node (lf 120407194837147) (lf 819740897981153308) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 119855223930970) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427854647335) (lf 1044946174157078548) (lf 65427854647335) (lf 65427854647335)) (lf 3449251)) (node (node (lf 87045020344130017658339344) (lf 981879282807029804) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028272) (lf 5903651732698609958920) (lf 175926223028272) (lf 175926223028272)) (node (lf 132507191877809) (lf 7010483408616565243930) (lf 132507191877809) (lf 132507191877809)) (lf 94567060275244))))))
set_option maxRecDepth 524288 in
private def p31429 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4440af814ea16b023c0f190b0a05f07640704fc7a05e0ad27acc0531eb1030e06185ef1f8d09b6033826c8d1b1a3406150b38086404e0739012a163042c857c4cd01c142b6808809aa15725fc1ec8992a1530ca4070469988fa4252349c6990f0e1a4c09a508581123fd2343c0c3210a1a1a853c7190ce14296031808b0cca422a344c0c30e5e1a22851c08d012612b2829d0530409428621b848e9fe73fcc061509f85e23f3284dc10b2135427638d872f8f121cba84dc09105fa038238ec06301861a1c3c3867100fa001c7e7468b81861a1c34587870eee19c438e807b001211aa849c0c30d0e1a2c3c387770ce21c74849846a87330e641fc50998e7213aa84bc06f05fe0382847c1cd010e423a84ac5ef09d9424e004807ca1230dfc7ec508f82320dfc7fa508d8072026a845c4b500c610dc23e846c8d231a44061508981861a1c3c3867100f9421e031816302a1419629f9064a10b1e1c39c84eca1071a1c0614fc79f8e0c8a840c47d09d53f3e7e7826ca0ff051427e507d812e413e82786c6a0ef018c83b507b8cea1b8283cc0ed0103018c0405077807a01e283ac16301da0bac7ec507380c63f92838c3fd0645400e29f84f09fb3018c801874b0d8e09ac00980071fb1400e03186790d42400a7f9cff304e141be1ea8ab287d3190c1f4506d8d3a1ab2244c0190186122432a46d38e961b4a38ac7770e2941ae11282e0a0d3047c81947238e0a1c8a808d0110185419e34480c28caf0ed4061865702ed3d8e0618f6309d5419606184f11ec73d8c34350639f3e100a830d02d03fd417e03180e5012e01ec82ec6750d01416e0f0905986020fd2158c0890561415e1ea83fea0ab1e4437cc78b0df1414e34e86b48da31d9c36850518e861c14342504f8e961a0a7cfc77d0e15198633087428cbf1d2c32f46f79f3e1bda3bec77f0ef91a3e34780c2a09b0d141ad504b87fe3e967d286f6a08708dc82150499f620d62823c34506b141160f083f8a0870d64820c6ef0e221e147a4503f8c4e408281ec34907c20ee27f5c0fb1fd540ee1a283b90cdf19bc37b5039899e038281bc4db0a7140d61c783f89fdf03e47f74fc38192033c7e1503380da07941c7815ca04f0d148135031856640be06184890d991b2e3c386ca8d871ddc361502d8d6a19d63bb8674a037019c80d502b82c607fa7fac06501863fd40ab50298dba0c8a813c359045e0ee2812c78f0ded408e04282c7013540867d88638a03f1b347fe8320a03b013c7b4501b807601e233fc7890cfd3f267e48320a0130224033821f20120acc80cc6c1202f1e243664ff39fe61b0a80ac0672011404e0e1819101860264808c6870f0e19f27f7c08d009a02ba35fc04d009e06f2332c7230cc3030c33286908ca71afc36386530cc219c43908feea01f1a2c0614fef9fde01f2806c7770e39402e363874b0e41402610f826ca00f10dc23950058212084a801c079000a053a800c097063a3ffe33f8ffd8f121b7a7fdc0931ff313240704ff79fea030a7f8cff101851a763bb869c9feb1a747f9c7770d153fc63468f75029d1b9633086e49fdf00242364fed88b215c27f5c08d035e3f0a7f4c7870d313f760328fdc9fcf019401e80ed02c63f9603c8fc581863f143384fe38ece1aba7eacfd50d7d3f860e5814e8e671e1c35f46ab8f121aaa38cc7870e3119760bc80c30caf1aac244c7890d11002e0bc86ab0d5e195c32e86890e66030c00584889fbf1acc1004187811e061a7eec1190cb7030c345865b0d3a05427edc11f02b91a7e34f87670d893f660a780791faf1a647eac7870ce13f4e3c486949fa319843634fcf8d8e030c330868e8317023c0c54fcd843e09aa0c5c12503153f2e18e8fc981863f1e36e8fc58f0e1a1a7e1c055015d3f06064877181960fe2334c6690ee13e6622e85709e9b096c7c246f5811e062a1f9c6271e990fc61f980db07e119b633686f4845f3e6437b422d845a08bc3114f91878a3e427dfc78d1f453ef63138fb70f1b19bc3c64fbb814a12c27dcc6290c6d3ede31386489f2f3e5c37b4fb5868a3ece31d835b1f631dec374c78b0dd1199e3be86670e160ffa337c66f0ef218ea7d7c3c90c813eb61a583729f5704b41ad4fa98c4e18ea7d3cf6f00693e9633787069f4718bc3244fa183fa10027cfc66f0e0e10027cec401070a1c1c378c78f0de11bae37584010cce1c2a7cdc78d1f331e3c37346a986860d6a335c66b0d513e5e3c787789f2b199c37983849f271dfc3754f91841202940dd4f8f860e0af27c6c49b09513e2e3be877f0e9d3e2631783d907050b4e11282d305793e1e285812a9f0b0ec47c1c3c106e13e0635f87870db93dfe06480cd0a711c063c387009efb0f0c3204f7b819a03741064f7980e218c423b4f778e3e3dd63b3869e9ee711dc2c9c5890b26188a7b8c0d301b200d27b7c2270452188a7b6c06b0212020a7b5c4db01c13da60808f6780d6020a3a2c7870e89085606380d50421083e10a80c9041d3d9626684f69ec71e1c39c4f61860617aa7afc4cb1ebb01c421e84769eb7077426685389eb301ac08280829eaf0f2c3204f55878a19027a9c22b05793d4631c85651e9f1dec3abc78b0ead3d3631c86470ef23d2e3c7878c9e9318ac31d4f478c7618541ac4f45863217d27a1c34907a20eda7a0c22b060a09ea164c3190591) (ReplayFast.packedGroup 6 0x46b62508cb0a357044408c8c9ca35304a437a51a780f219cc33f87628cb7019432d51a580be00d28d1c3330786029c17046cd886610c477942b185d20c7436682b0a3430ba410d82c10565467e163809b1fff3ffc190519d8bde0c8a8c5c4d12315344668884ff1a153fde0e28ff702a9466e1a583c906e546660f0830707dd465e7c9870a9f7f0f847df5195815a06fa8c9c5470ac94646196842ca31f094c1b8518d8ac615142df518b888611da8c4c6ef06b1461e30b8562a30b0f541dd51798c4e154424d851b22f216fa8c1c45d09f9460631a8510a2ff18d41d1517d8c9a0cec305517b8782096c1bc51798b8e14a4322517786860f641c25175878219028b9c34b06e945c624d8520a2df11742ba516d8242060a8b5c6fb1f2641328b4c5510b7d459e24d851aa2cb18fc30451638c9a0cec2165161860e0fd28afc64d0c8145762258562a2b7050c27e51598aaa154c01a51579f3e10028aac14506ed454e2a88572a2a30d141de514f865a109a8a6c77d0c75452e1a483e1077d41161839044a293019c390900d1fa2403c007826ca28f022c2608752a28b023407d80e0a287042410851418cfe1c6a236c46d214e01f289fd13f17de07545fc513f83a2074c63b513d83ba0424857477580ca1dd47bb8156a2773fa433e51398aae16fa66ed0a700f52eee5dd8c2101ca33725ddc0ed01ce2eea89bc125217114d629a851aa26b077c0928182a2670cfc2fd82a6a26304a40c1512f83a20dfc0a7512d81d6011404d512b81d21a6c894c67f0135407e160821b203d449e32f826ca24b02b40dd50c78abe431a2cec5970b3a188a891c301067d44862228622a23f1c8c235465781120bcc32b511d87920dc27e3c08905e60ed47e34423835e083c20dc4230836190288dc4cb08ed437e20890de9fab086483b8fd504d544661a58370a22f12e43a9511580da07940704417882e1902838d07100f5444e0f3815ca223102c1f74fdf9fd23f7a887c5510ae14376178821f0112019c80786c321b944363508fd1213d442e33e8098a2130cb47f7502f80da40ba883c6070c814416072803900f1440e30284f682ef0ed40e68176a2030c040f490b09ed707a47b5508384360acc8418244a1ff17ac87ec5570b8943ee218846a8bc3178407050d389b6434a87cc39d072e188a7b5c30f1ed543de2a885c48b53155c2d4502da05a080287ad07100f143ce1a283b6a1e343bc07d84f6a1df180432050ed819603241fa50eb8ce242fa874c40f0c81439e3a98fdea1cb07a4843506d82a241b40bc50e38e921762870c5c50aa2157c13150df83b60fd286ec26b21b70dec1f750d99ede098a86bc67500f943562b782a8a1a70c3c2f54435886a158a80fc2e9203e0aca868c1b3015d433e84f869f1fc143361fd83eea16f19d403c50ad80761a5634a8078a14b1a5c09a50a19fae01e2220c4410c45423e0e78752a11b01e47eb8fe0a10f0c3c1fb50838d7a1b3a83ac2eb200303a402182c7200141c6339905f8cfe026281dc6350741402685e8212874f1b0c135439f873e187c1d35007839e3f72005c08b0015400604290008d8f02143635003810a42b27e7c0671f9d3fce0338ff29fcf18ac81d4f7380e23dca34cc0f70d311e3e25e90a48ca701a4329478b838a3f9a041c06d01051e2625c90028f0f0bb4838477f811642823bbc2f7211d1dd625f90068ee7021482f476b838a42da3b4c1c5210d1d9e0e290748ec70214846476185e2402203ec06300f901e6031807880ff018c03f407b80c601ea0bbc08702ed09ae033826a8137021404d409f810a027a159c089056505e6043817882f7021c0bd446f80d211ba236c06908d9025e04280968917022c245446b80d211aa239c06908e511c6034847084df019c137427380ce09ca138c06704e1055e032815682a301940a8415380ca054a0aac06502a9053e032814e891b022c2464099810a026204ec08501390ad604482b4891f022c24747278efe1c9a379c77f0de51a9e3bf86a68eb31dfc3ac46d58f161b52358c78b0d6119663bb86588d7b1ddc35e46978eee1a5a3a9c787210519463c386508e5b1e1c3b147118f0e1cb2387c7110e1d1bfe38886fe8ddf1c4437746db8e221b6a3a8c7530ea11cae3a9872a8ebf1dcc3b047298ee61ca23adc7730eb5186e3c7861a8e971e3c3af47058e0a1daa3a1c7050e851c5e38287168e931d2c3b447138ece1d2235bc7670d6d19563c486548d771e2438946638f121aea30dc7750c35006633180188cb3196400c46558caa0062328c65100314186076806320c10f9e1da81cd05e60f9a84fc067213d3f8608c80651fc13e3e0488f8e85a7024416950cb82123d9213dc06f04f50af604882bc9ea702447a9447780e211da0aec06d02b902be04680ae830b023c0c24183811e060a0c4c08f031143260298f689e8301bc7a0501b81e6044c0b2818f0076406a830d06100f13f6e0368fdaa18f157401a50c58c9e1902861c03b218303bc80dd01b0d2b19cc3c4869502691b663b986d8a17f03bc80d50bd8842190285dc3c305b942e603681d902b941f61e382dc9ffb0bb407983fd06391b367fe86cc9f9b148c10047038bf213da368c1dd04191abe36886ae88571d2c3814425885618fc21247378e0a1cda363c2eb01d23f34161907c8cbf006432f86c6a16f)) (q (ReplayFast.packedGroup 6 0x1c1434847e388f211f426f84e700d61f8c631806b00da2fc40378c3f01ae035427e881d180a1ddc6388641108310141fa481d804a006c320836b0356052240ac1cb1fb9203e06a80250de91fc61b583c507651f8e10e847908fa137406b806b004e19043f183cb07920af414d82950b6216cc30787f10fea18f43bd8757101e207462682c5176615040d98c16901f20543e7880e903b0b1c1608bb10366150460a47f5903a210411f88c88fe301ac616806b00de30a42e387f10ef61e4431e88d30afe191446c47f180d6009c1e580d7057a30ac1e486e917521fc482387f497530b0c5d681b30a8230423f4c6e906b11f8e29387e90c7a11743bd87e30eae16c43f387cf8a8e158a3e6c64101aa031c0358025003645d420c83c3078a02bc0c187cd0f9e2f1c5d2819117891f3e3e78bab032a2ffa3e7c199031e2ea23e6c7e90f9e1f3431e845d0ef61f8c3ab9291847e15aa10ec47908fa137c27380d5018e01bc036806b00c2009400d8c3d17da318c27d8bcf251e4a4410e864d251219041e183c5015e060c5da8c030082065404c81cb2021087623e847900d6318c27d928f00da2fb45e7811109be139403088d70c7a11743bd85b5118a1d5c00cc5790ac615ac10e843b008e00643918472a523137c27384e525261f0c949806f00d630f49449290a5270354063821324e14a46035806d17da2f3c08880d5018e4a3410981c518314a3e035808501162ed42528c66a51b1e5c32d528b80d601b45f681cb038a300c60c81a704294a2617c82eb18de17ec62a5287a4ee3192430c86110ad4a16375904ca50701ac636528180d62f72236c017000e11b293fc06d00d62fea93ec06b184949ee1e1833508592f4e0388bd308fa11fc6b54bd380e201ac5ea847917a549c6036806b24e149e627d8d5890c31394430414b829a052c244527788fa11fc7834f3d8ce21c642354c9580e201ac79e847d192949d63dd84e50f8543fe87f9192a4e349bc9388bcf00da01ac939c15f17d949c6036926f00d63062937d26f02c60594684526f9a3a05846cd526d84e61a7c0ab526b82c2375a728c1631ca149a606a80c724cf084c1e2820ca4cb03540638213041a0f1406c90ef09ed31de036806b17f20dfc63b4d5f98d637640b08d5ea4c70f647d183ff24c31c3c3ca51958796465292fc06d24bb058c0b28d12a4b7225c3da81fd110949660b181651a1d495e038806d00d6375463281631c99495606c80c70e05494e33b871f08fa11ac004807aa4a30bac8a4524f85d63f3a329c65304d93e760e581cd1f39493609481230371492e10c924985f209b286bc4eb21ae1cf2923c04d01f23d9a922cf7108ed490e26c847687330c2c1cc524185de03a480747358916175c3a48734a47f145c0bd523d839604640ab523b80ca074c347523981f606940575237888e188a91ac2f104e548ce0d4916ca46307440ab4493892614d2836c1cb0232063c0af906c8ec315f4045821f1f9e09b43b086c906361c1638285d6a45f118c02d8574a45b07f48abd1570c7948ae05284aca4531dec3ab8562a44f18d431152258a36462c288522383b646ba910c49b095d461e8c3835aa43f1254256521d869e04fc1bb521b879602b4170521987b2100290bc3110be548567868c6f08f63c5a909cc3d1d4211ec75151898eb21dba87fd1890eb9219e046809110cd41063e8808d01220cb412982de912b094c1bc47d18fa221e429191fb10e11f463e8889490b7148c4584853858e33aa3f2c093011e147a3e8c85310b62034429904123f61f4429288a88fa343fc3158093011a19041e087d1095e112c22e87e5047e3d3a820c85b0c560f14046808f037a04b40a28fb51071214e293885323f6410429187d8a08347ec046808f078a06f409681450a46410441850ff81a6034404980910c9a43fc2e152118b8e191a907c5df0c1520368fd88050a462032906c56524171d6c376520987860234048833505c1481e1a1813306b54816046808f0379214e8fd852310a5480e2ed87490d1d42f620c90bca0834104826520187c20fca66bc77b0dd2411a44ac093011e230429185211161219e19682de8b0f161c311484b912a219c1ea884a912b0f441f0889499a302340478cd719a147de315920099af47dc68f819519ad3e567ca879299a333446ff466d8cda0e12900c3850c7619b63368784a3fb14948fe51ff89ee12b28fec5230fc147ee049808f0a4147e6046808f0375464601480cf02b934661e1919099a334640cc8cd0a3ef063c0c88caaa3eb14ac43851f3846208cc31151f181120ba434751ef897a10dc8f6c47323d7427424751e980ce086432851e7898210dc8f2c57d08e5478e2be8470a3c3022c25f8752a3bf0bdc0ea900ea3bb03a40798baaa3b7086412151d983c2060a8ebc62d0c8d47560ed80e0a3a7041c8e8c1dd01c10b3e17e82cf239f089415e51cd88220fba773c41d081a3b9a8e5c11903963fd28e4c4010e121c2c3748f478efa3d1a8e3c0511ecd3d3e2b58f4f0c7147160ed8212a38717cc8e0c6690f0146fe8ab8f4899bb337423551bd821203ec6594d4185d60bbc6a051b9881a076c8dc51bb8a2e123a8dcc0cb07ed46de2d0827aa36b10f4255519f8086467a85bd0b70d0146ce8508150a287039401c9143031a02628d8c295192146be048830701c1) (ReplayFast.packedGroup 6 0x232646c8c4300e23cec06c80c709ee01b46f8806f1d82018468a8e6701da058c3e087c70f2e3ee431487791e961f2c7db86450ba62322621c5ab11b20364063806f00da018423d872718863ae479a84f71a2a398407681630f821f1c3cb857d08d22324694c3f30f953456683926922bd310e27d85aa8e4f13ec6f345ab91b20364063806f0e4e16ac23d8d831a7e35c427b84a1094e17b46bf8cb7011612f421b803901ca310c7fb8d88988701b4689806f1a7e22b62ff85fd1aa2190417588ad24d2349a456c06124be07147f247a5886e12f406c80d50af214e428991ec8b571c9c0388d788b4f16ac30e85a68e4f235c46c80d9018e01c468a8d7709ee49546bd8c4300e235dc3028d4b01de34a43d2874f0e4e120422584fc8f4b1e9403780711a720be40368d0b0a861e2c29184c1115a126c6ba4d29807a01bc0388d3905f201b46858d7700c218f43c187510a86058c0e2852720ee19c433991470cfe35d404c8d1b894632ba621c0711885345646b88d908f61cd46b7845d1a2a345e14a8d309a2b2eec0378d3d007a01b468782eb1a2a0fec68b8d1b07621fd268dc63d0f061d442a19259038a149c8304d1787f603bc15f83c3063a190437084210cea349492c80789a2b01bc69e82eb01de08640368d0f01aa341c6929259038a1d9c83b909106f619c46b38733210e09b42be8d849a0f0354063821297770a6c6a7473581b2031c27b9255177601bc69b8d730afa0be426285ed1a0e1cd46b64d0780de34dc3028d4901de35cc17c85ed01ae009c25190ef195a021468a82bd1a8a0b0c80a904f0ec52eee30285ed0942129c8778d0724d22eea68ac0d5018e018401282bf07960f0c0c182111a2a346c6538d531a2e00e417c90129a2b01b403080ef05d63f2419086df0cfe1d8c64f81c51935341e06a80c700de01b403080251a66341c69d8ca301de350425e80391a2a0afc1e583c32006060c10881cb038a37ea68ac0d7004e343615e85c2977701b40308bbb1a2a354c6948d81197203bc1758163038a022c25e80391fc92eee036806b00c213148f58bbb1a4634346a68cb102c6071404280391aad1cd621b87349aaf01e433a924091af236406c80c700e201bc46b8d5d1ab234d427b847b0bda355c6b084a124aa356c6b191eb897a10dc7fbc2f90afa1cd246bc8d911ae3f7603884fb192a499466948d780da235c92b847b1e1f13ec785cdd31a23058c7254cd39e1611ec78a4c9780e201bc036806108f600fc7518dd51c9a3b8417c80ed038a01e433886730cf2451c33f86e51e1e0c8c25181f7013233da64acf11191b11ec7844c77a4a200442394c47836a02ba602d0ef220e0aa246cc07100d6006446c8c6524ee49e400c806b00e22364632806d1baa05840968c0498870a546974695831a1a52613cc271c06065466d4c278332063c66948d989ce11fc00c807100da23646138c0f09f6378c0b18e5c98633c8c3bb8e1e984f006427388d900da309c6078c14984f05940b18d10982b01c40368da102c23482607c0d5018e1f8a605d2290c79236627388d9180b11fc27287c70f8618f45e2c77b0eae2f125ffc6270c892f1629187b709fa11743df85630a8a151c3e085df1753126c2df48d9825a235e3e3863d0ef61ba429387a7028a1eac82687b091930dfc17b8ff68f9b146429c44e780e20064035806f188201b45f984df09ce03540638541183e0834109840d18e607441bf82f70eee301c0d281a317722f5404281111fe91e8e037807100d631040368bf3028a06d40d48641180e19342fb808702320ecc644837b05f23fd232ec0ad09610876332847280331f3410e87cd09ca197423c847d09be139c00c927482d7103410940198f46235c31e87830cd60064037806d00d62f9c5f8816b08ba07bc2da829b052a15e45f5885f17c9006646b863d0f0619ac3bd8757003215040b648c58b6a0a6c14a857918ae30c442fc219249d00663d18061025a044427e845d0b6a006446247cd8cba11e423e80d5018e01ac636927f18fe13ec5ee927502be49f4382c21308421f3232ec47d09be01ac32e8c6d08fa01ac23c8c7f09f62f7464a927f01b20354063885f0c9a084c382485f992a01ac23e847918fe49fc27d8bdd01b2035432092690e0b49f40af853908fa01ac23c8c7f09f62f7493f8c9501aa031c382927d0fc749a48044705838a144c088906d02a2303434d85190e5e1dfc646465d89ce137c23e87e30c9a17dc30184e50e0a197442f851301aa031c037806d00d601846238be7189630ec28c82ef1886022c21b848f0e6e1a440e282131825217e42f85191191217e06b80d500e201b40358c970a2215f431a863107ee31dc42f48c98a260354063806b042615046138c21086e47ac8f3481d87aa3eda32ec4e509ce137c23e84790fc619342fb87050a260354063806f00da01ac32e8c3f17e2320460282f90426236232ec51301aa031c036806b00c213ec109881d11920be45d48be317862f84089818f010e070c32e4ba9903a01ac46c8bff178a0714088815f2519236606b80d500d60184043811903961ddc7ee90671fea1aac1bd817907ee07cc60d48c980da01ac5fe8c0f17be41b4613481d80de01b40358be718022f2c8368c128e0b036406a806f00da01ac0308539188e2fe464b82f90afa203c60580870396))) (q (q (ReplayFast.packedGroup 6 0x4740358bdb0a0201ac0378bcb00da2f0c5e780d500c21e7c3dd88bd0cca2f6494084b70702223c464874f0d1e2f7c3728fd103de15fc23386370f0619ac0b6829b179a0a545e4814b0432222413583fd06f6421c5e8414b8f3e01841fd83af07620c7442b8835047208f40a541ef8f3e07bc45b48c981aa031c03580f501ee2f1c5e6841d0425223e036806b1786035406381d1038a2f440b58bc683df01ac5e7838100de2f2c0368bc300c21d3c0f78bdf0682161a21dc08501162e942528bd6870301ac0378bcb05d60a6c5e641efa01e40342398015087610e47fa838103dd1d3e2be82f9201e40342398015087610e47fa838106fa07be31b861b0ef1047603588d903de04743328bd88d4f1c7c8068f75201e00340a8466581b2031c27b806b00de2f2c0368bc300e22f540308d1509fa2f1c25084a7038a2f5c5d2808b097a039c940860524aa2f345ef8d410cca479a08ec1ef11b20364063807100de01ac08e86a7190a319427b84fb043a1d3c3fa90ef10fe169c3e081fd111d1fd6037807100d631040368bf301ae009400d802706d605241d983cb03560dec15e8c0718a2443491e474f80d601c406c80c7190a13dc012801b0e9e05243f8829521de16cc2428c3307961ca43fa87811f711fc6038806b190d1d3e06c80c709ee01ac038836b21de321a10ec025003619343209175078a052208ec11d03de23643a7883d0fe215f410e483d81b2031c035883d09ee46c461a483d80d620f427d8c99192221fe037806b004a006c01385ff0bfa19041b5814907960a948878262907b01ac41e806b24aa0a5461c47f180de01ac624829518510876262874f11b207bc353811d01b2031c03582f9043a1fc427b883c843b13142e388d903de1a9c038806f00da01ac0308bfb0b4e071427d87c10f4231fc0fd843104391fc603587f1107b0a5461a47f185f201b40358061004a006c30290ef06d605240da87f106f60a542d8827117ca30b45d687a10d860714920474f91b207bc35380d9018e01bc036806b18d230f45f684f7038a31b427d92550c0a318c6378c55086213142be80f324a211ca395c4fb18c504760f788d9023a1a9e2a1874f0d4e05b43be86078c7a1f1a08ec23703de0364063806f00d6047427b872b0c0e17fc152479980de01ac27d8c3e8c0f047406c80c709ee08dc037806b0f32181c153806f00d60184012801b0c820dac0a481ab036a312464c8c0d177e131417c808721651e66037823700d60a92395c0d9018e07bc08e84f711b2495430290ef0f3201bc0358061004a006c0a483cb035606d42d985b10e561fd4025863d0ef61ba441e846910fe2ebc6258c3b19b6300243fc06d00d601842be8bfd18be2f040e282eb01e60b1c801483d907a413443f4799846e01bc035836b05411cae0a283cb0fea172e31e84870b571cac3c1411d80d623646478c6909f631f4218804b192204742bdc0bb0536316a05dc06d00d62fdc0e2806f188a086407980bb023504760358085010e1e5c5de8c0903e606a43cc411b85d60184833868f249e19547e8857f0af6046c08e826b0c36052c3bc86370f8d02ee037806b188a0bac0368bf701b2035403080bb08d212f41368c8b0d82195408c87cd181107be46c806f00da235c2d588c909f634dc2e5847b19b203b40f78eb71bca08640b190770f2e19c414d87331dde0bac3c5846904d907be01e80d901ae031c0378061004a006c01384f724aa1814877836b029206d43f883cb03560dec15e81ef1d7638246738e9b098a336e1778087202507be03681ef1b923b1c7088163219d07be10c80ed00da0184175876704d63f546f48dc11fa207bc26291f099b313ec037806d004a006c66d86c724aa18148778d1506d6398c71a8e431b3e052426282f901de06d43f881ab19b20dec700808523951b1e06a80c700de397c75b8d07041a10743634cdb81b20354063806f09ee397c75b829b1a0e0834363c1af1dde0fec0c690751a01172e06c80d5018e01c403785cb0d8e13dc75f8e650536341c10681af1dea0fec0c687bfa0ea340a363c0710d8e345473246c7807a01c40368025003618148778d1506d636847228149036a1fc40d58cdb06f6380c163912b2479172e01e80d700e201bc03680250036009c07685cb0f7e1814877836b029206340da87f1079606ac1bd82bd0d8e36e4705816321191b1e038806d00c234ec6628dcb0d8e370a69dc0ed02c61d9c8468e128f7f03b4038806d1bda058c3e390770c7a19c42d985b10ef23fa43df87c10ed2151c314811b023a186a2e5c0ed01b2031c038806f00da13dc75f8ded0432058c3e390770f2e1f0c31e867105361e043998ef50cd20bac3c5826d0b9617c269bc5ab11ae232446c8d3708f60a54699c0d9018e01c4037806d004a006c6d78e911cea13dc30290ef1a2a39fc1b58d331c5534de2d588d709f6232446c80d9018e34ec7478d3709ee34547144d3b91ae0a544644d3781b2031c037806d004a006c6d68e8f1ce613dc30290ef1cfa0dac699c76702920dec3f84d3185ee4242694c5b109ed23262d588d91192310e03780710b4e171c06c80c700da13ec694847b0e4e3ae479a84f70bfe34547788c431cc134a603780710b4e171c06c80c700da3cec7608df109ee17fc68a8ef71cce310e07782eb02c607148488d290f8d) (ReplayFast.packedGroup 6 0x10ee06c80c700da37946f384f700da01bc6db85f91bd215f422787c0870316d414a857480eb13ec03a426980da01ac0e481d317c508f633982c7225101d61c080bb047a130c5d7844b00de01b421d857f0e6a343c69e81d30f6e32cc2528d7d086e0a6c6a7808b05d603bc03088c9201e01d4806811b08e6004c1348ff48f6f112c39a87b71775105e20f84168f6f039401c806f1a7a01843328d168aff10ec26180d9018e01bc0368d831a7e344c25084a709ee35fc65b808b086e00e407287b723ce15fa3dbc71b0e0b1cbc245443b80d6130c0368bd9178610ec25084a703a62f5c5d28bdd01b2031c27b806b00de2f2c03092550c0a2f7c5e691e7201a49021c0c45d0701198633084ee870308f423e8baf00d62f741c080bb00da2f0c0e9806f1796130c38287b70bda13a42da8579052a45245e48473043200447e747b780d62f741c0806d1786074c03088b91a2a2f1c07a84ef0e7247843a98bd7010a12945d24705975e08f4035847d089602ec06a80c70a7e1c145e3423d975e02ec06a80c700e21edc27d8d77180214fc11e4c0180e201ac5ea8d79180e01b468581d3097203c40378d3900c2300480786910d7a1b0c3a18c2909de17b42da8579052a09b410c8d2e985315842b78d2f007a0864123878b04d60d5c690837b06fe0ecc2068d64981308641354c0780de01c469c82eb0536352a600c071010a022c65784a51ae92f6e2e4858097a301c4036861d0a212f062e483d923ad1ede05d852901b2031c27b84a109f6146c038806d1a1601ac5ea8d151a42058c3db87bb0a561f2a5d7cbaf017601c403684fb1ab2342426181d31ac22f049328d1c978301bc69a806d1a1201ac5e780d9018e01840b187971192440c6a34baf80e201ac27d88d7979e356423e8d5c919303bc17588c58ea6196c338800500f122d6012801b078e0f2c0a448ad8afa492a447c21f1f9d21fe11f835f10eb482c2b5483d85e2405241ac0ef00e201bc73a8ce9007a0b1c8d347e383a242423d1c02500360dac0d881488e5715f43e047278306301a36fc6630dbd19961758219058e1992363c0c70036311a332d003013611a434086c304d905a606b806b004e0afc15e8169175a0b045d8457b8c5607e681086a882d30b0c1638c2a8297393c23e8e4c823b397423e8e5e8177052c08e806d117a07e405d88b70c5218dc3bd875702d211f423d857b0f763f74787457b80da13ec3dd857b052a19946f28e8f02c61b1a332c0d9018e009400d84f721de16cc1b588b5106a05242a387e30acd15ee27d80d9018e01b479a872709ee058c110cd151cc105a608e81f9017622dc0a580d9018e01bc035816909f631b46248c7f0afa11e43328c9882d3047445e80bb116e18a431b87830cd61dec37481f90f3e052c06c80c700de01ac11087bb02d205b439584790af6311427b90ef06d620d482688748af711e4234846700d615f441e804b0f4649542bd8c8e8f4708640e280d9018e01ac64984f70c0a317c079811a8af701ac92a857a8e5722f445b86290c6e1de47a587990afa19144614221823a02ec45b81f9029601bc0358c3d0afa31bc92a8c6908f21caa05dc14b09f604740a581f90f46088406c80c700d602ec63184791a5231a205dc11d029607e43d18221117a1e7c036806b0f7602ec3cc8bf1089e31f425b85b1117213a431e87830cd605b40e285af11891efe1b58640889f03640638d288177052c038806d0c62144408e87bb03f21e8c11088bd0b6218f43c1866b02da16bc45e88b90c7a1e0433480d9018e13dc21884790f3e01ac45a844f052a17d405d8c348f47088406c80c700e201bc03585a709f631b463f84790ccb324443f84f6844311f462184fb08f611f406c80c700e201b42d884f7192a37943dd816319b20a5474741f983f2052c332811d00e201b43dd8221116a1e8c2d9888e8f471eec45688bd01b2031c27b88b90c7a1e0433487bf01b2031c27b87bb01aa01c4036847f1bc6058c72e84b1035e0832110c7bb115a01dc45e879f01b20354063807100de01b43d184f7117218f43bd87810eae19a43df847f09c23ccc75a8de30ac60a6c0b1854704423bb472e924f042607442068f228f7f0354063807100de01b46f68f3b1d7e17d40b182951cca34cc1068213031a06bc1fd87be915b01c493b8fdd24ad1e8e3dd807100da1e8c447cdf102c61fd668a8e668f4722f42d888b70c5218dc3bc8f4b043a22243d188c28fc708fc3d2c3cb10111e8e32483d510e907e60a58665023a01c4036806b18ca2fcc3dd8c870f4a1f8c68a821d183e1fd444481c503f243bc32081f1190a12c42fb87dd191212ec3d147e380e201ac643806f188201b45f98c65117a1e7c06c80c709ee22e42da8c8509d213842bc8295053618f46198c590f060864927866b038a05b23d2c07100d622f46328c8701b2031c2d984f71172321431e87810ebe0a5414d85af0aea316445b85450bde18a42c0466589f6052e0a5807100d62f546ac806d1a16047406a80c70f76058c11ec7e31a41052e08e80d9018e01bc036814b08fa11ec11e8d831ae234fc6898d870f3e13dc25084a71afe32dc25e87a50072039445b857d0aff22b46c4423d829611ec08e873508fa0354063806f00da343c6ae8d3d0f76058c6928213081a0ebc6b3837f10ad07be7eb87688297)) (q (ReplayFast.packedGroup 6 0xa5441a46cd8c0a17b40b280ed0076035c06a807100da018403c86710ce619e47f4867f0dca08746628cf10ed61e1c175832306f6433467e46c782d202ec03a816501da00ec0388d0505b742dc10e416981b2031c27b80bb00ea0594076803b00e2035c036801b004e129c251816900f219c433986770cf23f4c35b86e503fe1b3416d80af07920af413185b30d8e378c08881348d8f00ec038806f00da01847608df11e723b6408886c68d9b03b403880d700c2009c36683310bfe181415e87270e563cfc8a38f388e570be41788eda8d9b17b4076803b00e201bc0358061054a17e4366872b1d7a3b0c17791468e5703b406b80c70036009c1758321057e02bc0d682bd0e551b360388ef301161b32395c3fb02ca03b403883fd05d60c84395901b1c091cae17580d701aa01c41608fd521b63b52393c07100de01b46dc8ebd1d2e39d4761808b05ea13043c546cd80e201bc0368e9d1b963bb473f81110d9a47a22bfc183184d05a6063818d003602bc0c7816501da00ec06a807100de01b4030802505ae0b6c0c18e211c0a383c70f8e0b1b2210cc83b8111089e19ca05dc06b00e201b45f9807518ca303c60f81c50222057c0a8869d0d6a1a84372869b02d2321407a84df040206340cc80bb1771137e29f88d8817703d4035807100da2fcc0e2811102be054435086e51eea01bc62080c700c2006c05780bb18a215fc16884e509c231643cf82eb0d1902ee07a806b00e201b45f981c50222057c0a8869d0d6a01bc62080d5004a0224178865b09be02ec100416980d601c460f80d9018e13dc2f681690e4e01040248bb9094e31ea393c67f00d601c40368bf3022201bc6208061043a2ee42538c7b094615fc6418c510d8f10cc227457f818e006c05782bf00de01c40358c4105a2316417580f3064108760cc821c8443031c00d82d5015d05a633f806b00e201b45f98c1f022201bc620812d01ae0184013818d232a08845dc84a7094631ec6418049086605a4227c089043e1952110c041043b039c04c41fb81aa00940d3818282d30af462840bb831e1c9a03ac07100d602ec2948075044205a410e81fb17aa1cac3f841fb80d6113c63f844f0986036406384f700de01b40358061004a006c2188bdd17f634540e98c25189207ec2ff85fd18ba0bac320836b116a05245df81ab010a01148098c0c83f701c4037806b0b4e326403082f90afa22dc3e087a108e640340fd900e889f14a439584fc843b0364063816909ee088403a80bb00e201bc036806b00c22f3c6328c3d17da318c2618c6d03a610c492a86052512485462a857d08e61c8c5e38bb5094643bc63386c70ec20b5c6274169844201d4038806b02d23194631847918d105a603a82210f32113c05d852900e201bc036806b00c205a41348bbd0a2218c431a821d0afe32246208c85098e0be407a853f0f3e22dc46185c90cc115fe03a8221089e1e6405d852900e201b428886310c6a08740b48bbd04d201bc03584c30fea15fc23c853f187e32042be88b68aff01bc0358061188a324c2be88b70f82234c3d081fb0e9d087606c80d70bd617dc10e857f0c812ef6038806b176f30746118479183d1e66038806b190e31fc23c8c9082d302ec294806d044201ac03a844f01aa031c109840d227e08340d7818d083a0fec03782951792130c5e58bb702d21e6423c8c44976f2ef423c8bb69797315c23c8c5a82d3021403082eb01d205a47e54bc980e201bc0358c4118b22ee483a8c32978f021417580e90d212f0e8ec8c02916b22d436347f580da01ac5f8847917ed113e0358bd317b1088605d852900e201bc110844f08fe1fd47518d391d7e1cac76047f59786088405d852901b2031c03884f7178e2f243fa807124ca1cac6904bc9844201d40388cd324ca39325e3c0d91786031c27b85ed089e00fc1108075017601c403081ed01da07245e38cd324ae495430280791e2e325c33884c705f21e7c3a94bc7839203b4038806d00c22f1c6858d7902c6301c92a8d7b098e01e433891e10ea635d40428d1a978f036406384f70a5201c4036872b1be2058c3dd807100da08743d9851103ee18d43d3814507652f0e227847f044201d405d852901ae0354038806d1e2235dc6f68f3b052a0a6c77a8bd10a2215d431886350b6a087468a83f71cca3ca45ddc37f0ecd2ebe0b18735a05a01e2227c22100ea02ec0388f071ad6113c39a47b78af216d23d1c3fd07e51cd60388f31097203c40368de30e6a047429f81630f751cd6038806f1d6a01b46f180d5018e084c106840d034630c2227c07100ea08847838d6b017614a439580711e6510ee39487c707031e0431e4221870211f423d8075017614a4036843b089e08840b18de50e56379a110c0d5018e088472f87a32011088606c80c709ee0884395c0d9018e1cd427b443b80e201b464a8cd31ba64994688438188fa11ec05d84c300ea0364063807100de01ac030843b03a60e0464a8cd31d4213dc92a8605242a3b7c2be80ef18ee23221c0c0bb00ea11ec23e843b03a6130c29483810f2e01bc030844f0e563adc79a88c905363bba395c79700e201bc03087351d72232477885ff0b4e1cac79b473580e201b4288821d21de18d42bfc36b0765113e6b787351ae10e0603a847b08fa036406380bb09ee3cd42948bd1070201c403686310a21) (ReplayFast.packedGroup 6 0x4dc0e58c0303f6301209bc0bd00d601d4036841117d9039e02080850222071410e80e70d0219f434e86590ea6099c0a740bd817601c423e80bd01ca04dc6698f1d094e33ea09bc0bd01de039405d847d08f604dc7718edf094e33ba09bc0d9018e440c05e80ed01ca02ec23e80c700e2006c67c814b026e180c32082d921a104de03880bb08fa02f40728cf901da052c06b80c708360cfc0568214817b01d401d8079017611f403886710e2202f46698f1d09423c6c25e8115886e122a05ec673022a02f409b8075017611f433f803b01aa00942528cf9013206340ca81831c3104de03a80bb08fa01b46eb811100de3a9c3398fd30ce200ec0308f19011610dc8f4844f1d0e3b3c09a818d044212b205ec11507de19c439680bb01b2031c037806d026e36d427b92550bda18146ee80bd1b8d04de3398fd301b2031c27b860521de01d4088803b00de01ac00d802708ba04d409b818d06ae08541e1826305410fbe1f7807500da19c47f480bb08fa393c6eb854d838a1046088815087df01d409680bb08f6036406384f70f762f14303424583a6054208ac0bb08f601bc750847d1e1219c439680d9018e01c403584f724aa17b430292151dbe02f6262857d05de175a05dc07501b20354063807100de01b405d803b017a04547518dd502c2091493b8cd31e2213dc92a85ed0c0a3c5c77082ef01de42fc33986790cfe1b9419183fb042206348778099036633da122c071022a3c5405d811500e201d401d80bd00da37540b082451e2203c4088806f1d4601ac030802707de3c4c0e984b90a9a104477082eb217e19c43a98089010a3b3467b82a105aa3e3a208c115017601d403680711baa0584088803b017a091478880f107de3c4c0e984b90a9a035406384110d2a08422a6c06d00e237540378ea300c20e7c77d82f706fe1e6c7f843ef817601d40368071022a37540b0803b017a0914788852911b21eea122c07101b2035406384a709ee495467b85ed0c0a3c5c07280791dc20bbc33986790cfe1b9419183fb228505de28a8178822b1d8403a80bb017a0454038806d083a1dac14a824502c201dc6f68dcb1b5e1f046ef83ef198a0f5c0bb81a5022636421f7c06d00e201bc0b08db90076031c0308085058e0fbc0c681330da2476c6f786bd0972477a1f7c2c704320bac800824707f61a0435e86c323b609ac1ab837b076505de036807100de36e4175841d1bda01841eb81a502ee36447f18087039a1a3425a84a51bd50f5e06a80c7041905de036807100de36e417580d700c2009c0c681a51b22021c0e681771b86129415e8deb057e12d47e583fb1a0d091e1638096848b02ec03a80bd022a01c43b0841d0ed600ec03687a101e201e43388fe9048e09146e58111225e3b9c683424780e210743b58295022a00ec0378e9d00da01c40378db901e21e5c03080790ce21f0475782ed03a21d4c25a8835094a3af2122c0f10f8e1e5c0f6803b00e201b417590bf0ce219cc33c8fe90e66198c37282950f560dec31586370f021e143af870f07de1ecc10c826d048a377c08891e90a9a1604200919c848b1ccc175821904da1e5c038806d00c20dfc1eb85810a9a151c8f48245048e044c16381311b2233140d287a687af467425d83d70ea51ece038806d1b5e3a24088912e87df035c06a840d07dd1eae038806d0f5e3f5413583af075a36bc00987b30f5644bc8e447a180ea02ec05e80710ec210743b587c7089604540378ebf1dea120417580ef0e521e0414a86371d2218ac7ea476b822a1dac0b087a10f83103468347a18ed601c40378ec11e763bdc79582eb01e21f8a3b5c07100da37c23b0c0750e6b04b427e457f8632100a20ec0d9018e345427b41699e6611fc79d4115883a341a05ec071017a393408a8e4500e20a6c733411580ea01c405e80bb01aa009408a818d0afe01d405d80bd00e2393408a818d00da3684088812d182a01bc71b90bf0ce23fa48978e550cf21b9417580ef018e006c05782bf063a0fec733806f00e238dc60a8169052a38aa0b4c0d701aa436c7ea411580e201b46d08111025a305403790c31c6d02f603a80bb007601c4037806d02ca05a43b587610e6a02f40e281c71b72372c85f86710ce61ccc7e981350026045413591f70f8d1cd605d807502ca00ec038806f00da1cd475f8ded1dea04448604735817601d40b280ed0076137c39a47618ed602ec0768075007601c403687a109be1f043b08dd48f831e8426f80bb0ed601d4076803b0ec201c4036829b1be11e863b58169017601d403680711bda04440b280ed21591e6607680788ed705a403a80d500e200940c6818f0ed6060c711476b804a063406a8075017611fc0c1818f02ca03b4038806f00da01846138e0b1c2e364470f8e25038a1294710829b011612d470990bf05d63f123b0c1c5175d1d3e26f87dc8d9b07140768bae8d8f035401281ad030505a606b80d500e201b40b481c5038e37546ef884102d20714036807101b2031c27b90ef1be105a605d807501b2031c27b81690d8e1b3403890ef220e059401d8d051dee1cae10e8727a0ba42fa366c0d9018e13dc25180710c8243bc88385fd1e7e0be40b280ed00e2018479c8ef7228e43aa363c0d9018e13dc038806f21de3b020b4c0d9018e13dc05d807502ca01c403781690d8e18143668ea31d3a)))) (q (q (q (ReplayFast.packedGroup 6 0x6405d813700ea046c1f78be2823701b406c80c7023611f403683ef1b45046e27b841d21de369203ac13700da02f400c80bb00ea04b403781ed048e00ec23e8165023606fc1338dbb1bee331c14d821d0e4e3732133c06d01b2031c038806f09ee190487785fd199236f46fc85a7033215f43f3411b88f601b406c80c7023613dc25390ef1bcd046e0b280ed08fa01b406c80d500de018408d8dbb1bee129414d8df31b9a022c25e843705d642fc33887110ea6123c0e485130a7237d2123c075017a01b40358267174e06640f68137025a036406381bf0e9e2fdc27b806b00da091a133c06b017a01b409b807504ce2fdc26f826903361f72134c06b017a01b40378be7003202ec09b826717ee49fc14d8beb05d6137c45e879f01ea12dc06c80d7015a19044048269117217bc18c8bfd1112103c14a8bef0bd62f940e3857910bd09a63cf80f503da01842f68661118609a40e38fbc84cf01ac03680d9018e13dc123d0ef17f504de05e8019017601d406c80d500de01b40359269048e112c23d80490fea2f9c5f18bfb053649545f58bfd01e60bac26281370d8e128c5f08bf50226063c0e1800b0a2e144c29c8bf8826f01ac036806f17ce0a6c5f582eb17c603cc09b8061174e12bc0cc9013074e2f84134880f0a322fe2123c01924d201b403580bd017601d41238be317e2099c5fb84a709422e9c5fa8041097a10dc10e867d0e22122a133c06b017a01b40378be7003202ec03a84b724fe137c07a829517ca011c10c829b17d60bac1338ba70d8e0b5c5f083cb031e1f72133c4df00ea066416387a50e9d091e934806d025a00ec23e82db1bee0a546d88da324b203b483b86710ce619fc133873300da01bc6dd821905d609b42338247198e1b1c6c98087022647a2123c199048d0b6e01d806d01b2031c03784f7083a17b421d84a705b6365c6d28cbb05360a540728d991b2a0b1c1758fff20450b6e03684a7007603b40b2844f05b63322227c4a705360a5492a844f02ca03b401d806f00da01e433886730e6619fc10e8cbf115a332a227c165007601bc0368cbd1b4e1cac6d5443b80da107406b806f1b3e36dc6f38165053649546e48de905d642fc2be86710e6640549258dc105a636b21d3c06b00da01bc5f3806105362fac17590670cfe091c14a8be485af04dc063806d00d6018400d86c7015e2f8425281b302262fd45f184370386122209bc0d700da01ac0138089010a2fa409b8ba684cf0a6c6e6411b80da1fd423d847d1bc902f63b080750896046c05e815f0f8e172c03a80bd02be0714088803b01da46ca05ec01905ae01d405d811b074e099c22580bd0876121a05ec075007601d405d801902360b5c1d38267017a3e2c30343a7981e006205ec111017a1eea133c06f00d601840b08c131846129c14d8bab182e01048ee826685af046c03a82d7074e05840358c91083a30921d3c2d7023601d4088807100da1eec303877b0f061be43a885430a52074c12285270a46144434d86350d561ebc3e58179207a1ec216bc11b089601d4088815f038a181c3c081510e523dd433b848700761e6210ac78d0c89046e03a811b02be137c3dd413785ae0af208dc0bb08fa01d400c812d00d60e9c607927d17560a6c60b84a5230630840458437026e02ec23e806b00de304c17580f7003249f425b80750222011c10c91e9042a046c39c85ed03a6139c277421580d601bc60980610b6a15e414a821518210fbe1f78640874f01d405d801901d6010423e806f00d60e9c9348c1324fa0a6c14a8c1718220bac22782c7204617b47ff43a781d611f432083ef24fa0a6c14a806b182e01bc609809500c2304417283a6889f11f493e806b00de304c075806124ea099e133813687df108468343a7858e1ea4133c21905d6408c3328681029a0e9a110c19b0401085610c9126826f0a5460840e7838a03cc32d40bd8a8609142938692803301d4096801924e201ac05d806d017a2fb423e841d24d502f600c8075025a4a4c035801900ea05840969271083a31a400c8075025a49c4934915f00de01ac00c807502c230f4096927100da49a43208415073e31841bf8860803302ec03a806d00d602f45f6811101ce31a423c84b72506318c00c81d30442315410a80bd00ea099c34d8fd3026e01ac0368bed02220354063813505b30634106422180d601b45f6806f187a0bac07b928f0cb5006605e806b0176039c634806f00da006445e82d910ae0e7c1e7822085b322f4035806d17da01bc61e837f0441099e05e806b0176039c634807500da2fb4088806f187a44bc1228019117a08867de88c2826f02f403580e718d202ec25b807500da2fb40888c190f2e071407a84df026e1a740a84215808e0a44617413780d601b45f681c500de30f403080250d6a403c10082f7031a063c5e18c6081cf02f407381370d461c8c05d806b18c610c4636806f187a01c492a9215098a479209bc0bb00d601c407380bd18da085492a9215098a036406384f70c0a31540378c3d251201b45f68075022244bc6308c63009203540308137176a021407490ef08124a2c1088753031a442a10ac06b017a01d40368bed022230640e28150826f036487881b308120852073c07500d601b405e8bed00de30f405d80d9018e01842538bb50942319c25e843709ee039c60c87050d36) (ReplayFast.packedGroup 6 0x2f3e9378c1924e62f3a6ddc521035613f26dcc45d096136de16083fe9b5f177c2e04d418d2a35026d6c1db21da084a6d3c63f037d214e76288531ced364e0498d929b4718fc30549ef87b20f544f74da187aa0ee26cfc2fd060617026ccc2fd0579365e76e8cf5058e3a0a3b5c0450ed536560ef812502b9364e21f80349b230cd417246eb8dd60d620bec17d037207640954d898c5e45da6c3cb3307a22bda6c2c3d50801316e62d8eef08f63bd26c0d11b248618320bfc17f0a3919b6313866d1f5135be3198d710c45355e6ab8d6e9aff0f545584d7d807601ea6bdc5011edd35e62e285e3057935de09d80349aeb0d341a780349ae30d446b8438b8716188a6b9c5090c4535c61a980349193019c4644d6f96060f845644d6d830214826b5d21d06ee0d3401a4d678c6a0d4c3114d658a5208526b1c0ad0959356e1ea83b69ab30f44491460780d2181a6abc3d907aa2aea6a9c15b2301048e09186229aa3033406e8212845f411c1ea822e9a9f0d141a18ab4836f084c0db4d4d99ae3ea23cfc21f0f3d352e1ea88089a93028c0dd4cbf8c723ea465f4c17847e305a6a2c3d907e5350631885a490eb21d41ac47e9847e1fa23ffc0190ffd34fe06580c907ed34f651f823f154934ee11b82a09a730aa48e382a29a6f324c31b4d338762458a1c0c8b90c2e0e02697cd1306e134a61ec83fe9a4b112c05d44efa0a213ba68dca43047e2aa23c9c7930c91345e25281bc87df18c4311855907dd0e061c0856497f319345fc4bd197a21e4a3acc7591f26340e1af8359025a185c68184fc9a2b115c27e4d138496096401a4d119ea208dc7c24d0fa0a213aa685c7110cf90e063ad83809a1302ac0df4d0582de06e2681c44b0ad134063638f9b17dd1b6e11f929105961b6c3ae4cfda32e0d6a678c1fd11e533a602c81bc99cf0c642f94cdb8392304266ccc7d23823ee2669c7810ebe160a665c053054933262d9825d0aed331e3178646998b0d0c3158382997f18a45534cbb811a024c06280d323fd326600c87b4992f13d42564c9582123eea649c6270c5618a45794c8f8aaa09342ba4c8b827a13f2644c5231519321606280cf042647e263bc31907fd186630c8c7699070d0c8214c81a3863ea263ec5c90be131ee0968fb298ef3eac27e4c6f847e189c3f44bd797ae0d7a3f4cfa91ea21dec30b87e898cf01540574c5f82ba1442514c23f14513146293897c989f149c50d46a9826607c43544c4b8c66156c3114c49970a148c5c94c47988e2df429289ce988f148c29389c4916b22d454a4c438156117c2584c3b9512148c5494c39987225d42928a869873148c293897298672b942918adc9863148c4e349a5934a148c4d34c1d9f261d641ae8c1d0ad130a65a68c278a4e26ba611c555049a15ca610c1fd11d5307e3188622983b112c39a4c17a41a0d7a60aca991827149c4bd4c1181e6217a607c3d91e922f143bc853d1e963e8a606c05f180f016c27e46678cce18e25f9c31117e51d2e3a587789803151c3148f5097fb0cf43084a558c5229525fcc33b084d2fde905835e97eb08fc5f2cbe51e910e9e19d83a697e707b42014bf1847e2fbe1a1835897d7131c7e44be986220b72354c3d90d512f9e26484d50c1d2f961a1904891270ff4321889297c7132427b4be183ee07c44a24bdf8c6216b241ac3c310692f6e0b989b697b304f401a4bd79f6218f23d9c7b313512f5622f915a97a71bec5e8c62722992f361d7839e97970f448df4bc980322282442c01911092f1e0fb8bc587b246fa5e1c1e107e92efe0b79150977b41543244bb986860d725d7d0630c752eae19882e4974f18bc1ec8646845f08bc879492987aa3ea47cb90f291b340fc8264447888e10fc2b848d38b920fca461c1df024a061245ec10909ed22e6824863c8d531bac35448b78c5a172432248b58a462a2a456c159230122262958fbc90c3465c201468781ee1a1a42bc0db042521068a8822f208d20d619682e4905b16bc2b9480f88c209842ba48098b92475a3fac1d701c11fc619a83a68fcf16cc2b947e38b9208523eec6f91e851f361ea90268f8f006441647c184ae15ca3ddc32d08491ece0f989288f6300643eb47af8b6615da3d5c1d704210cbe19782e48f53172490047a78c4e18ac52c47a581e2435a3d0c62f1f7d195e0e686568f3f07347e3479b8c5a2f6a3ccc0f124a51e5e04292408f1f019c8ef477583a61dd234cc4bb0d311e36078878e82d313740b447898086408a3c3c1cf247d1dce26291e28ed703ac04c40838202020a3b1c0f50f111d8607987868e9f12f43bf472d80721dca16dc4b505b509a60f18268843b010410e472b8c9a49ea1ccc1e507311c9e18691b68d8f0f647d146bd876245ea351c0e50ec51a561828f528d27198c43d468b85320a7c30646658afa11b2331c08701124542330c4db06120382329c23f0595181e345800300223372301c753002211aa2e5cfd700f5169e20691c489cf0b047fe446d88da194a26fc4db08cf07a429c444f843e48d20b4c47d02d110ee10c82f704d510760f1916c881f188c22083ef8ab600d210ac62704290e9e326860e85b710cc24742d78b1e490a134c4d30f99099e0929032848f157424c85be826f088c13d411b80b202ba05ec0531ecd02ee3148547245218e203ac57d24910066036806b017a)) (q (ReplayFast.packedGroup 6 0xa82803d2090fa1400e088824482a704440a9500180fe429c75d4ffd809a27427fcc2191fef0bac1364ff18ce619fc10e4fed896e13aa7eec27b05413f5e0e884109c3f03c470f4fcb920a08fc4a74fc782ba00bc13d40c381ee030a7e2c63307513efe2ab85c08fbb1f743844be987a23d0c1ff82ad17d13ec609180349f57148420e851a9f3308fc1c04cfd8b5e153c7cc46df89b633f2121c0ef05d2086c01e82c1063a1b7c12142038a7e080a784c06301de0ba43464dfd9e1241da6d7c3e106920eda667c5571b5d2d5e5ab8dfd199d3e7625d8ec69f371b0433f87889f2b0eb488c4f8b8bbe44e26fdc091061237ea5abc199199d2c0624b8448958f2d5c58083e1158d199626286649f0b039403e4f539e860f448254f3fa4c248622d4c5a90bd5333e66a818f199d37f60ca8dfc9e7300f403d4f37805e052279ac11902a13cce09181489e6304640bc4f1b8bd20aec2e04f19878a06ea78bd1f305791ae635c874309d53c4e2b786aa9e1f47cc7c74f09a0f60c726c7c1c71b1d3c1e01c807a87730d241dc4ef586820ee24f4c9e9209a2812779c1e303053bc602f803508b61aaa666c089010e3332061c2ef01850ac610d82c105613bbe0e28ee720a6053a773c15f19513b7e751837f1df5380e38b868491cf272c47381fd135534464de89b50a5626ca5ffc101042523b6008882d802e3f3a3f4c7e9169e24c40f989b08fd31fa44e881f112991fa60fe81f711d9177626385dc8fc3019403383868fbf491c15047db8d3a1042355c05f04c516960a2919a8a9717c48c485628637155c2d2417787da1092041c3c11dbd01364cc804d1392273c773877b0dd2020c1f981771dee0c6c4e64177846e096c7794083809a27244d38ee70ef61ba41f08987010625d482382371dee27340bb831b8b92272c18ac551105905de4d3804d13923b9c3bd86e907c2261c0418975208e08dc77b89cd068a273c46c83e307ca1de47a587810cd21f7c3ed8bff02ee17c476d8c8082ef1be42f88c8109720c6c1609067077a1aac089817681070f0412d8ede809b269c4e786271dce1de47a587810cd21dec3ab87df0fb63bbc4e6804d12c21fa44ba83b10782020c2f88bff0c8e17cc25c81d5079e0c4418a831b084a419c33f89992402261c76f8ee1046e3fac2b291931e9e152c4e58fcf0ed609e4672449f893e146a041c9cf0c4e3bbc4e689610fd225d404183b11dce1dec37c85c70b92272c2ab85c113320ab434a83b7079e0f844c3834b0c660e82041c61706823442026c9a71dde27344e786271dce1de43788f4b0ef61be437487e1112e0afc1e1832d1de220d416e82ad0572266402683f3101243cc2e389cb12ea155c89c83b11c0644641bc83410c3e0d3c4c38055070600d413284430b5901364d387df0fb60f3c1f083e307ca261c1d784251dea17244e5827905420e7c02680829deb1de47a587810cd217c45ff8edb0be53bc611b82531de93bbe773877b0dd23c1c4b08f0912ea3bc411b8eee9de33b9c3bd89cf1e0e2584784897507860cec37c8897106a0b7405382ad1e1e0ebc4c38ef121e62662787c3c30c9a1cac21383cf24460fcc27985c70fe13c261e1833b0c9a0ec41298d3320fa109c88c81db060e0fe2783c9cf0c9a189c3f4917512e93bde2d991529deb2664779d04712e93bc61f089989ddf411c4cc4ee79f52273a770c3ab1f593b7e1d591189db703dc25c8fca9db340941dc4ed580be364a767c62f1f2a3e8a766c1d7011e04247fc4ec781ee4252761c06321112b365668523159d3b062ca8f5c9d7b041403581e9215d3aee25e843708d53ae608981c302f1105615e82330b7d102620a84090c813abe0e981568f8315443e04e9d8aa21702747ce8f0e1134ee1888d3a9d3703bc03e4e5187a23a22635cdd91ca231aa74bc5270fad3a3e37c8e89868a0ee273fc16f207939f623d8f349cef2f243188019113a18d43e380190c4a213c1a18e7518f613f273ac44b0032117405d88989ce714a47de48978032225a731c5f3238218e272fc16102be309272ec3450c35391637483450c32186a721c34907a20e0a71bc64d066a182a32fc2190cbe10ea3ccc4b70f3115360af854c9c6b02b42574d33878234ca3c4c0e90f1138ae0328ff09c53070c7ce4e25860644ca711c087200d1a9e03286a69c4315f48f3900b04e1387e23f803f00f5384e362867700f2001c1364cdd82c61e6423e8f750ed200540028cdc9c23021c40a486190c24132707c33104a60aaa705c333064a0382704c133209938160278f669c070f1c8c74e01878e19026fdc109207137e611b856a9beb0d146e1c1331f6533f618191d2999333f46c245738a563e8a06bc5b301ae0f2412d85730c424552611c45d221d035e66485b31846377c22e8ddd0aee15c411b86210c3a13f409e8df3006a01b406a80d707ea37ac6e14df3811a024c2574df1a316446c2544def8c7e18426f6c159074937ae1d1827f075137a62918b66836f023c04680c5019e06da6f3c34507aa1baa6f2c61f0255378e19585e30c19377e3268f549bbb154c7f64cc988c633226e9c28507513736310861d0745372e35586728b3f167c311490987aa24226e4c1e907e914d628d85210a6a078c0704dc38f8e2f2400c8be5109d215e06588569b83075c37a4d879b0e2d626dec3d91491) (ReplayFast.packedGroup 6 0x3f8464d81d9193e03d425b81df193a021c0e0910d1946019c0f28cab05ee1d4c39c81e7196a14fc92790811749493e8868ca300ce1c0c6598fe11936076464f80f5096e077c64e80870382079465582f7201e40340648f6700a632b48f5c47921f543c665b829f1dcd3f863818cb31fc2327c25b80f519ba48d27f0c703196612dc8868ca3226e075c0ed8ba5193a32ac07887768e071c0c65b4fd589863f5465747038e0643c45d247038e0632ac0ed81e503c2327c64d91ab1fc242fe7ba87689fc332dc3818cab03d232d492481e103b6327c0768fe1195e3f5464e8087221a328c03381c10cee41dc65090bf0d193f5626384bf19723f5465850bfa21a328c175924e9fc31c0c65581e1193a021c0ed8c9f01da07a465a81e5193646ac9248cb7221a328c0e084c3048a23247ba8ca70cee41dc92a4703996e1c0c8f54fd588860b5a381c7031936076464f80ed03be327404381e7196a32dc06e80c909ee443465182f700ce07042f685f90ec232e485f86dc8e0732dc06e80c91faa48543818cb89fab4434651837f05ee32dc9298fe1193e03b45dd8fd524a149561488ca0a4a71a847e8910d19460dfc65b81c11a6210ec07792519942493e1488ca6a49717fc27b524983b6079464f8163193549062dd8cb0a47f03bc91ad13717493f860ec81d719363f8464e5229a28e32aa90ad1df196e48a464f81d903ae076c64d8c9d195644346548ca3053648543bb5229996e32a4914828b194548a68ef8163193603b40e0806303ca32ac17d81df193a021c347874903ce32d432185dd0afa48762838caea42b03bc653510da21a32da143c2ef050d483e1428ca8a41b47e483951ff81e23b0a8fcc03d238112d625a843309150a1e65b8287194d47b61448ca8a3d7329c8f4c29b1951176e65c85ef097603dc2bc82e70a0e326c03281d104e6328c1828ca523e21d242ed864323b909ce0e8806506fe456c8078ff50d86004c139515b801a003c9364f818bde03dc173830b060e328c6529129194220f47c0915aa3cf022410f924ea3cb0b9c17f8301194632ac10f837f04e61a7c91e46878bde1a1a8f1ccb923bf13142638caf23bb13fc65a50e5881643928edc16323af057464d50cd85d20b048668dfca3970c2c01781292396188c913863104f5472e017830b0b32451c13d51c98b2232da8e2c50b1969419625c9064a38717bc1905111a22232a28e0cca904fe32826d5d1e71b5646de8958cb0a367004c13651b180d6040c07051a5838e0bb43a9509b85d60bc4653909b1949110622091a4a34f32a41c88c9aa26f43c465b4fed84320bac25b806901ee033426d84d5196a32c40459137193e072429f87530e723fb423c80bd195944de04584b700d2458c75d8721201a3f44807826b03a6073c1bd8c9b226e32728ced163194e03dc01e807d0ce21c647638cb909aa3aec658518f858232928c4c101237a2e948b1803d22f53af62618ebd196945ee078807ca2ef329c14c8ca8a2c711f423c8ba5219232b28adc2c10641453e1c88ca8a28f0e346544fcf80ce1a447e78737002e123a447c089111d450e6529199193944fe2818c9aa25344a4899c0f705f211f43324ebd897a12dc6588cb301263af2895c4a1195944a65d282931951449e8938cab039a09a464e5127838210241fa4d3f9a7e32a2763cca705de03dc23e866519463b1c88cc27f19513b1e653847d096e03dc650803d00fa19ec3a18ec6a21b0a2c6544d3fa21a327c85c8125193a0734655840d1a7e169a886c1c31b2a3272885c075195d43c614f8ca89b5715f421884c508e516361e58f8e8b0f16342c34d878796028c0df433d867a184408282aa868f0cc41a34b2f9f721d2c6d54af3a1e2440c56380bb1b0d2b1e5638b2f07a22bca881caef16a60f4459550f19aae2ae405d90eba1d62b141f08afea1d70f641ea8ab695732b1c1ec83d51571285e282862293e327bc4f889fb07c2285a4f7c9ef13f20f445044d599212356449850d7826e0aaa484c909122543466ab8d86a19f3d24577502b95860f8457e4dab8a8e1612661c0ed205532f665e82c50582330a65eccbd058636aa68ec50f0c452d5e8678b571a39433e1fe8b571a8d3c2e7858c62a187058c0aa50c181e6407a85fc4c70ea541d683a82e2a16f072c7ba81508637177c18d50b38cb61a9c00a846a9213242448550af87aa0f6455a50ad8a7247ec07050a78936170a848c1051c0935fe1ec8d7ea11b29f48268b0898ff11f423c8c7ea1133d247cb8f4290fb21f41ea888ca0fb02340478f18a0eb00740159074a0f70f240a292049e7f3cfc36350758662098a831c63f1909418604680910c7e0b8a696c2c5058634b2829c1930dd53326046809105c130b672481631ba12ece0b08d5497630d146644bad976230b45d682c1176530b616182c518594146049808d0955413e3269174a097034406783f4989b024c04885c498570f0c8a74bb1976230ac1638c4ca093462c88d84aca08700cc0188354a07f09e419885b1054a491c172863f241d40b60188ef38a423bcc28d49ad935a26c440489aa962b40b458a8527132d40b629285231331408e4e3852716fd26964d285270a4a2d02810c091012643da80dc25722dd0d1e1e3825305b904c61a3813106b540561ea8e8f1b09404e82e86a2a01704048e3500984ca))) (q (q (ReplayFast.packedGroup 6 0x2e407191b501c232cc26684c9196a1dd4658459f83ea326c04381cb021e02cc7fa450d8b3e143465185958b2a32da286c1f5193614340e991dc8a1b02cc2d0859f0af207d464d850d06fe32ac32b850d06f61a3605c83f88caf0c041838ca7194a48fc44745a18b422e9428681f51936195c655837f23da328a32bc5a1174a12cc01280290172195c070830f23c5195e08284ff196612e465a45a18a1a0dec0fa8c9b005e02e42d0816323be32a464f8cb90e4e328c1bf85a38b4632aa2d0c0b5017e167c2bc81f5193602cc08781511eea384c65185a123c5177665591af1949169e0fa8c9b004a00a405c85a680ff3dd433b807e8b4f44040858cab212e0dfc651459f8062167c23b45a3881a421a2cfc50d06f607d464d80b3021e007c01780df019a12cc26b84d1099609ec65a8cb11966328c0e9808b236a0dfc6558ca90cb63d9c2d38ba502c6327a286c1f5193602cc087850d0966135c26884cb196a32c465981d3011646d47fa450da46a1434653859f196600c423b81f51936043c05c84ff196a074c0ab8f750b46058c6548c9f217a40122d1d23f0af207d464d80b31c26328c2cd85a1025232e464e84c71c2114362cf8cb3004a00a405c850d02161c748f1459fa3ba46d401884770af207d464d80b3021e074c25c8ff5010e456c64e8ca30252166a2cecec1196d001e003807c8a1f3a6c003c00704d514360fa8c9b021e00c428682ff06020bf46518cab194a11dc2bc9231089f1a7c227450d83ea326c059810f0062009401480b901c246c40718107174a327c0b181c51c56021c64e81291ee632da16fd20f19450ac635686c3043e082e1bf826a83eb07d41058cb9061a328c2868309194a0c0c6538cb7061e32ac84f8ca906f6049464e83b5247e0a5465082df058227bc158450d83ea082c65c830d1946049464e830f19560c2465283b5043e02cc287420b83ea082c65382fd05fe3294651850d0d8216742bc883c8b3b143436081f50416329c17f8ca305fa329410f910b03ea037c01884768a1b049464e81f50416329c1808cab05fa32941da82ff1946087c059850c841748742ce8ca3226e2e940318125193a07d41858cab060a32941da923f0196043c05c84c50cae06342cf83fb07fa082c64f459fa47e0ac48e0459da47e140c65a84c70b3a019c0928c9d010e02cc2d1407580ea005c239459d824a142e64e81cf050d123e8b18665174907d605c81f5195605641fc42878a0632d20fac2871946019c0928c9d010e02cc0e681f50a62123c25984d909b613543488caf196a32c439b85170efd123e0fa8531024a32740e682871946021c09380b3091e15e42ce8caf0b3e329428585bb196a32c426185171f9d167e059821f076a20f4287c6c10a1b405c15a450b8b721434311448f83ea123c2988125193a0a1c65181270052009405c80e10a16019c28686230b721772247c1f50a62049464e8087016607341438ca300ce049c01480250172038428586910e6e167c7f1810f196a1a3465885170f0e0ed465285b90c46123c21b850f195d1a3664e80670b7617763cf8ca48a17142c65a84c3097e32bc65885b71a39142e2858caf096e32cc27a85ea8b3f07d42988125193a07341438ca300ce021c09380b300621a342ee8cb50b3e12dc2858cae8b3f00c409381f5024a32740e6808701660a1c65180670a621a340148025017212cc07085dd196a1b8c3628cb3237a42c464f8ca707fa0c8c2f6859f195e12f465885eb0af220f42dd8ca48bbb130c657859f8b3a490a298c025005202e407191b501c2133c65941f5824a32740e68287194602cc0878025005202e465c859f01c646d40708cb3099613346578cb50afa190c0fa87650bb907d68da8cb3099a32d42648cb10a2e02d47f1871302f214c40c681f51ef6327a2cfccb9024a32740e682871946019c04380b30b3e168e807900d0a0e32bc2be882d08e5167e0938125098e131465a8f87195d0a1e8a782868b37166c2d186228b17483c7634287824e00bc13d86310c46162c65b40b385ce0a1c65c802f0166167c8e4827a8b3f02cc9078ca705da48a2143c287016516660ab8f771d750e7623e9234866716642cf40b399460bac65380b900520b9c05982f71956009407082f1194a00bc7c7833322c102ce0128ca3207232cc1788ca505d6329c17b8cab05f232e405982e7021e02e426d8cb507f2437c1fa837b06a6327c1fd840b0b7214fc311839d1dde326a81cc2f9197202e4267909aa06b0b9c05c90349fc30724832485f807e1e9238ec30320711a9e353846a8e073f4422740b9a46a02e43818cb3236a3f84657910d1946037423f8cad196e3d7427f85790b1e141c65a8cb919363f5490a82f904e6384465581e1193902e63818cb3017212e465a8fe10b9713fc65740b98b962e943818cb3236a420405c910d1946070406491c71942217c8bb40b98e0632cc8da910d1946021c05c8c9d03be078464d82731955172e9278c9f0e0632cc8da910d19461c740438003001a32740ef81e1193632ac0b185cb225d1c763818cb3236a42048868ca303821c7417b8cab03ca07849248c9b193a46ac04090b70ced493e3818cb3236a42048868ca3038244dc0eb81db174a3274655808705ee1c728dac0f1246942062bc8fe1195e1c0c06e8477231646d27f0c7031966) (ReplayFast.packedGroup 6 0x4434651821f011212dc89b8ba508fa02d4175923f00c6424c25b9137174a11f405a910d19460bac215826b0d921ccc3388e9b0012447a215c1d119360dec69f40b5816a329a1cec47d22f50c168ed8c9e800f32bc6518007194210ac65c91332469001e1758069236a12cc8948cb909aa136c6588cb5011610dc1ce8007201e4034235400780ea02e40e98c9b226e2e9475d87210e463f4433d8305000d10ae175831109aa32c426d8cb5073a022c8da84b31fda2e9401e919d1d860f9e0e48c9e876b058c8d3438ba22632d2183c0e300f90c161bd815c83df15442ba40e7996e02d46538ca901ce0a2c6518295020a2e9465081f5193e17e42678305060e07bc65743898b760cce0458cb0860f163c7ae82d70b6a11142ba41ef85d648fc03a80b9060e15e42da85510666326c0b1878b20ee00340f7433382ba14241c5430784320bac91f8075017209b4399867120ee058c8ed8c9b071e32ac0e382b0860b3f5465a802b227d039e0738cb683eb0424073c5f9099e13da060c43d05ad02d68f48cb681671bd464e402d83924782015cc9f174a058c05a80bf018200ac03780b31946329c654802d195643941bd8fd8805b02d405f806f1a62328a015c02b017207d418190b0805701d4015801d005a024c6588cb7097a32bc2c79244816702cc05c806f01ce328a0facc9f174a329c0fa8ca3060a32ac199837b193e0ff45d280bf060e327486186a108560f9c65285b9244e0e24654433399560ff45d28163016a030488c8cb7194216446fe8f41231d0c1664f8ba503ea0c14651430784d232c425e85ca860b02e4059914707f107d605980b901cf1d9c5dd837b07f232aa059c30d061e328c5dd8caa80eb14346578075193a02cc26184bd196a09a465840b380ea32740fa8c9b0166043c012802901720ed465a8307066632e42cf84db01c20c1465991bd216a041464f8ca7174a058c0734305860e0ed465a83331972167c298850d195e07d464d80b3021e0c1464f81c519ba196c8788ba4860b0c1c1998cb90b3e0ed465a8531060a328c2868caf03ea326c03280b3004a00a489b86df22c62e946539093091e1c843918fd10cf6143c0a68080891f14346579163066632e41da8cb5226e2e940fa8c9b0166019418385310b3e424c75d912719610cce18383b5196a009403a8c9d0666329c85a8cb30a1a32bc1828ca30afa14c40fa8c9b01660ac40e28c9f226e123a199c50d195e0c14651857d076a32d4183853103ea326c059802500520ac40e28c9f226e44f45d2913319650c1e1828ca30a1a32bc0fa8c9b0166162c1998cb90afa09cc6558301060e329c6528f81107a32cc36487231b55162e06f830519460ed465a850d195e07d464d810f016246d491f8cb3194e169c18182fd02ae32e465286a10afa1c0a199c305194607d464d80b3021e0c3c1848cab194a07441bf9084860b0ccc1828ca5011202cc17f8ca7247e07d464d8065061632ac0e8900f0d3a043c2c58c9f0cb61da477382891749162e89b8ba506660bfc1868cb901960ed465a8075193a143465786d11d8e06047ad8cb286670ed465a8075193a04a40fa8c9b0166043c01785310b1632e4199859f04f60dec7fa81d1239632aa2c5c5a123da2e94286858b195d16861da8cb50a6207d464d8025005202e4659913d099a327c07081c5020a2e940b1850d195e07d464d80b3021e196c303808b08f646da298c025005202e407191b501c2133465943b5876a113e8868ca2876b0ed4653850d195e14c465c857d089e07d464d80b90cae16841bd868e889f07d464d810f05fa0c046528cab06fe113c75746578a1a32bc2988cb90afa07d464d81d301660ac2298c3b5194e07d464d81d30166043c05c83030a62167c7fa865706f60dfc64f91cd1955195e1da8ca7060614c40fa8c9b03a602cc087865b02c63b9c14c8ba4876b0ed491a45a38afa0ac21dad23f03ea326c0e9850d195e02cc158857d19720ed42cfc0890116490465243b583ea326c05981d31952043c05c865b1fea058c1bd837f0b46327a158d14911da11ca03ac2b100ea32e40fa8c9b010e143465780b3004a00a405c83030a620ed407091b1020e042c5d28c9f1966058c25b8814876b01d465c81f51936072c043850d195e019405984b309aa133c3488cb119661c8c21b839d08d50ac60fa8c9b221a328c1da837f19560dec65382b10d190ed665382b1221a328c2868caf03ea326c012802901720ed4655859f096612dc75e80e1237a2e943b38c9e8b3f329c91f859e876b0ac491f910d194607d464d87770a1a32bc0fa8c9b004a00a405c84b3096e03846598105237a2e945dd8c9e856348fc03a8cb9221a328c0fa8c9b0396143465780b3021e02e41878309195632941bf83b50562167c0bd84c30a2640dc65a4075a21a328c0fa8c9b0396143465780b30afa131403a869f194e48fc371837f0cae32aa34fc0750a1a32bc8868ca30afa07d464d82fd23ca329203ac50d195e4434651857d03ea326c05c869f00ea48fc2d08ca70d1f0dfc8888caa80eb143465784c5221a328c2be81f51936072c043806501661a3c3488fd10e4601d2371c50d195e13140fa8c9b039602cc043910d194615f47f9469f8a1a32bc262910d194615f40fa8c9b0396021c059837b1fe616862868caf03ea326c08780250052)) (q (ReplayFast.packedGroup 6 0x19c47c78fe9029e361c20490da802f003c89b8ba50012326c00b8ca902c6327c206816a802f003c0048c9b000e038c89b8ba504160fec00b867704d61adc64f81c51986149c1024017800e038c89b8ba500f20204001801684d71034654420b801e05ae00380cb01720fd2040c0070012326c0e28c9f237a074c65a80e3226e2e9404091630b95005e00b8ca70012326c89b88c91749005e00780091936001c0719137174a041c64f81c51fb232a41bd840b0026022404391428027002464d8007020e327c0e280e3226e2e9403188c4801f001c0719137174a018c0048c9b19560744007900f0d861a7400b8ca306fe082c0099230802f44dc5d291f9002e002464d8cab03a244dc5d28063000e038c00787530ce2088c656807501723f948ed8c9f195209fc0b58ca0844744dc5d2803f04d5003e00b8cab0012326c00380c700ea02240458003001e329465882231942089476a8cad04d619c4399820b2232328a135c00701c644dc5d280750172039c03c91bd0609088e0068009193632ac8868ca306fe10ec3628f752461005e00b844e82d7001c06691890b3a32ba061c2230881005e0048c9b1956074400380e3226e2e946989137174a001c0048c9b02c6327c65581d101c601d405c86350eee09cc64e85790dea005c27f9224802f44dc5d28007237a00240718caf230211f424785190665002600380e3226e2e9403180750172002408581071966327c00b871902d6030c8ed83b51952328c1c78507195632bc0e382f708fa180a061c00700120ce4061416b800e00240858cb3096e12e48e28cae818705ac65180170e66030c1bd909f194a001c00482cf194210ec8768caa83f714fc299416ba29e030e00482df243a005c38c80070012041c64f810b1966038c89b8ba500ea11f425b87731d7632e465885bb194a0bc430381c90715005e00482df0ce2001c0048107193e042c65985070a0632bc65a84b7039205ac17b8ca9206a32aa004d21d194e07ec65182eb001219c438c8733018609ac1c4826d002e11ba135c0090ce21c640618ca703f6328c1759137000e1ccc03a8cb3021a12dc235801704d60dec85c40c3801219c465381fb19460bac89b8ba508fa32cc1c48503018632d2004c0750172057465381fb19460dec14382eb226e2e9400384c302d6072464f91bd22c60e742878009223e1b220b5c00701c644dc5d2806305620e24659847d02d507ee03a80b9229e05720b5d09300060e72061c4c30e32001c0719137174a018c238847308fa00448de83e70ea502ce2bc8470800f02cc0038caf02d610aa05ac73d09d502ce0598cb303f6001c6578071016a443465182eb226e2e9491f80750172030c65282b5195a00fc23f80e71d8619c4045800f0e6632c413584d106f646bc26d8caa856b001c657843d0186329404880b31966001c6578071016a02e415a8477235e038465583090bb50ad689b8ba500c602d491f910d19460bac0038caf09a232c426b8cb523c21b740598cb309b232e42f7832307f6030c65280b9056a458465542b5816a443465182eb247e44dc5d28063000e32bc2688cb109ae32d48f086dd016632cc26c8cb90bde0c8c1fd87611aa2327a061c0b3196607ec0038caf016a443465182eb226e2e9491f80630172022410f888f23e2403c2bc86d30e9219d40738cad087a490c23b8cb901be17bc06182b50bb20fec1ea90dd1955039e01f847f22f502ce0038caf099601c489b8ba5016a4434651923f0172142c25991af194a02cc2bc8f5f195a00fc23687310cea1b0c03c80e7213d11b60038caf099602cc2bc8477085e11b465881fb091512360e28c9e816711b46588007195e132c05c80710a1612cc8d78ca5221a328c10f81fb016a0bac03a883d0d82405c39782b5091a144c0ba80b28a1711b4658808b000e32bc26581fb00e202d48868ca305d648fc05c850d111e142c2ee450d816a443465182eb247e11b4658808b226e2e9403181fb0d221cdc0038caf099615e423b842f0915142e0fd80b5221a328c175923f00ea02e47f9837b09b70dfc8eb44b3995607440ea91c5193511b60038caf231615e48868007195e02d42368cab03f6328c175923f04e6141c64d446d800e32bc26581fb00e202d48868ca3247e02e48d78ca5231615e48f384458a0e10ae27f8c9b03a632d20fdc4b3000e32bc03880b923be32e40fd8cb5097212fc6598cb11ff6462c2f284f683f7001c2e5416ba43a001e22280750172001c1bd91d703f6001c2158cab0172071464f816b1951039e1bd8075017205348eb4007800e32cc89b8ba5016a48fc8868ca305d60e240738cb908da11ec6568e2123590e262be8388888b12f46588007196644dc5d2844508f644aa222c007196602d48868ca305d644dc5d2923f0cca0e220fdc007196607ec1c4c0e7197107ee05a910d19460bac91f84c50b45001e23280b5221a328c1759137174a48fc05c9133000e11f425b8cb908da15e465b8445194a024418480e100da326c0fd8389091d07ee0e881fb195511168868ca3226e2e9405a82eb096e48fc23e846d196e15e48998cb908ca001c2228cab061e136c0fd8c9b222a023c28541fb861e02e40e581d3038a327465a8c9f011e434c07085f703f6190226dd10d1946022425b9137174a11f405a82eb247e123e0319092888b) (q (ReplayFast.packedGroup 6 0x26a410a80bb0b8e44e44d545a18b4226764b68ba511b916862d084fd2306112c4cd82150176171c89c899c929b30841e591670a6e44c431185450a3210741e183c7129a13f48c1844b181627524a6c5130a4e2a6c27e918309fe083c3f4894d08962e5409980bb1a4247bc6914c21879632e41e5816f07860f1c65b8c29182a0f5474490150df63e4c826819b1842273a597c629165d32e64ed8527173532de5928cb58a4e2682659ca51193a29825e9cb1f16962f4c5ca4cb19f2e3d22657cc9d158532b62938cad0c5618ec3bd86f9195e268c72889b0995f149c81e8c0f132532b64bf899117a62602655c3d1077132a66288a9a994f0f541e88990994b07dc6c24ca39a4e397c6d24ca19dfe3b742f78f04993f414c3e64bd397a62f622cdc59b0751327631783e11f7a18ec294877b0a3a1be473f494983fa07c44cc459587a20d242ca86c6925b3554724815f1ba10bce17b82f31d2923a64a4892d03ee23a264dc18f1b09313e1ea8fbc98972984537881d153530b628191350a392fde875910297b30f547444bbb825206225d5c05909f901d6084807487d307541f44ba583fa1c4a24bc4972059286e0448f08893b042c24e4a198c9a3df24f7c4b723d5004e085801292bb076480249098ab63c6a476c0e51e0d0cd619a90ba919300e47c248c5831e3ae226bc1a309ad223e0428ccc90eb03a48cf483d87863642416c3511895205686b82a88f3f016c7d3441383963cd21f4c2fb07d1101e20384130c811e2e0748fff012d1e1e0ea864324051dfe9438f108eef3e7c7d44775862e17342f94773862213742fa476787e23c0a3b2c521035a12b239bc45d1bba15c42aa84fd17aa2f62393c5450ac51c860f081868e3b0f441dc818f237d01d626780748e270f548ab4703871e34522c0c5470b010c8e1e1864d06451b4e31486d301751b8e2e390a68da7112c7dc877b1c8a1de2357c23f21fd1a7e2b2920b06b91a466168c60893b133c925417f8a6a1274070853702fd1a3e2e285bf061217aa346c5c905bd19e604490308a1f143c65e8cc08caf041c109435d868a0d72303cbf72325180e7188db502c630f22ffc2a10bcb0c2c13d45e1989e25722eec5290a39176e0b983b88bb30f8450345cb808a114470180988b4f08fc3ab86e91a05168e2a28613242217022cfc3d51f523ef43c2853d0b3d16861ea859d1f79167e3878d848b2b3b3c3c887950dd21be4387859520991676294853d0a3a05bc80a45959b0a41b46d0422d845a0d522c6c01917920fcc452458b896e33722a5c1c5040114ce1a288748a63126c7d584fc829f15440aa81ef2442015c16a814e8a1f025465e8da9058e36fa286c0950586214a285cb0903fa2be2273c3d107c22cfa26dc4bf237513661ce84b71e79084606280cf04210616090818489af04840eb81848967355c57b448f8a462a42123c033057a0c24123448d8abe0552237c2f505f638f2236c2551755113e1d783a2888b193419a86108877178c2f0442b88be13f2205c3c10106016c77043e783e2455a1dac3cb03710e6e3138b7e872b0f1c1298f94871f00c401181488717024c26991d0802f005c6798ce3058233b21c4cdd71aba058463443338a4614947fe41df83be062a191c335084d0c162ab85510b690c0e50d852314310b7e2a3854a859f042c7b242b58686370a158c5c71d390a1e1e4915484e70ab4117426b81e63f220bccdaf207a0acc357817884570f2430f814509fa0ddc111c44b1bf1082e7df82dd0b8e485a0b5c0ad1069055624d85c4829f02bc07f8f8c821b345401a40c3895212bc05fc0ff015d02e6055845f095d02de12b8314810312e40ea875280eb0c3c8ea402b921235641ec83e11229005e00b8ec9058a3a0200bc2c7058639e2009c3030bfe0cfa007c0f5222d00361e08ee0801317ac26a85c4800f03b466e4005889e32a400282eb194e0a6c65b4005800e00340098caf000a005c8de4005801a44dc0158007021a003c6588c9f002632bc0048c9b174a020465180050ce23fa4399918b0af246cc3b4400f8012326c89b84c1097e003a002cc9f0102328c0048c9b226e2e940b1802b000e043403a800d002632bc0718079044600146568f5f0af242fc7094081a382002464d9137174a058c0158ca700ea001c07180cb017241dc33c86e50102329427390cd1955020603a800d002632bc2ca8f4080570034003810b005632ca03ac00d06f601d4651802b0012326c0039137174a32cc8de810b193e1d9c653407586f602fc0048c9b000e038c89b8ba52232328401591bd193e058c83b86711fd20552015c013195e005e25c91dc8027002464d8007226e12dc26284c3196646f4007ccb9005632d2006c0171946003c0048c9b000e44dc5d2800d02c632a464f838d237100360048c9b016e123405b80810ce21c6436580091936072c64e800f002e328c0068013194e01d40a783950736111465780c319424684652822b23b23e3c2c682e48187001c8de80c7018a44dc5d28075018632b423f90fa829f001c05b80091936072c64e800f002e328c0068013194e038c0659137174a01d405c814f194a43348e0414fa3b208248cc40b7801e005c651800d000e038c89b920d174900360048c9b000e038c0659137174a01d405c8089010e02dc001800d194a327403c822b23b2) (ReplayFast.packedGroup 6 0x6c2c6833b113e0364666807100d6018476f814d06fe30f475380f109c6424c1ef886a804f36a444b40258862114200dc58d00360f14013401b818e163400d8019179232643e387b10c7a0ebc3bd884f0dd2481a00dc3d70036031c01281491a91031e2c683c1004f009c2c680d9018e457c27b40d58c9a1842013c58d004e00645e483af0762213c3e3862b068631ec00c858d075e213c3158c9907621f1c15a87d709fa035422e8d8f11322fd43ff40d58b1a00641d7884f0762320c3e3402780e201bc036806b11422f244528e770a220aa41508d4901aa031c0139267041a13f478980ad1ac609a40de48a589fa112c2c683c106f208dc006825b0032213c44c862b1e9d22865e48019025a225c037806b054208dc450884f1e921dec3748bb90f8e051474b48a18b1a01bc0368bcd1a0e0f3c73988a4913b11ec7324885896e11aa2c6cbaf0032221464c8dbf075a213c450858d0f6207c469d458d803236fc2c6889d028a370a6dfc58d003222743e38dbf025a006445086290c761de43bd86e90eae21ac1a291830c52006444c85470c36457430c4dc38032228473a84fc9b7f00642c6889d114218a431d877b0dd21f1c826886a97bf094c143458d80e201bc2c685c70aae2f7a2c6c019110a22942c683d510d536de0fe85429b570f446db8f429b3704b48c14d918622363e1e580ad05c902c6058807a9a0f01c40369180975f2214037806d00d600645e48d8f0896341c5d7907f0f6232640f886031b363644427837f237d2ebe44287c71792006492d8d91175e213a6d4c5270f613646037806d073e0f3c8ab4d8f9a0e352464c84fb00da01ac7854d4980da01ac5e78c989a772f2c4354baf8c5618ec3bd86e900de01ac1a183591a762eba669c54719a533a61048d48990f0174674416982d2324473e8f3a98ff16fc2e283091e2d05a60b48c7f190d362e091879e800f3c7c78a84c31e2a394c78e8ddb000e31b23fac08f0fe9361e6c38cf901ee33ba6c3c0e901d63b8a670c2c119c11a9e1cd82e4802342cc00886a69abb13142384d599b4a37841fe8dce88a701242294d57897617bc278494d8aa225343474d3f96762dc45b98a8112522c3a698c5b5055534b610f82f1056523164628dcb19b9348e2af82b90b8107360e681cb038a07446ff41cd9a46070c0e68d9c9a47363c6c54bb39766318244ac3c7112934864f791412259198604886609a3b021c84741e183c244c2354c0c901ba13da2d0c6a90b42268a66bccd70c6d340e0e481d31b4933ce4f88f0299db01ac0278fb08d0f12ec3434ce39a5a001266ec03b01da059403c4cd181120ba48074ccd821613da661c74f213a3aea660c3ad233532f6256811b095132e624d91389967095c0f74caf82de261a653c55f04692f462cd8bd08b2b05cc6554189855a0eea0c3ca6d12de05cc52d40318312061c461803101ba11dc288439b873616541e58c469777078c0c347a387a21bdc655439b8b2a1e8c5dd8ca7195e149c7da8525073532be5dd87a3194e0f2c65788d913a132be5dd87a3194e413437787850b2a0f2c7d485232045272e4e5852516f132761768874989f35fc5894bbb8b2a0f2c1e38c388b370624018859a8f4716541e383cb0f4630e22cdc6351776061c46180dd03c6354c0f0859b08ed30c66b880350abe489a3d1c3c307961e8c2ca89a4939b14ac62749879d1e10023d1cca70b2a0f2c3d18987139a2e9461849cd8796261c3d18595136b148c47049878a4e1e8e2ca83cb0f4624ec29288e28f470f2c096813309fa1e8c22e89c88f470f2c0968ca7026632744c389b5195e059427e844b068a0f0c31e88b90ef61e0411b87570e5219a424184650f9e239c13c903f0aae2f7c4e685c70be61e8c3f44caf8e262742656c9950266245a653c59507962c5264ec3cb193a165458a4c9d8b2a0f2c1e189a506920f447a491bf23ee1dec3c2815f038a153437c870f0d3a0ee41ff86b5031e41b40798fcc989714945594c27949e14944b547778eee1002610ccd10fd9304e4a08c0f8a4a23aa2cec59d12f9302e014814897a70adc2e14bd18c422ec60ac812a93572c7429289a29343264c2928afa929b17a489c46a98b4242aa124c24904aa00d22d0cca713620f844c0459d8a4a2a422cac3c307960f1c2d086350b2a1674354894d0a4e167c607897e929b1aa42ce83c3078e0f2c2d086350b2a253464e852713011aa62ce83c3078e0f2c2d086350b2a26843548caf15f926862ce83c3078e0f2c2d0863519661652354c6a9133232744c346a99a9e42bc4d08ab50d52246a4d0c9a1209a2ec437381931db126860cd8197202916761e183c70796168431a85950c4a167454d89d1164e2d3c5758d4f07a23ecc0cd91be8b3b0f0c1e589a107860f1c1e585130b42189431a85950b3a149c65389a28b3b31442ce89a18a4e26c22cec527134626441a28fb5195a46fc83691f68b2b32e42ca8a99139e2d3457486a9129516566098c270a26149c2ca859d134125ee52d903d149516564d0897b0b2a263a4a6c527132516868b883cb02de459c294841d0a3230844a6862707860f2c1e385a10a4e2f444d58afd068a370c4934bd187860f1c5e88c4a935726ac27e918308962f4c10a80bb0b8e44e459045a18b4225d44cc89a71357207482a8bd88b43168427e91830896)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4640bc43df8bbe45f21dcc1db0ee2083208cc3df0232139c7d4877b0df2142c68383e10f420ee429485270f45142e7d48779132a1e841118d1089cf0f7c44a411982320f7c2738ad91f521dec3748983156219348ba8d3a89cf0f7c27385dd0a1617a23d1c16f02e614745ad450b9f523ef4285877b0ef21e1437c82230e1e0ee46888173166a32945ad45e996262cfc4de8f49237e1dec37c81930771177656c8ab113062afc38981f11219142e57c8995178e2c221efc3df082f377c08c43df89ce0f7c2ee850b082e2cdc7d487a10ef214ac1118b34882f0d247a48713082e47dc3bd81ed02be2e9437486f9211a36841e481451a09142e27383df15f2245c28591be8bbb2c4c59f8b69179607f449c441786923d243d08d450e2647dc3bd8785098e1be43878daf1b42415c174886c87bf2b645588abf159e2e9448643b59a5e26ea111c3e11e9640947d1852904460ee21c1c5290f25046608c8b1115ae2dd41f0862f1bd22d8424d83830a4105e659e814507922c4456b8b7507c218bc0bc84fd045607b40df81b9094a0e0e0b7851b207a14a45de422b9e7e1e8c294822382de14720bccb7516c22cf456b893716ce07f42958f3e823305e4111822b07060ed41a483df07c2313c7de877b0a521be41dc816f0a3a1f1c1f08fbd0a52313c3bd86f9077205bc28e86e906920464292819706b629ea1efc62b137a2a147d9813312710ed61158ad9149a260c46c813312190e0e5b78ad114fe0f847f38fbd02de17745ed422b956229743158343195a3eca0bcc18d044608ac1e283b507be17a420b83e102322a047f388d918de05bc096837d144104661f083490c56313c9008fbd0ef61de42e885290df21bc46d7903d070a0e0c0b781cf0232087c0bc4417950a3e641c08417144917a656c8a4d18de0e0420b89f287bf2dbc5688a7f07c23f9c7de816f0a5214745e443b5961629745898c6f0702105c4fe422b831a088c27383df189e1dec3bc86f90de208ac2f4862b06920ee41db8385070605bc17881cb0232087c1da8fbd0a5205e628e817890db03cc71141799f7a0ee428a8a7b18de05e21dac62b150a2cfc7d98f99237e04b451281ed076917a6627877b0df22b6452685e918de236474481ed13e604b40b783b48457313c3bc86f11e96139c587886d156229745898af907e618ac1c08cc51f7a20248df86670b9e336a111c22b044621bc46983e11129234e44a862b0c6e3ef43bd85290df20ee40b785150a3a26cc2938b5a912b26f42938b688f8f26e40b98b5e8457344c111c22b10de18ac31b877b0eae234c83d814507922f5468a84fd04461f1a115c86f11a641ec56c8fa90ef61d5c1158895159a2f54641489590de2b5444a84e715b23ea43c2870f0ef61be455f8145079217a482b81ed063206e44f9816f1dea2f7a469cad116de0f847d48fbd0ef61de429486f91e962d8c81e857302de14745ae486f9a0e2c2c5878b1310de05147d4877b0eae08ac46988951612148c58384fd08be320a44ac1451129234e5898ab109ce2c344698b069ae30cb43ef8834912b0ec444a4b0d9f521de47a585731611234e1f988d30b8e32e45864d6f8a2a1e825edcbdb16b9313e31c8fa90c562b622f4cad915ae1ddc55f45e78bce17a407044e7989e139c55f46cd807a1b32273cc4f09ce2be2627cc4f07a235fc56c4d6ba2423dca6a4c52714f91b4e2a386d29a7724347048a4c9a5f149c5b34d139306149c5674d07932a149c5844cc1825610ac01a406d80da06f2248c49119991dce3b9865c993308fc2994c83a2e2126c0c080d918fd2fce8ca8bf31b1d2f365e68a8286ff0f2c1bf43df96162db45b58b3915a20f7c53f4c7b8b6a30c615382a317eb040c7b34bed828a33025e6c23f14452f265b1852316b9225e19c88969773149c4dd40198032362a330c0190cc11fd600c87f4975f0064618479f80321e7a124c019049105fe00c817e80eb006403a473780321cda1c5c01907150fbe00c83ee8877006421d4a1d80323fea220c0190881229600c8ed4821b006408648a1803235ba44fc01922b1226600c90ac912f0064854486b80323bc2427c0191bf51ffe00c8e0a8dbf006436f4535803214d23ebc0191b251f2e00c8d748f8f00646b547c3803235c23dac0191a25103e00c840e8f630064911479d8032474a3bec01922891a7e00c8f6a81c300640704035803200d2148c2910c1d19960f881332509163611f869e89c7006405691950cba38d476681bc893f0ffc15683112435105e11b816a87bf0f4431583451f663f9c33391bf025a05bc18c81ed076a28721ebc2ad0b810e7e36c875b0592159415685450b810dfe05682e286fb02b40de433788c648bc27e43278032127c01a42b18c46036600c90c6818f006469740718032344c2ae862280df0ab4158406d9b8206fa035c019028235da030c019015a363c1938337232a06f43fa84f3092a358a013c4e50711006e23d8eb68033163400d84171792006c2c6833b062200643e187b524ea17d43b7877d1f521f2a00cc019003616342038bc9004e01bc036806b073e213c31580611ba23a7c6308bb306fa05840a28fb30f8d01865e4806d00de0e7c427862b0036163419d889f01b23334188807100d601846ea8db517da375c17b80f10cca398a030c89700da01bc1cf884f0f3a) (ReplayFast.packedGroup 6 0x33c10785390f721a44635884b10f247d444147b98f7a148c3dc45df91d6149c4a5437186e2094c46a85df04a61f7c2d88e0e91ab318c923810305c9177e1b880c70c9e380220bc4772486462c06f899486e716c466785570bbe35021b8c37104b2092c1b98457082d1af6492852b124d16466bc85be8ab3032c06682bd0bd61702248cab11255116e2c885c086f30aac15085910bd50dc61b88379069a1f1c310861f1b250f062ae82a287630af4634434f83a6386a187cfb91f522352185c55d188a3dc42f542a389321712140c69504ee31a2127c1af095d05a65c9852713a5031e1d881690782093c041840b069618d414083a51ece056406280c70aba489a127c24f1a6605a41e08c40849f093c0b490411e9a096c35e861f0c420d34676845b0ae9093e12781690782094c1968cda849f093c0b4828f00a20f046208f6704bf3f04212424f8fa23e0c0b483c106f2013c3e5834d0c3e4074127825f054610942f2830b07320fe423a8b5c84bf05a41e08379009e2fd2127cf8302d20f041bc804f203a0a3414e85b51906109418783f901923d9a0a0c141049e097c5ad4339976637420b4cbcb0782457c0b4834b08160034913813f065332ec06c416982d2413c1d883c12082362c28284fd027e0ce4194879f06d24482194c3b11f06154c1a685b51b420ca45e6433988ea0d3a0b4d04f07620f048208d8b09fa04fc2ac849104b6092c3da85b51b420ca419c81690d523d940ae8a1d0a221874224416982d208aa248c3c1076241046c58f830aa618841a68bc7045616d42248da1092205a22acc3b120820f046c5834f0ab212642244bcd9f060a9c1a6827a869f156460f834f069a2f326ebc1e30bcd375627d836306ed372e735847d1ccd328e25285bd05c131ce92e8ca298e331c4639847b08fe3ca2638cf2518e211f479149b588fe11f477648e3936a238a6e1c557183d314e61b8c5d0582314a6e0c4a9231605a2620d00b1881354e83d81451aa536fe05284f697f7397c5fd4c7398e611e463a4da1855220542f28da09b531644150407580ea1caa646cc8d1879368606d842486e71f2c1b94d93893231fa6c8d1ff1d86039467c4c8d9d4611f47534c698012170262cc309057931162e085c301260362620d01d06f101d69048074987f3a1423e8e868037006c61f40db8196036c1064c3f988a30fc23c8c408037006c23f847d1d69006e00d8ebe98af315c23c8c5898c7471c7b3814706f11dfe3bf8c63191a31a26c5c4fb1aa7115c6a94d7f84323e6c7fb498b98da3c7423e8f148ab7149c4c545598c4215642ad83738f8e0dca631d27708f2318a255c0930955227e44f84e68c17408422e860a8e971d2c31c4c9b97b2326c8264d77846e0b2a39ac73517ad2ace8238ab29aeb0f844044d578a4e25e20cdc19b24310b8e048808d05c53526048808d20ea0b824b6c96d0a4a297a4b8cd4912e115c62d785709aa72f1c1b94d3b855a36ba2a7c54f183d34be0a1813d113d34968c1916f028604f4810889e8faf19743eb8d628ee71dcc6c74d21889604b48c34d1385da3b6a26cc43109b12afe55f8a9a9a2307f46c88402850f0d8c14347df86621f7a683cf4105410bfe17f827a9a0b349483f47df85ba0b947a087de99d3066c2bf4c239b3615ea5f0c5b31845239612d8553a2de40842a991828f6723945f087b316951f062d987c080c30f2c03049c9878633a24d4c0f71aad07ee25c81fa840703d4101458b81da162a32fc0670cbd1a1e177868689b311f426c42b58c560ad2286c3110a19262607991a4801f072400741fb839207ea101c1c904051cde8108736889b11342a4856291cb26a447281fd1391243e487813313112f2e0a2907b07622f2a197c0a7065d34067958c7908f63c9a641c6310c42320c3e54cdba48e0b92665c3f30fd23962656c5270b412b9e4f8922c95bf2b7c2918ae6990711d42d64c4f92a22d4c1f389d497bf149457149d1a046148c29289d097b734545e34bcd8f8e1ed41bc4bcb9a2a2d7a4fac9590a4e27d25e3c34d0f8e10ac3e54363869a0d3c1b1842b021925164a2852711c92ef64cd8527163d2ee6175878a974b3bfc77d8ef91a4233d2563ce151dfa31847808e491aaa231628b88c488db0f2c054846c95732ae45634a558c562952305cc8b113d061e0c3897a826f0cec15582a9026e0c343054b5f828209641258b5a96bb07a42884141879244741bc81410f952d6e1e4806b0f960dca3c3c4c70f0d2cfe5628ae595ca2bbc4878ba5156d2cde3138646966b3d243c2870f1a8a131c5e28d29161b07241354b0785020a4c1d24af985560e34152455584ba093401a45538aa615543e34ad588b2139a568c40521d12b362a88d66957f29841ea8a6e9563239c0f881f7128d01d671b844500ea0c8a4f9c4f509e603824d9c52712ed24fe291893e8853081c214460b8c9a182a4cac4150b8514de29b8d52926f013c27e491780aa0b92486c39b05c51f1e0a387c691a701ac0df489580be332a437c1e901c121b61d585a48f8f04fc01a47a3935214945a147a1a08e465c82b4771981a43622f4c3d507e5177617680808a17047c1d244e78f86489a20bc499018508ae08c83b5082e05e608c8b67177204645b38b75167a2c4456b8b6d02f22a0c2918b61045614f49318d01062208dc6c78bcc82f3)) (q (ReplayFast.packedGroup 6 0x14e47280c700a602bc1298331067a05340bf80ad1959053602980af068e0ab415f80c70bda096c14c8b9b164a2ba445d8b4d129622fc3178f4306923d4c37d86ff0df21bcc3ca87091c860e147d18ba708020be40a684c704d50a6612d8053015e0d1c15680c705320d84593908915d50d860638053015e0d1c156825b05320afc2f68fbd07e63ea4263877b0f0a1be4387840107fe03cc17783210dba0d8484483bb10aa34721b0cab510e621dc59a4299969e2bf456186270cde36ba12dc25b00a602bc1a382ad0662094c19e80c705320d84599895715ee07f437b8f4286c302b465a836103fa100438486f91b5e0eec291828715c10d8647589110fba329214ccac916b22c0c3178daf0dfe1e542b98649078e2d1a12dc0af00a60d1c1988253067a031c15680ad04b60a643f491bf0a4e264214ccfbd1f5214a43c291670e1e10040fe81f711c5096e12d850f160a2b2c65883b684b73ef47d485290a561dec8b386f915f636bc560417f96b642bc8154179893648ac0bf40af80a6031c057825b21a205e212dc0c704b62fdc05787af1a0a2ae2143c16f22e1096e02980c7015e05e61b98faf20c6034c12d80c7005605e41e483f1028a41fc1b18d151baa092c14987b5124e05f480284a711a5096e0158295050d02be3d780c700a60fc4015817901a602bc86882990936083c12d83650aa6146c294836111a9096e107828b053e146c294881511aa096c0f9c1f30bf607f44e74299815e311a12dce551c66306c2be847d1cb617e472b40af80a61ebc01580c7015e0dac12d849b041e0fc4298851b08960d942948af311063ef41b087e9053e347c60d81611b39096e3d18c930c721e1438787791e9618fc10783f104b627441f98fb70b8e0ddc6d18e591ad20c4414c83ff18f2059435e437784b6324c31c877b13a20fcc2e38757053613f4225860f09424632057c0af23f6126c3d780c70056083c1f88fab0a62146c2258dd50a52140c579829506c2220a1a6caff04462d4a057c0c702f21e8c02987af01a6031c1f8825b06ee154c27e844b015e08dc1a6455389f6154c6804377818e0fc4029802b052a0a7c87787bf015f02bc1bb47bf89f631c23d1c7b317ee2cfc8df87a28f5f0dcc02945fb925e07cc4d7411d976e047423f889c8b23124c24d868e80a72394029450f960a0d24565449181960c2c4ca43c78a52459a1bacc7902c637821b8c5b51b810d866b48de102be396219ec3c705c90c3628781611759096e2d0852504b62d244d583d115c5096e12d83d907c2268212dd06f1581014e01580c704b60c34923829905260a2402983c9028a41fc86481be80a7491c2da864f041e0fc43df84fd0896014c5798f671d1a35a472c8eeb1d6633fc185804703321fa417582c71182239c2e4878a861b031c3278faf0056096c063830d02f20fc410785b50c9e345427e8e010896105c5798d69124e31e472c84dd02ca1fa43d988e90d1a1242186c64f0f7d0a9e42588ea852331cc5fd8bdc84b700ac06390c506c2370a069d18b082e00cc2c840af8c4231345ed402b818e0dc418680af04b60cf422f8d15089622941f883c90c7e083c1488bb301a60a9c3e58237156200ac49685fb1ae612842db916485230cf4057845f1a2a0a4405e8297018a1f2c1ba4291818e0dc4452830d015e096c19e844b15e60f24107845f1a2a0fc431f80d30f960dd411b829100572bcc01588d50a52459c1a6c92b188d0a461ba892d0bf635cc25085b70521096e12d87e70c420dd2153c375069a0a9a2fdc92d1b2a140c563444188820dd219ec4fd015f13ec1b883c9028e0f1c31f830d06de17ec19e80af027e22946188f671e820aac622849d096117ee1b880c706de0f240a3813f06ce0fc41e385fb21a21ebc7f79091053a3d9c06280d9142e1f7a3d7c0c7061a0dc42fd90d106de1ebc0bc8147027e0d9c45283f1078e0f2406980d9178d17ee1b883c70792154c0638371061a0dbc3d78179028e04fc1b388a507e20f1c1e480d301b217ec5e3cbc7188a16fc34a918b054218146384bc78bf2285c63845fb828e04fc06383710792034c06c88a5061a0dbc3d781791a6e1e043af8c93078e2ae45fb85470bf631142df869523160a84302877e8bf7171c2fd90090b052ece0298f5917fa3d9a452c371078e0dcc18643b1914a0ec4068c55f01a12d7e123803486cb3654281851c861b0dc4186836504b60dbc11b80c709fa112c5588b5e86cb0d946e1430d861a0dd465d8bda974b2f8c25745539fde4244258430d974a154c0a3813f0b6a30c47a08329188a0c346344ba586e20d9c6e140d181b203440488c4496bf0fc42da8f028f7330643dc8e4a96bb2d7c151c55d048f091c151437186e2354c83f837096b72c9c5a783d115d50ec634780df07610c2e06580cd0bd5034606c85b901a20c2a2c8c55d0b212ac65fb892b21a1274e2fb86409257324c7a7492798f23cb423e8f2a918316d479742ff9b520aaa153c2ab05fe0a9a42dc85b118118262e28c590b7d0a4614886088423084461048d59106177a0f9c1f303e22d32015c02b11a924961078cca91ab0fc410787b31c91220e7de89310fd246fc489484b929607dc4974815972e149c4eb47df9b2e2e92069c3f101a51ef62da88148f7311ec7264371818e0dc4062904b18c6034e8fd919101a6) (ReplayFast.packedGroup 6 0x1bd20b8c4411535053683482670371019e2ad8a58809b00ac0b9804d03f20afc033814d0c5615ec31c877b0f0a1ba437c870f0416481c0b8871d0336248a0b8c62b0c721dec37492070ef21bc42bd891506ee1be43749207068618ac1f08daf207a33141c28d2d02e21f6c367420b809a18ac31c87850e1e1de43788f4b0ef61be45f282370b42082c10f839b17d1087e4d1899f0faa0c82105c62b0c721de47a589b1132607dc4d6414d80ce07e415f8173029a061e3bd863c829b05340c3820b18962f7c2a98fa88417061c37c804d0b4225fc4c889851f7a145474441878c7a1ba40a687850e1e061c1058553209a04cc489420b8eae19bc55e419384a617ea0c3c6f90dd2053402685a1131a25fc4c887d308020ffc7de83f321e6411c07983170392173c11d8678829b01345658aaf13022364099890a80cf07e415f804d02e61e9c31c877b0ef21e1437c8f4b0de21c3c1978187029a25b47a18cab07a2390c1a48e2908020ffc033821f05e203cc33c819312fa25e42e78ba6829b126c0a68a6714d63514105833c830f29e44bd8287030d0cbe02687a70c721de47a58a4b14b2292440e852922ce309a190cbc10a1d07de2ab83d682e701340fc832f03ee17b44e8804d057e05cc19085270b423ef4916852b11c10c8602689a482e73ea43c2870f0ef61ba4026817f1a9e3ef41f98359098e05cc1ff840101e60bbc0e4901f064224a436e887710e61d4a0b9cafd1586269c5a081731fcd07de3d386390f0a1c3c3bc8f4b0ef61be40c3849303ee2a44535897d0b2a29620fbc3c3194a36f40fb4493950e05fc52889750bb629821e1c5a112d615cc4b9432f83f209ae1cd8641014f126c8fd84930a42459c0f1826b095a029c44c843b17a509ae2fe8bd313e5061e0c38a7883f30cbc2d286490c721dec3ab826b03f10cbe313862b0ab61e9a0fccf990b390136015804d03f20f0c65486410de60e0411b906113a2149c24d917122ce2c9c0f186d3065e2e642f391388de71fbc4d1899117ca08dc369832f13b227442ab917122ce375c5d446c7855a0ef20fcc6c7009a3e644fc89690c5607e409988fa8d8f01343d386390ef616743ab826b893614c4779844b005e09ac2b146499472149c4b4455b9f3227e21d3c5c7074d082e2e39138809b00ac7d4877b0df21b1c0268c391f322f9411b820b07860cb416e8d3b1629082e10585230a4a2582105ca270a4e257a026c6c70c923ea43c086690ef61be437483fb0de60afc1e18adf18720e0411b86f70ab6082c1568b15209a45440cb804d0a46261237bcfa90ef23d2c3c086690ebe151c63e88090b9222dc3cd853b1902075403488591a25156e2ad89ca8de727d46378c388d8f3ea43bd87570cdd1af62ab85fa8c9300ac3268f7d0b4b3ea43bd86bd1f3227d437486490a4e149490385a5144d1af67d4877b0eae30e4337c5fb04a614c22d2cfa90ef61be48b8816f0b4919267d4877b0df225844ac852312be45c40b7903d12b517ee5d491670b8e35921ebcfa90ef61be49008daf0b8e0f5a2d2d03d11e107de0fb87768b3716c403a45538ef61e1437486f90e1e326a29bc5571141143e5f283431a8a362469483d90d8e3e242e781d3182246fa271cc7d08f21e6a220cf9914710f7e2d883de87930f2c27143b79a2a33021d8c02b21b10bee17d8786875b03d47f043278fca0c9a1d1c0df12990e8639583231ef603ec3d8439da4164a421cad1fb11410dde5828a79126238244d8436f9a5e13f21b5c3af0645007e00f814300d90d8601a84750a210d1e0ac83a8867b29ac5328bc114b50c3e8f98f0f1b32109213ed0132209096677d8eff08fa3182125c2f1210508d624d8ba90d1e0c2c2678cbc8423427c80c8d2c828f462c92185c2827f38bc6d98163186d02be2918a3080e3316c4da8c5680a7259c2938a36805700ac5f68052805701c40a3813f00a60d2c1d680af04b200ac42d407180a618d41a583ad015e031c8b9807109fa092c1b0833d0b36083c220827d011a412c3f6889116ae0842015c02b23f6125c09f87b5046901c601591fb22e618d41a580c706c201c413b8159068e45fa12cc0d9244d091e5808034815f02bc1ca8052815f2394057403d807a0e72061cce31a5502be0578247018616c4015863304f20c6a129c54522b9030e0618259049608dc1238053069602bc063922706c2157413b827d05061a54129830f06de04fc3e38641188a023404985fd09590c3e069834b244e15147d684fd1bde368c22585c706d62f441b1904b061e24943bd87570ace21f4468436ba3f60d9629b89f286c30d2c0638635244e0e941d0855d02b2412c3da40c3848e014c1a580af018e45cc88e8635028e04fc0618baf0122023404980c5188a12b47b38360846b45cc09f814701b20d2c88e80c7092e1f1c13a823505760d1c81d436381b22d7a1b0c5f900260aaa1a3cbc31b92147217cc49b1de5091e029834b048e155c913424780a602bc123824b04b20be41a58347027e034491343478b4a13f41d8833d97a2359a17cc2470496014c05785a50696031c24d917122ce182489a861d074a0e8c13b8dc8848f014c0579173027e051c0688c4d22e6051c12387c704ea31ea061c457246e030a14cc5e70b8109ae2a2860884b7151c2c142538792031c6428b5c829b0a1c65540af875a))) (q (q (ReplayFast.packedGroup 6 0x22f427d8da6803717b422d898f093638d400d43a38bda126c2a8845d029e15d471a83a288c3263c22dc52715d109ce4c78af700560cc452b8d8f243608dc1398aba878f0fec2598af715760f1c224802b14ae192c3c886f9050e2f621d1d0f70746473a220c23f088111262e385c919722bc214cc44b08ba1122036c095089611742528ad715da139434686db15e20ab487e402795d20f144fb88650412081c01380951fd613f4225845d15ae2bb42728af70d1a1b6c57882ad0aae0a62013cae91222116c0de8d9509fa432456b915f00da190457a8421004d116e0d18ae90a4645c4570444990fe2bb2220c02b14ad10b61cd82e5220e3332214c5f90d5103a60748cd0884f00fc03d8e1f01da38e220bcd5907fa058c62e43e59806386423e8e1687af33dc5da847d19f10f46031806918c90f0e1c781490f86142a1e0c1d11d850e7e31f8da7037a075c5ff43859f9623e21bccea309863aa21bbcf67017a24da1b9d16120b20b821b8c5511966203c56a431b8c6a0c6a1adc353176108d62a88234869f31f429d88b6868304b46d341ef854600d42aa846103dd0cf62a88ba8865f29c40fe89008657155c34a845a8643098c3558c0685a727cc258417982f2339a002c00519c60b1c6a140e185a60f14216842704120fac070431b86a637b20adc15b03ba4602070c0e108762f9c4ca42f78286321c27e42f187c60f9476d42d3878a0fb421442cf86a209d47b791f3194d0aee2a3858c84db155c23a849904d903462c8917103020342136c4570891091e27e8143027a0364123422d893238d20b8c63304f205c200dd221003636fc7c6405780ae02fa10fc8390a4620c210bc05b04c507e624a899482f3171c1cf41718b620c6a054c0a9003d04ee09d87d6813f0f0422b849905aa12ba038c04d00e202b41e582bf013e17b4003818d00560cc423683f102e213d487783b31ece31b47728cfb1e060bb401c878a82e301c404f804d0662363c11b921b0cba358c22585bb0c1a16c44954071813e05c431e877b0eae13d4026837300e247ec24d81f90a6a178c10b4071813e05c400383730056158408c83b309e60a8c23b83f10c7a13d4026807102f23bec2fc860517aa3d9c630847b1df212842e1817f1a0d085e24d91fb175226542e1832b1e8214840c080d90156225491041f9893617e45d485450a4243bc0d6915d244106fe040867c82e30134003802b013e05c41b983b31bc618f40df817883d7115c24c84a882f3001c1f880711e0505c604f804d188605c48fd849b02f214842f1818101b22ea20b8c09f0b62001c31e802b076617b4026818d0ac2034c1f8811900e23bfc77d847908fa3be463084fb248e0a7414b828d1aaa33d46cb8edd1d3e01045dc4071800e27c40b88f9900e106fe8fd817883730ae41bf419b89f606fa0bfc263044a438204fc02b013d05ce24c8034813f0134003809f0c9e3d5a0b8cc01070222d20a0cc8b049104be82e88c8813f001c1d9804d013e47ec24d8bd522e2459c32781810c820d8c1948dbb0eca123415d8ba91eb2133416782d306f1027e003863d076601342b0809f025e0fc43188bd5076205040388e8302fe148c52f8a6d0b3e2a420a0c8ef13ba2b9c4f1412f8ac2001c3bd8757076616d41f88f03157227c40389192813f001c31e87810e521dec3748757076601340c685611f320e04120823b023211340a08dc306820d6c318855718fe15e409684fd0896129425083f113e23bfc67a809f0d0240340978483096e11ca097c08500c609f40978658828316d41f88cf280e31e14387877b0df201c42918a4f14be36ac53640718f0a1c3c3bd86f914de29446d58a6080cf37cc71a84990281001e01580068037037c24a89950033125426784a8800f01346ef804d003602b431e877b0eae001c10382090032112c65d841b2436363c15b823701c2159c90f84950a8a133c2df4019809a001c1048207003638d432e8df3099228743ff82b72435001e026801b015a0f1483e919502e23c6409e8d9500ce115c01a8f5701b20ae4691921b23460dfc2e284d5093a3d8420f8f670032089c13485871ef2001a033c04d0036465409e83c502e241f471a8499006a0ae410f401b809a0f148af804d0036082410383c50ac21f44033845708be3d9c08c80710c82108403681730aae18c46e181f918fe46a468b41738b6a105c4c5406da196129c25088bd22ce01b406f84cf005e3432038c4fb00cf13f4026801b041206bc2578be30961006e02683c50c7a1dec3ab85610036112c2b185450a8e019c3188dc318fe493424d84a509f601b2033c3c522be16d42c884fb037e06e49238d95052224fc4a3401b809a0f14320863d0f0219a42b0915f023205c483e83fb031a13f4096813d01b20d8c10b820b02e63eec7c684b10952019c0d4849506e215e43188909045a47cc0708c450b8e0fcc10a83cf0a5207ac283877f023a006c20f82f700e209b436286c30d6e1b8410185f10ec105ce354819b035205ca0cdc3c503763e440cd420b84163d9a0b8c1431a11019e03381710af6123a116c22d0c45072e0e5834f1b19072e0e581cf1bb1099e1918295088a213c71b421f865a486a105c1051f7507e624d8ba902aa18242f38661109e0084347851f2472487a0cdc4a30b8a18242df82bb099e179c2f54173a442) (ReplayFast.packedGroup 6 0x18c07f8ce5007202140848e3102163a6406480c50c0605941ff8d35023e141c2818ea306f23aa40e48419060e19c433a8719131203a487d846b1d3e3a54750842f21f208cc02e80348833041461e81091c62180c0b28d350a0e13ec90941c3820a30f407f8ce500720424071848f08da3aa420c9213038601ec261c5030c05070e20c8ea3098a11b4754810b1d320bbc0828c3d00c603fc6728085021238c4071867109861d4c0e18e0689e713fc754446d891e042c74c82ef0b8e041461e806301fe339401c8085021238c407184c703921e5c806867508da484c839810502121356283860288db30f447686030a0e11b475144c38ce619fc338810b1d320bbc0828c3d00c603fc6728039010a042471880e3098626243a98e9f038a36d4092c125013206348ec44c389823a9428c8f7e89671e24738448f821238c4247849f839212760e28ea90927140c6da448f88323a8c262810b1d32041461e806301fe33940848e310f2e19d466e848d89f634d222cc21d1a6910660858e9905de041461e80ff19ca00e404281091c62038c27f85071d52180c26381c920e5105e2508ea4880b30f47538c8d08fe3d7475043ff9c6230f430181651fb634d21bac49b07c20dd42e391670b8614a41568fa320aa36ba1dec33d0b8e0dd21c9c1bd055a2efa0c4c3cb1f521c4c1ea877b0f0a07b437c870f224a0ffc188816f0312486a1c8d04d0dce40941a283cb06fe363c1568311077a21840b781ed22490e366b68034870f06048b843758c5e0f8432387910df20a1c81e425181024262116d183027a08b42a8880f204209440dc8034845b1164116436581b2164212dc25b16590c36186812d209a1b9c37490250e12127c879430d815a0f2c8ca81bd03da32ba12dcba304b603445aa83d506ae0dd41888365208e08bc37686e7055a1d6c7a5830d243628fc18c8ba10b46035c2b28b9c86cb03445aa83d5070e43cc37c870906ca2e5a1c3c23706ea0ab41608a3f06fe0d5c186437586ae03445aa83d507fe1e8438486e90df24134879812d055a08dc186837f1a7a460c5ce436581a22d541ea8fa112a50c360688b5507aa2a944eb866512a50a263268f56850b27cc3f840d1902a2e5c2918b891bbe2f54068425b80562a92123d0d100e22fda121c43309b6342c04c41f1899a21ba095c621025504fe5378a970632278a06ac62919a63ee2061c02b01aa2a9c13280c303e22a8c597862904fe18e43c0875f04b6119453c828505120a2c1d98907071a0e4c1c8813f0b8e18a431c87850e1e1e0c3a88a791536090c555857f13da363c6284243920e2a6c30684dd1b6e14a428841f184fe0a2c8a940d58c4e00ac0618285051209fc14582650c721e043af80d5071a09dc1c8827503e2454c1218a7110562cbc12d84650b8e172453a860d14de148c1b28a6c848700ac8a9824312021eb4597846511fe02ec293844b0a46237412388fc848700ac31386390f021d7c3c2870f0f061d4409f8d850486096c2e385c914ce183426e8a611b6e190c91642438c4e18e43c2870f1b0a454c53141f1805629cc1218902827f07b420b81fd03e204fc6ac86cd18f1090e0158a650e260f541ba40d5a2a6189c31c87790de209940388a7114a6390c53140c384fe0a2c1d78243000e454c06a4005861a0014061433580423cda121c02b070e27ac19a83af1e820fec142828904fe0a2c6298aad14ae10642468243080a3b5a246ca57080a3baa20cca571d1a10161f08a68870f0ebc7a0828504fe42ea19ac02b075e3d04142827f080a0cd416e89ea866b0ebc2f2802f2066103401589051e820fec142828904fe0a2c09f8c53070e12340b18c5281ab0ebc0158a9d1542294c06a8a9f066a2a8a1c3cdc50486373a06ac28b05120ebc0038f4107f60a1413f85ed0c9a035424684190c810cd63d48a6281ab3d04132802b01aa29548a98a9f1202294c19a89e518a6058c31b87790de20e1a06acaa91542035419a8577094e005c4f54387870e0d24531448d984a38bc72382431c7d11c6238902106e111c68108acd03de408456680210066227a236d0fb08e23c342be8ea088c316d46b0444988922dca22dc55122dd112622d89b916e2118459d80c70892118459d80c715022dc45878d9b11b111865b88fa90ef61ba40158a8108c2411c587446187f62dc47d487850e1e116c4dc8237161e34fc82b82ad05820dfc510445b8a4e2d92224cb6b16e62a046378a21089208dc6a68b0e889302b41bf82ad106a34fa1e3c3d50e2624a47cc83f31f7a199c07981c905ea17245f542f18fc617242f883f305e232021d1d0470dda1d6c8c943838e1e1bbc37f8c9a84c32dd459e83d516210946130825100690d066e58c2485bf18743108dd31b990a662ec89f6836b0bac60441ad836a06b41ad427382e201c2036cbd50a6d009e112802b04c5006e2308abb031a126c00d8af51f162bc457b80d70c5a2bb42a380270c9a2b24259827313ee00ac2208a57068a146c60e8382804f126c00d8af51f162bc406b8aed0a8e2bdc3168abb1f5e295c1a2802713ee110428d8f55183a14a42598792804f0e6c320401b8036116c4c78ae915ee0f1c56482df13ee00ac52b806d1eaa0a64013834085bf006c2258af708920e8c57685ed08b6263c24d8d6309ba0b7c5789139099e02b41e38ac91eaa)) (q (ReplayFast.packedGroup 6 0x3a7c06280cd0196070c718879d1d320bb40c28ce5020230f401c8085022a038c28183c11b69070e74f811501c6071c0e18c3d02063a6417684ff0a063a8c6da801103f7057c24641c3805a04947534185805a3a9c07c80fb187a38c4092c4ff03863a8a074c1851c0d000e00180e91d46049467281fb03fe3a8408fc02d1d4e040c74c8115044a3ab42f78f9d08921cec306867f023d0896034802d1d4e12dc1198e9f044a137a119c1011c62040c74c8085131219f408f8eaa844b10c408a8513044a381c28c8cc31d4908960808e31022a038c0c885ca83ff07ec0818e99024a33940168ea701d23a8c08a81ff1ce21e2434287431f3a3ab407f8eaa83ff000c08a85010a060e94311856d045507ee0928ce501d23a8c61e802d1d4e12dc08a80e3119200e4339867b0cfe1d0c04c852709d50496001811501f203ec61e8e31098641e40168ea701d23a8c25b811501c619c433d8743024a13b20e1c5030b1636d2092c719000603a407c80fb098604947508e3101fa3a6461e802d1d4e3a8c25b8069022a17b42f78ead03863a7c86985792116129475241c3879e0ff44c48425110d049607c8c3d1d460454071803f00f60494338412f896a3a542dd8ea4824b00b4753871913dd03a627f8003819a000c01e8ea31d5601662828d6a807b3aa401e8ea50192032c066802d1d4e14fc718877d19ca02140808c3d00c6041c74c84b9022a01641618e950b763ab417785ef0d0e1a6429690e30e81016606480cb019a00b4753853f1c621df46728101187a045409786a2807b00b4753853f1c62032406580cd0efa33940808c3d097210dc08a848b05521cc2001cea900063a8c01e8ce500b238c4032c10103fd01660428069005a3a9c25c811501c6019402c802d1d4e12e408a80b5187a040c74c82e91d2a09f439e900d0b763aec75240b5805a3a9c25c811501c602d408a802d1d4e403433a88ed02ca34d44f784fb1d41016675680591d32041c7188069022a00b475380e903861d8c39e8739024a1d142ea81fa838700b475384b9022a038c2e680b5024b04548068d5c81d338c4042802d1d4e12e408a80e300cb003c84c4059810a01a40168ea70972045407182ef0bde26a41d6873b0e7238c433f87530102347408081d31d3e381c61e8db50072049201ec0031d4601a47548115005a3a9c07e80fb1d3238c40328ea5011600f475682ef0bde0eb201ec0f9187a00b47538ea9022a016401e8ea080b312e442f403d9d4a022c07d8e31039203f474c80f9187a01a40168ea7022a00f474a82e90f1a03a41d6403d80b23a9407e80f9187a00b475381c3007a0b5486a8026807b30f401e8e70838700b475384b9022a038c338867b0e321d0c84584f101d315e42f6830a80cb019433d8743022a00b475384b90465019607c8c3d005a01947534003805a3a9c75484b90006089475280e919ca03e461e827d0e7a19d4032c4a500c903a67548003044a3a940e18c3d02063a6417782e901d23ab2154c675119108960168ea70972045413e873d0e7619d4397867f044a3a6407e81070206339461e84d511d9089608a802d1d4e0bb417782e91d3e3ab474a82a919ca1e24738822505b63a8402f88c9187a040417d84591c610b6e16d876b0a26145c0c687211c0d0bee06680c5087a00d423b8f790b2e048a154c0f9187a3aac756802d1d4e0304032c0e71d41000e0168ea71d5212e40328ce501f203ec13e8c3d1c6200b4753811501c61354001427d822a00b4753823381c613aa001c0630e7a1ce433a800f000601ea032c02d1d4e3aa425c811501c602142838db500ca074c7b141ff987a070e01c802d1d4e12e43d281159d5604540168ea7019a070c060858f1d4210148c5810301f23a9474c8ce5023e19f438884b4838704540168ea701c6033475681c31d5207fc7508f5d087a15e42c985071b6a01940e9823304fa3a6407e810719ca38c4301853f091a06647ef854c84fb01947548ead005a3a9c07180c90196031418885ef04fa339402c80fb0f8638c41fc84251d3e224c17d427d805a3a9c75685ef05de3aa425d80e3010a48ec3a485d6846700b475384bb01c6040c07c8e9919ca0bbc0429011023d07fe0e18ea9005a3a9c25d80e308fe30f408180f902023a646728e310bde047c29f84ee838713fc08ac02d1d4e038c6468ea3020603e40808069096e3a646728e311d56021408f867d0cfe03fc75682ef20ce003c24e40ff82063a640168ea7096e03e4672811f0cfa1c4407f81151d4903fe0818e990b763a5407f86cb2341047e3c480ff852e39c2074c5bb1d2900b607f810519ca30f408f910503863ab408281091c6203fc672810b1d32038c33886730cea1c4433f802d093e3fc469a81ff1d5203a4755858f05ae462c2178ea5097e122a074cc3d00c600e4909837900ba03a47558e95096615bc01382bf013507fe61e803909fe484c02e8eab0f12026c73882bf058615bc0138e94805b08cc0ff8ea5005a13ca0ffc10b020a070c756823308860b5c154402d821238c424f80e301fe33940828c3d023e3fc469a86770d6e19c403180c9005a09f40ff818d032245b4703427d82163a6408f8105187a03fc672831304f908ce75186711fd2047c11984bd06f23a942818db5082609a470342338ce21c6487d8ebb082e3a8208fc105187a) (q (ReplayFast.packedGroup 6 0xe0c6800f1c6200447538045009e068c0d88e0709f63a84602800b19ca011461e803901ca004475380011eca13dc75484c90005013e0078e3100223a9c0228c3d1a6a05846da895d078a013c8af88bc809f0f140078e31008a30f469a81611b6a076400580111d4e1334264851b031606f2022c0111d4e00f67ac802da12213f2005c0111d4e003c718802d0156002c7b68c3c8017004475384a31d4a003c718802d034a381c0d78d35022606340b08db512ba013c281840908363aa474f8e99097e145c17680ef001500b60078e31000208349238c3d00c6004475384a71d42003c71881c103ae07740ed81d91c0e3aa474f8db5010e058469a84231d32128c07782ed1d4a10cc25f868909b5004601e802d1d4601a4008800f1c620004106820f0382075c0ee81db07f6381c7548e9f010e01147f79109057e344c74c4045805a3a8c0078e31000200f410681d91b6a075c703808703b63a7c0e08f7b041e036c25b80690022137461e8c8d01e2058469a8feb08360c8c74c868705da3ab480785eb201a02ca01ec02d1d4612dc00884dd001e38c400081af034a34d4703803d187a32340b0803b1b6a07641098045009f073c2818ea8808b30f4043840908363a7c74c82ed23fd00f69238010806f01a400080bd052e3a847388431009227bc38d86bb1fa61954229823b027100b60089247002213740078e31187a00dc0168d35035e0154254918b0c62083c2ab80c71e6500b60168c3c80230044750800f1c6243240088ea1187a00f4672800f1c62000427d8d3502c236d4021c1d9007245ec339867f01d60b6404c403d89ba000405e8c3d191a00de27d8d35005b05840c2401199ca03ac000801108f211fc7518c3d1d560a5c7b3829d1ce2008c74c82c70f120b5c3418ead0dca0bbc8e1401199ca112c26e8011006e12ac61e8045001e38c401680e70f4a19cc33f85270ed500de0088c3d1d32339415486810e621cf43518f9d058604bc756401199ca004401180511ce23aac022829d1d321e2434086850e2a1d0c7ce8ead05ae0094751402d897612e475686df1d51003e0078c3d005a000405e84fc805b003c61e804f002300047b3400f83da01cc301850702ca34d403984fb1d42484c751803f01da003c339807c801f1aec012400384863a92000c0c50192000c30f803d1c62000467280f9187a003c0c6801102ca0ffc69a834b00aa0f0a008c00119ca03e461e806301fa3a640088ea9007a38c40e4802d1d4e14fc04b84b90006045407180c920f219c433b867b0d6e1d0c8d482050ec6381c18b8d1c801f000467280fd1d3203e461e80111d5200f471881c9005a3a9c25c811501c6003c35a86b70cea286c74a8eab0086109c79c807b1d4239c401b856f05aa009a021c0030002339407c8c3d01fa3a640168ea700223aa425c803d1c62072400786b714363a5411880ff024e0324065816507fe34d41a58055057a028c0a4400f8002339407f80fd1d3203e40088ea9007a38c40e4802d1d4e14fc00180e30192080c10083fd1d3e0e5c1ff400180223aa401e8e31005a3a9c29f84b9022a038c04284eb0e761ce439f867f0d6e019410180990002010c01c800f1ce230f41478e9906260272032c0651a6a00f47188097019206340c880e880cb00b475380111d5200f4718853f0972045407180410332343c04c403d8006033406480cb0efa041c6728e99024a00f434080c9019603343be8ce5020230f401c80e3013500f605a8d350192032c066877d19ca040461e80111d52045433a88ed02c236d42838ea3007a019205ac09700223aa426b8e07039e000c05a82270192032c066877d19ca02140808c3d0072041c74c802d1d4e004475484b9022a23246c8867305d219fc74a82bd057e1a8a05ac0c9019603343be8ce5020230f401c81071d3204540718e71047a232204bc0110a26147404b818d000603248984097805a3a9c0088ea9022a038c0e18ce5010a02d47188101020e30f474c80630072040c01e8ea3038e141c6da81ff1e62381c08f81fb012e3a7c2ee867c83ff0aa435641fb820e3a640808c3d000604540f0811f03461cb40b08d34838f004401e8ea31d52074c0c2c5071b69040e05a8e310386339400880651d5102d60e18ce5005a3a9c0088ea90972000c08a80e3019214fc0e480b51d3e06146da81031d4214bc3a3869d0a9a1232081cd0f0ed502d60088ea9039200b4753853f03da070c67280e3038e080410183fd1d32040c61e86030a0e02d475141c780223aa40168ea70a7e12e408a80e30d71070e0168ea700223aa425c8003019203f407d8e991c6214fc0e480ff030a3a7c1fe82030d661d142974185824e0e5c0ae40ff805a3a9c0088ea901f638c429f80f901c636d4301854b0d6a19d407f4125857e0b1c1618e711d2a089c15e411f8006187c06582bf05860492008c1c3030a004475080f9023e33920e1c0111d4200b47538c3d09fe3a8c01f84d8802300b47538011096e061627f8ea2824b3c5c74a40ff987a045483c4011800600b4753818509fe140c7518db50386004461e81250f3238c47ba84131c0e07841048dac8023070c75180030c3e045401680e3019a0324065810302023a6471881c500220bbc1748ead1d2a03fc11882bd22c211142d441c3838604040fd8e30838730f40b0848c830b) (ReplayFast.packedGroup 6 0xf3c1f589f3074e0fca035cb2500562c7c0388a611f3228041d7832d070208dc6b8883504f2491c69840698b923202033ce671cc211ec612403f807e27da032c4b905da03dc1284063805601664828051920e23fc3d685270a46237401b88fc804b488427e802522e1013e0158a8280930f5c1f2819511ad01165038a4707aa2852021c0cb01920284169403f88822bb201dc1d70412060a019c033107e2aac54b8c89006f0e1c2fd8bd501b100ce6ab8a96804b015409081a90291008e71a849900ce0db40dc806a80230f2c056839306fd003e314874b0b05002e019802304c5000e06781e3025600d2000c03f187a00dc0078ea50116002c69a80030002010c75080451d5212fc008847f1d563a9c28384cb1b6a13dc08881d3004a181432d80ef1d3100460228ea9001634d401f8c3d007600dc001807f0021011627f80368087010c01f8c3d1d4e03c40058d35007600dc00184ff1d5242840084043806e061401b84a719ca132c0078ea51d56030475684c1007e30f402180511d51010e01f8c3d01ca002c69a803b0006074c02784111c0e1a6c0ca905e807f010c718800b0073432427e4037801600dc01c8f5909f900e601b8049031a010c718804503b2002c69a8001187a00ec01c92131d5640140fa926707f63ab401f84a719ca026428181bd081219f47548d951d3e1c041bd83e8807f039402c4039801634d401d800f1d4a3a8c0019000806f00dc02480431c62063401c8ce50366069464686bf1ed100de753803701e203dc01f4037808638c4001800b1a6a003c7528ea31d761c8c33d8d7d187a01240c6803919ca069470381131d4e022c01b8eaa8093010c718804503b200041064045801e3a947518437097a018c0078ea51d4636d421b84bd008a002c69a811100d2022c001815308263f5c1bd8e071d3e3aac14b8e71008e122c39886590436411474a40459b6a3a8c0078ea5001634d40018c3d007601240228eba809301240058d35187a36d4088800f1d4a3a8c21b84bd0006323475580511d520914031c7050d3501460058d350222010c718800f1d4a022c00180012196129c877802519ca039432d8e1103a2381c74f81a708121eaa024c00b1a6a30f46da800f1d4a3a8c25e80031d42484c02490fb008b1c7c3918f750cf602c42084043808a36d40288507008601946728ea300c6491c6464063801e3a9421b900d00862214753405180860144753853f01ea0724294800f001634d400186b5040206340c78e070a36230a022c04300a23a9c29f80f50392002c69a8003008a1a7435a8220808b002c2a68d348087011402140258c0a17e40124045808a3d640318e0700f6144c0ef407b8a0e3a8c7ac8c3d001634d40078ea519ba19c4388874e80c730f40058d35001e3a94462805080b3129c67240519d5213fc02c806300ca014464640639d52003c75284ff1d4610dc25e80690116000426684f700c63aac30285f91d323ab407982ef0e0a419a02cc0591d5101960058d35033200e2022c4a7008a3392031c1c50925016627f8ea3001e3a940058d350a063aec6da8f770a9901469238ce4801f003c021c00b09f900fe61e8e99053a3aaa007c4a5001e339201cc03f00b200e201fcc3d001634d475380eb0082000c87a40399d4e002c69a804100063a843b58681201a1a5c09a800b1a6a04446da850713de3a8a008c00b1a6a000c28390031b69003e0058d350006004400784ff0a0e3aa46da81d308221a6c7ba867f0cee23b461e90c90071004601f801100b230f2008c0510022010c7184011801634d40cc801080873a8c02880eb0006002c69a804100f619ec3a184b70ce21c64235801500c636d4000804280c7000c3cc8f75096e024c0058d350002162c7eb82451c623a7c754838b0d3e0c0475690951d31016600080bc80a3137400080bd1919003e27f80011d52014405e800e80a3134425084a51d4e339407584b9030a013e042800b1a6a000c000811103a6196c20882e70d361fd433f8039843a38c2007cc3d001634d401d80031c0e12842528ea7007233940758db5032a003c04c4045801634d40cc8041000636d408890a5001634d4340821c807f128475340398a0e3232012cead05de3a62008c0f5000600e4838400fa276104a005c00b1d4e13ec750800f000600044998e05187a00fc70f86710ce63fa435d802508a23a8c00a84ff1272141c754852d02a236d2007c00108fe381461e400b8016000c000909109f630f4750803f001e00447519213004a1c5c33d88ed00f6339407784231d31004626588bd0c8206c493380db041e076c06383230e063de488d8f17199d003e7509091187a000c0008e3101da003c9098eab099613dc87785f90c0a3ab474c82ef09fe01641cd8ea9098e00442838e071c2236d2008c3670356078421283cc8017002c7188001212213ec61e8ea1001e484c75584cb0c0213da007c0ed007e000c03d86710ce63fa435d802508a23a8c00a85070ed236d2005c4fb212218fc0058c051179002e264824f1ef5000e0228c3d001e38c400080111d4e000c10681db041e036c0058ce50d520c8c20d8e99009e1a8c3c482c31ce2473c74a404f801e38c400080111d4e000c10681db1d3e083c0228c3d08363a6417686d11d5207040058ce501ca018c042867d0ea6131c75581f51d59))))) (q (q (q (ReplayFast.packedGroup 6 0x7f4375411580ba17140488035071e115c71a405d812605ca02ac0c300ba016c02a84af0962125421640c3885600c41a883530736030c171810c818700c43108c4d00620d441a9809f006900c608f81150186489c2ae85510abe370c0158635073613f4320805f014e0484018835b006a3524194412189fa0e6c05681b7232a04340be90050cae328c256411f822a030c6e1863507360b8c08f82b106b619040538031232a363c0be8656814f029c327411f818610aa08ac02b1b86489c2a880c3022a047c0ac839b075e0cb441a917f05ba491c57c85b50c9a3d5c1d0411f86b605bc0ac8635046e37ac58383af079e0c6c141807508c2376c6368161023e016208ad2270aba0e6c08a832d1992092208ac0c30c6a0e6c17182b1175620d2061d227005618d4061811509f60cb42ae855f0736048402d8055121a16f42574121806a32140a441158736332415881430255030e913839b022a030c09292270aba370c456812f028d030e0158dc3244e045409e81590c6a45fc16f83a90516030a08ac12102b20e6c15f915f060a045409883fb06f62b442048ee51bb6394c70e80f3247a1a84372831d05d20bbc76985b91e4104be91385bd09f604bc2574131880e0b7a097c4fb244e15746e1812f1be222b2097c13d244e16f47d58f7f05a204f427d92270b7a0adc0488dc300560e6c32084a91eca07c432690ef018504960f483f506e6037c919917108cd030e31a839b02560564320838f0c4237ac16e85b9024a030c456412b99920e3c3cf89170291030e31081270c1a424431a84fb025a0e6c1078503083a0ea48bf81cd04fe1a9c16e80550b7a052404d810f041e0dec0618e671b4a39a40338598818704443f480c311b22c52093c39b218904966c0864e823f409c0744115875e45fa088c1f3054d041e1ce8bf082070bac43a4039a03a00e207fd04d00c103f6015806a81eb411c03040ed80560eca074c0ed123a248449180611f521de47a5917901d103b601580ed11be149c03040ed9246248402c8c6f11e202b47d487850e1e1e043348381046e363c41a8331122a247c5f984fb0ee503ae315914c81d3148c48c40e787c2331a072c03315510386318836080632eec01840cf813a11c403240c1967a0c6451140b7a08e397411b854522dd019604e806517c21122032c09d01822b6456b873710a221344c180b700ca08dc18a8ad281832b642d985af08922b5c5698fa90fc61e0433480c080cb3ea43c086690b920fcc3f1806918fa149c03240c198fa14ec56740b788ba1cd204ecb0b16de027459c8b6d0c4e031c53f89351bea26dc5b78b6d1792226c01b40a38856028204ecb0b16de0f545b68fbd0eee14f45b1406b953202cc0458a97012e1f045498007075e166c035408b81662a6404580071526154480d809681172a642f680b3012e028c54a8557153602dc549808b013a25d2051c0b3012e15e431480a2817b05846fb40b395362afc54c80b3152a155c7de83f31f5214a42e3877b22ce170437c8a8700c20ab428a83ba816b1c4c03040b3812e02cc2bc8a99197e1e1438787791e962a6c53782bf106620dc55f83f31f6e174c2ea80611b0a2c3482b40b38af22a6465f87791e962a6c55f8808816330fc6174097812e2a62054c6390ef61e0436a866900df0b240378ce6812f025c54a8629153602a454b80b10c7201a43c0813f0cd202ac63e8a9309ba117441c836f22de13f409e81eb0aa902c60588a930152025c11a8c388163025c0588a948153025c54a80a917c22a4c058c0bb0896026c61c40ab812e01ac00340a9812e2a5441c80a901ae2a4c05d844b0c6a13f41678143027a0d8a054c0d700e22a4a04bccfd152601c467e8a9302e2025a051c06107f618e43bc8f4b0f0219a454b82bf106620dc54a8a9b116e20242e481d507c6398c76d8c7c811714942fd8a8680d72a5465f87810cd2022c225806b12ea14942988a8680d7300411b808b089601ac0568773107a2a5a035c839012e1934035409d813a09cc04b409d878a20e40b8809d015202861368536813b2a6454b82bf00c20fec41988371536027435e8a94813b3ea43c0866905e1025e54c8561012e027454a85570bf62a6a04eca93012e022c225809b89fa488429881a922e1025e54c8a97012e2a542a3808b1f721e043af86691536138c53e4097907230e4151806c811702ec54c407f80fe08fc18c82cd0116067c1af408b8dd21c240ce857e80ff08fc36b86d91f261c34674835e80d70ebc19d80e080c32c94030802b14c201ac6118ab480f7366c1af406b80c221e422e8c8f06e22b340f74061923600ac58f8b25161229840358afd1f3218f4500877b0f021e143ab86e90cd21c3c0308b230702113411b8241047601ec03ec7731a422fca03dc63d0f0a1c3c3c1866b0ef61ba4358887310ee26644a4813302620f9c20181670cb2074429286810d5a1e240bd81a080c32c9c2f68b09163e00ac5308b2500e201ac57e863d0f0a1c3c3c1866b0f021d7c7cc8a0110e621dc313833100c208dc6c7903f13322524590813307ce100c0b683dd07b603bc7e485d308d21602030c63d0ef61d5c7cc8a0110f222e45eb8617025a04cc2b38d151332112c0a0806080d701ac0158b1f164a298403d8a0118de2c9a03dcb1f164a01c41d7864d10f234646158b2703b6) (ReplayFast.packedGroup 6 0x8dc6928b871f3205ac5174043971a00ac0218a9080832e34015894315222dfc4e88041046e010e31e8bd711721dec09686170eae13f4225856708ba2e1a020cd25170e3e6431e8a2f0f0a1c3c688403d90a614341628e7a804f177c013802b0f92252c2918941004b126c01283870172115c194859107de0e341188154804f009c497864d1eaa177a013c0e9004e25544ab802b00b20f54020830d0079009e5f08957004e2504607800d01d20f540158059068a009c4a087c5031a0c3447c83850f9a411c11786eb0f4214540ba86e7055a0abc07985231e96333c873864b0ba6096a020cc13004f009c4ab402f825a0042013c0e900560164013802f007a255406b8385050e1f3201ec8f90056016418c90570f421c1c11b83851e96454c6a585af04b500be01388f90056016447583830f2a00bc4aa807f1a96253c67e825a805f23ac01383d5005601641a28be1070a327a013c5df07aa00ac1868058801b00bc0c380270df200340438089005620948c28846804f1be436a808501120d5c331803d0fee194c0218551004e45ba01ec3570df200f411b804108b6010a020c02f006201c201ec6f9005e0d5c374835f06b204b430b861523063d440214019892a00642df400d801a18f401740278fee1b5404280891aed0036020800d0ef600bc00386f9004e2174467887b010e02248a54027804e1dec37c803d0056021c0448823108e452c412403d8ef61be43318061045a00f2013c02f000e009c408855122de01244018523101501262a8833d02aa0c248e74027809200ac01340498ef61b540448085059608dc37c8663005e001c22d887a804f00bc003877b0daa0214044883b1aee116a006c02f00920074020877b0df201240188561010e021404487f70cc61fcc20583ab010600340138ceb1c1a48cc0d48fc280931dec23886f90056010e349883a8083010c3fd886900560102021c03100860d5c424802f01d61bec414866310d10106414808701120104420823f025a460c4454043805620a2017c8bf005e148c4574041a2d6198a01ec5270fa900be01e88cb0056210c01787eb010a022444086630dfa1b643298009103d00f646d847110c60ef4440402f8a4e22fa00ec02f057e01c400e804110da3e64055803d00e23e6415f80bb154e148c5488bd50c7a1dec3ab85630a8a0a8c1ca40419f3200bc015806b00b229e40fe863d0f0a1c3c2bf8aab04e62a9c05d803d8896148c0128a90803b00bc00e8f99005625f2017c02b1f521dec3ab802f0077064c04d402f98de30e401d802f000e31bc15f886d01560f147d487791e961e043348523043e0a8c8af8033069e01b4545403ba3f600da017c02f007631bc01580b31056148c01b8a6c807700ac637802f00d6148c2cf8827006e297a017c01d18de00ac4b7899d00d5008606f81f8803b3e6429380fc800b0cec326800508e2007403a8611007a18d415582cf064100766ef800508e219347be83df01a60cec0108335003a085c27d809b005e381463382a1096209dc4f9815b02ed00be00e80431efe22b40a44021804200143268f7d0c6a0c3c167842b005e0d8c62285f9214500be0ac831b051a2f3a010cddf000a19347be83df01a60cec7bd80db02b608343be80c50212183c2158d15192e16dc27340058676377c07085b301f20f7c3268f7d000a032c0108335042e3f72010c00501c216cc115833b01f20f7c3268f7d01a617b427e80ff0192032c204810901f609641eb8021054202c47e38c9d01b1008608488d701f60f5c020808504b2038c06480cb07a20a0c35591cf05e600bc6bd803b02ba357c0248389037e0262002cddf01c216cc19d80f907be19347be80d307a2401c1fd85ed014e13f408d80ff1ef6036c36883b90fea40bc6af81cb067203642888de505da18740808021000a473c0bf888f0942361c1c48081205100161508f410b82223c00285f91db60e22080c86b1fb903fe2128bcf03ca0e640ae82a1005e1aaa053c5b30676029c19a8425042e17fa07cc3770202097a070c3df06761934308803d026d03666a38dc702c23152053c4090b6216cc19d8bf906460f1419a82170542036c13d401d803a302a047c059209a03a202ac0ff00d500d60678a8280130e6c004837d0062015401a83f080ab015401ac28909f600244e480ad0069015627d839b00120bdc02a803101da190432780d70456091c77c8c6108fe3bfc3008f0280ab40747b380f9037500d65d2865c801300d40538145035204f40a1808f0736190406c864f0012107c02a81148013029c09e808f028603641cd8641006a06a40188d950c9e049417085c5121a31141928269001218c47b780e0824b0e6c32080350c9e029c0d18031208a1eea01ac331014e04f40d481430736015402e80a7028a06a41cd8143027a023c02a803505c22864018864101da036415b8f8b0b7e410c311827b0bee34e406486f50a020c9a053cd15014e0cb40539195040e2f547b480ad011e00c41cd921b1b1e015482280350252099c116839b243619042108031056e370c3de40a78736190432780d7006203b405380ad232a0e7c42b81d7200a0fdc8d484ad048e08ac6e1918b04b10486076820f1ca6044402687b2818710dc25e847280ab41ac1724031805600c4310835106a6030c02a8114823f2cf41308a8316ce)) (q (ReplayFast.packedGroup 6 0xf148af8b8316ee2c5c455801f00823ea43c087790cd23d2c1a78b8103ee01b456e40498092007c011802b0082007402f805113fe23646a6812d1a2a00cc00383af0056010447980051456003c036807480bf007c01880068093007c0158041106221c400e8d4d100a08dc433402388e200ac0248a4f003e00cc06b8022809311c4020801f00663ea43bd86e90086012202ec23700f5010e11b8d24804700ac546804114be1ea467e8a8a803f00cc00f8b8b0046035c5c24023803e2e2c0198ddf163601045a383d50066008c516830d0171008e5be80b9163601045a383d5068a08fc37581fd004d007e019801f170a008c2a88019116215c42a885ed006b1a3c24c80c08047007c22e8b84803f2c6c00f86f90dd21d5c0118a2d0056169c5474023804602e411b834500b9008e01980ad079622c401185650ad62a3c2a2844b06ba010c01a405d806602b4020837f106a0ab46ad8b46804702b41e585650ad61514225804300460f2200fc76d008200cc02f801f1c6a1dcc32e84dd0be2171c0408d23056e0f2402d813d00b9007e58d87910eda0104516802b151e08fc00f90470dda1d6c04085650be2184c0628644803f2a3c51682ad16360d1411f8041006622c411790470d5e2d1c37686e704b60f1436c90250ca636bc04a8ae1003e028202fcb1b0896017c5168c990171017e06882ad0eda02dc58d804100660ae407085c904b6017c6c7802b151e0cb401d8b4680bf00cc6b18499015a0f2c2258041116208dc02f856b0eaa409429b8ae106920f8487983bf151e05bc09d81bc81c3034401980410eda02dc6b185bd09322c6c3c888b101ce17cc57083111b1e017c27340d18896034411b8b1b005614cc54740d196361e443b6804100660dfc516808101a2039c67385f3094a2b845a38311075e00f2068c7910eda010404085c50be2339c2ab8b4701a222dc062c53b16f902e60158a8e816f112c02084dd094217c434685c72272096a040c5c70b92020201dc03b072102663c2870f0ef61be46c290572182356a019c033134a026429389c50132149c4cb859f00810266015806b006601845a089bf00820f54332893a8067311c31e80410ef61de431386e90066026405c8a2718de2ddc22e8619016e018205cc03301f9026606282bf0066311c31e87810cd2010401583fb00d6229c05c8b7b01c20754321806107c617c404c85f281c318f43bc8f4b0ef61be40208b371012171c5bc8fbf055a038205cc033115202e4623863d0ef23d2c020836b079e0fb41f58b370b8e0a12062cc47008202e47de83cf06d600cc5bd8c47008208542e387e30066311c31e877b0df21ba4015806b137e018402a8b79068a065c3638fbe80a3278400e8a888067014401980b9188e010431382a3014603146378b17138237d449e40c5988e0104313895f13fe37d447940a3a0420312028c031017100ce0518c47005600cc01580b9188e0ebc0028050818b2b342a88337175d028e05c8c470082031431e87791e961e043348527162a0d3c3ec88d9138604b405140b9988e02e401580e3184630e2071c9850a4e2b6a062c02b187102e6026802b15122b744e0857b026624f204ec62707e623646a686670ba2011c160908280cb2e3c00e8a32809f18f42d5848480870adc6cf82e0807704b40214035825a0f22006c035009e003404e8449005618f43bd8065070208dc00e86f90dd200ec5128b1316d24134293812d002226f201dc119013a007431e877b0eae00ec018830280cb20bc542808b12e2148c01b8a7a801b013c04e803500e2013c01a8065001a00c42f0400d806a013c0328ddf006a027413980310056027401a87fd13be289450f80b91416189c0064065803a0272027c47117c2112401585510ac20194027877b0dd245bc11b8bef0116148c67e859114f5013e01a856100563d240324035809e2c4401a8b74818345bc22e8c8b0aa900d607a89bb06ae038c0758b3d08920f541868a230182415c3d08707046e08fc01a8f4b013a35d406240f5962203ac59e82610cca009a075c3b51622031c541800901d62d9c2388ad716ea148c1ba8b6081d7288c1a28b671146027411586af04b6148c5b08bd5105a0e1c1b140e381c637a45b040e3809e09ac51180e3013a08fc1da835716220d146ef811f004d038e06b83b481c343cc03040dba11236ac1258e4281b32e4c03082bb00d5034e594823f14d100f6429803d19c233ba05ec0bd1921033e44b81e7089d032655b92071335031618a825a811303d4035406580ca2932007c5c90a8e0dec31e800f0fc601a460083f30f0206d43af86690d861e6c63e84b701ee022205dcb95003a28e205cc9fd00562c4404e8b1318de2972058c23701621b5c8108f9901760ab41658095018a13745668555017212b2062c25d049a08dc058876f0be2171c8b48acd00b902ee11b80b10ede40847cc8e9d21ee171c2f884dd01722b342aa40b986f6110c223843f052a0a5c3bf80ce81633e4c7a3400d801a0f1a055c00d0cbd029e00684888133003476d4089801a1e3a043c00d0ca10216006900e8107003432c40819f7e096a03fca0d19e2289a03aca29151501665468a2b1f322e0a024cbef1565010e0088fa517e501060158a9112862e3402089c7026618f43bd86e9209a2c72020c04116922e340158a910086) (ReplayFast.packedGroup 6 0x129c27a8013002f1a547c783468027170c21d80130852005a014c0370c7a1e04334802f000e0244014808d111a204c8518c4509ba004c7a280170bf2231a02fc023001213f431a8143027a37cc027c2cf06c500de67e80d7003100be01580070086008c31e877b0dd21be4017804f078a01648af80630112025c0308b91146202ec151803700da004403287e300d2145402f40638046013c1e2915f008600bc291805d0021017e160915080bb0a8c1c38bd500da0d9202cc4710045013e0158023075e001c02c8011009e0014238894480b30fec199404f808600bc01184970136459c24d845f0a6e12447b28cbc805f47ec00891fd23f60044015863d0ef61ba41e2802f2409010e0188022803b09b4051400fa2ce0042003c0710062010c003800f00560ebc0028063001e010c003863d0ef6016400e83df00560ebc00286270ef21be437480e911ee023c47a9047009e148c132869500221b8c06a4059803a00ac0078043000e0ebc00288fa801f0074021800f148a189c40c881b0056039400383af0c7a1e043af877b0df21ba43bc83fb146a28144f49047008e08ec02782650d2a09dc13c8281147a1514310861d01aa161472e85c70baa045c21c85c303f2021c041849b0dba1b3c008831f056614ac4448ec51da20f3c067404f808e0dec000821122a243cc0b78113015615248b88e5d09f20042026c51b0021003e0278043000e007431e87790ef6003c02680590c4e0174028806080bb0ebc37c86e90eae0dec823904d00ba09040288a3304f20004108915121e6044c055405980a228e2007c043003a001c00786d31411013631e87810cd217c42e3801d0bea0bbc2b0805f00ca290440b852700b2013202fc043000e0ebc00e863d0f021ca41bd83fb0c6609e42ab80010b5a09c4232800d0d861b8418e80ef0909013e0218007075e00ac00e863d0f0219a41bd83fb13da003c4f3863304f200042ab805f0be217d42e385d10b5a09c423286c3001a1b8418e80ef009d017e015809700a313940064043803a00ac02889fb13ba01c431e877b0eae1ba4826812d141e148c3698011142618cc021405d8a9210d472e4043a3f613f468a842b08961f0c021856280a301443fc80611412149c291895b006e0042028c0710c7a1dec37487570056014451c882113da149c82686d312d204b45208d1509fa2f5412988a080a318f43bd86e90056167c059880700a2022202cc037003d015e2588fef0efd0136026896912c6003c4b24051847601d2024cb4b016a2e52012cc4902d22e7c594802516a20f540158025009245c2012c02b1bbe2334012404997262d44550816f1652261c0fe894e8087151431140419cc211e4733403b847e181a017c12d005d00d6015852301b228da017c52300a9008e017803b0046491c8e381051b7100be01a803b005e00ac011870308ba00342a8910f052a095c1268cfd1be21dfc02b8559174900d60118737005e16bc00cc45d20420dbc00c80348077116c011402f97c2008e0388023005e2b143158b4b0c761de400f834d158900ce60683b0805f00ac572802f154618ac0198be50af61dec3bc8785008e1be4378870f01b62caa017cae5004600ac1ec803b068600cc5e2857b23ee1de43c2815f0de200ba01dc0b3065e2f12017c57b068618ac3f0870f178a35141ec8fbd0cda34a426382ef039203cc3ed80848047001c0118c33000e008c00880330ef6148c37c8b9500c235bc81e4023800e008c019877b0dd200bc826857b156d00be0038033005e1dea019cfa9219d00be011800723f6031c374802f1bbe0092017c02f00661de47d440338066243c111802e80670324074402f95de275415a89508047001c0638a530c5600340118a9f0c6e1e043348aa30116139466c85f1153a171c65c8c3a8047031c003806b1bbe26ca00fc52300230104017801f0066004406b803a8023007c03880230062004400f8043003a2832021c01f0062004402189ff00fe1c4a021c01f003a008e011801f007718f43bd86e9005e17b40088b4300562c5c5449047068a0262017c01f0056010c0178059005600bc5468011168a007c019863d0ef62c64374834506b208dc01d402f8066004400f805f00a23e6402e8a0d00823ea43bd86f900922bec01788d880bb007c02f80511f32010402e823b00de20044ff80759f521e1438787791e961dec37c8bd912521c4c40e90570bd2073c17a80f3098e19e2037c05f003e01040288fa90f0a1c3c3c086690ef61ba43ab804900fa00ca028c04100de00ac0088a6d003e0144019406f802200ac536801f1f521e1438789e10632415c52f405f8082010c0158a8900222d0c00f8b1707aa02744944049846e012402ec01f00860e0431e877b0dd2411c58b4049846e007c021802b00222a24536883118022a2c2ab80490c7a1e0402e8255013e228202ec669151205e44f040518312297a024c01f00e22b745f28a88808700ac008801f006608b40218b4514da2834024823701622f9456040438066349400f80430c7a1dec374802b00ba2a32021c049046e007c02180410c4e02a400f8033045a35344ff40499a4a00ca021c033045a00ac4f0863d0ef61e0436a8669008601ba008c0410056008c0248a89162e014400f80331f5223646a6877b025a08dc37c801080a30a8c02480230066))) (q (q (ReplayFast.packedGroup 6 0x3cb4016915f0f6d00c61e290e8805b0f141fd802700063cb4145915f053e0a6c7588c751dd23fe4175805f0d861b84016831c804300fc0018041047e01e41f08020800f004c015800f0006003478e8e87002a00241e2915f0b6a18c40038eff005a0102003cf1d1f823c3c1bb83050b82001c17f402d847e007a009c00d01da004a012c06b00f6011a00ecdf709f6360c05e815f219239aa00cc0090029003e8c18be1002a116c02d860b001e006200bc0ed041e01d47258e4d00ee01a400b90911831005e076820f00ea393a009c3f100c63bfa007c00d0c62153c0918f6f06d20d52006c00f001a050c00a400d801e003423184fc801f00348c1800f027a0052007c00d0056052406b800d003a0062006c02b000600340968015027a050c01882a3175e37cc4068059089621fa006c015001e13f4225800d000601ac64c8060801b0034001800f09fa112c013863517aa34546ef8013036e08fc3e187590a461c2c31185450ad21d74377904700ae07f420083cf002e0ea413a810d004a0eda00bc159175d004e22580030c6a0164010804b0f86013c0fe8d850e12188c3ab8726801f00c400b8015001a34545ea8031005a011c4068027175e377c1ad8043008a004a006c07d0062000c31a84fd0056009c225807f002e2034023805100aa00b403687250e9a00345ea8d150f86188c2a285630eba148c377800f209901b63ab87cf00e2345403640558a4e015203fc02b0062006c27e844b000608fc2d3887f0a661c943a680610a46000c03e84fd089614cc013806100a20034007c1650a8614a4007407d8062000c27e802b089600a6072806f0a6600a2039c631099a132c62f404180e60102006c487001901de23c800c80d311ec006406788fa0032032c47f0019017e03b800c80bb144c37a40118a420042029c49b002100160158004803f0afc00dc04b00d6016400a85230022008402e83750035005600a805f08ba053a00ac0670006017c015806900fa005403f8053047e0e8c0388279003e0ebc18d82f8803f007c03280751bcd01fe03e8031002901f602f8375003d005601b8527002901ee083803680470d141a18022803f00bc293801e804b060400840038006009201ac003006901e600180d2804f000c013403f800600fa03ac00302210116001804480e7000c14c40718006096a00dc003003501be0018d1a80d3000c60a4067800632da029c00300a501960018c2880c7000c868405f8006311a02cc0031089015e0018b0280ab000c4b3404f800629da025c00314d101260018a42808f000c51b404380062852020c003148d00de0018ae8805f000c5cd402d8006281a014c0031661008e0018aba8043000c556401f8006276a00bc00313d50056001898e802707f46574007880e448a001c01700423bdc001800d002e010c017802b000e1c0c3d9820f0026394c2d8801508be008c60c801f02963d7482480cd0235007e0038003005e1ecc1078013002e394c021802b003d008e00180211ca6389c00b85ed00863fbc5fa828d19aa3904000c1030001005600b8003005e083c72985b100561c0c006804309fa37c402b90910f71004e001802f041e001c3d9802100561c0c011837b002e004c0148df10af209e42d88e3b1c5e398410c826f09fe012c36086c50a0e39b435d8f751b4a340c22a801502ad00a60098003005e083c00387b3001a00a40208067005a39aa014c003002e004c017820f000e1ecc006804300560a7c08e801f879a43ba009c003005e001c3d9802b0e06008c22f8029012612943e18037008e0a2c0038003005e1ecc024801f0006008c31a863d0ef23d2c6169225075214a41e78fb70025011e001918b004600ac381845f01261f0c250802f041e003400b83410d1616dc913403780060084011802b0e06117c04987c3005e083c00b85790c6609e42d88e3b1c5e337c20784fb1afe05641ad8e4720b63f12014c44b000600bc10780070f66008431e87810e52008c1bd800d002e00a42bc82790b6238ec7178e69043213ec1378d270d921ccc02387230ce2030c24084831cce03c403980790a0e0a42014c00308be00bc10780070f66010c0148037017e3d6466f80030042008c71780170bda010c017802b079a190488385fd054a2be47238e6f0d2a11bc43a40378006003402184ad197a3fbc0668f5d068100a6001802f002e010c01583cd21de274c65e80cb132900860038059046e010c001802b0c7a1dec374877101122ef4312852719ae25da00bc02f0006010c01583cd2189004e001802f000e313a001c0230c6a008c0188023059e017c22b845f006e00ac3558029009e1f0c03683870c4600442a28003021e00dc31e87850e1e1e04334877b0dd21de4006802f0056001c009852301122d2c03588b31722018402a8b8f008e08e43ba8f4518ee0d1431484e109d20f4c30d84f9014d004e01b8007015d000e02f8037005e001c00980031421004e011805f08be00ac01b82cf0d5600a402783870022001c0018a3114762734501400388be008c1678457005600dc355802900da013c3e18623002e051c1c3813d0026000c0be88ad0a7240dc0104003827a115c22f8023035a22b40ac84ad09a6000c29c401788be00ac01b86ab0052008c22f84570f86005a009c45f005600dc35580290046115c3e1802f0942) (ReplayFast.packedGroup 4 0x260008127001e0004004800700060034009c02500a200a2004c0010896001c03284dd20a2004c004800f001a03b403b800300c60fc47818e8318c23bec2da829d00de11d416b8ca080270034076800f09fa1c0c107812100ea005c19a85b5183214142c48cec800300046ef80148003003407685ed000e018c1f88f031d0616c40768f03004e007c0099247053a0a3467a80011db9004e630802100ca019c06e8012803f354401c8c6100ca019c009cef91eba3bea003c015000e00340048bd50026007c00884a70942008c45e90cb01be133c02684151eaa106c2108523007a011a011c3c5033500460078009001a13f4354812d027a008c01680a5094606a427b801100e600d4038402d895e3c6402e8052804732540d78ba4803f2f54003801f1eb2082a00fc00d01da003c003800917aa004c00f40219c92318434881651fb6355200fc06307e23c0c2da801f0542042c712833f05fa3efa00fc32b1e05004e01385ed09ea3d9c6ef80ed00c60fc47818e8318c2181402f8edd05421a5480f8eca800f0054015800f0012004c1e2800d000e009c00180211d260a7c8af8c350b6a18c40168e8b0082007c01183590dda3d541828dc30eb610849268355252247cc03485c10b1e3a42016c3c5081a38b40a681631b6100861e280210062)) (q (ReplayFast.packedGroup 3 0x89c003844b09fa04b419a8009003e005c01d8dc300e1002622580010012004414982951922285c0348f3a8023003c78e8c1f0b69002627e8027001a1aa40089091200a03b403183f10041001e000800f0642089c1148027046e000c00680250026148c60f85b5000e13f46bd8d73009a128400e4007800615ac3ae86ef025a0d7c00d40018032001c000800d001e00ac00f80170006004c22584fd025a305c2a3800900e1007e0248051008d0026318800f0056009c0038001001a002400b80030b4e305c43f86a50f22151400a806502da307c1e281ed0a8249341aa803700c200bc8f983e10b45005e035805101c9) (q (ReplayFast.packedGroup 1 0x1d9a000c001001e00ac14b80030b6200cc01380050016003403183f118c2001c27d85090671001e6f88ef900d23bea001c02b0002003c00183210452) (ReplayFast.packedGroup 0 0x19002a003400080031bbe03b2000c02700060034002800100c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31429 : (runProg 6 (evenMask 217) (s31429,get4 s31429 0) p31429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h84 h93 h102 h106 h107 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4221,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z780,(R (R Z5228 u93 93) u112 112),Z780,Z780⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6766,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2921,Z7299,Z2921,Z2921⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4415 u93 93) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z999 84),(R Z5360 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6862,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3375,(R Z7520 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z365 71),(R Z4793 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R Z5516 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7011,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3606,(R Z7738 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z632,Z4953,Z632,Z632⟩,⟨Z1361,Z5823,Z1361,Z1361⟩,⟨(R Z2634 u52 52),Z7162,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4252 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R Z5255 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1651,Z6787,Z1651,Z1651⟩,⟨(R u121 Z2962 121),Z7377,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4506 u100 100) u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z1017 84),(R Z5406 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1951 102),Z6887,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3428,(R Z7589 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4824 u76 76) u93 93) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),(R (R Z5567 u93 93) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7075,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3649,(R (R Z7768 u28 28) u52 52),Z3649,Z3649⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4977 u93 93) u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1389,(R Z5866 u124 124),Z1389,Z1389⟩,⟨Z2658,Z7195,Z2658,Z2658⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4306 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,(R Z5306 u127 127),Z884,Z884⟩,⟨(R u65 Z1695 65),Z6811,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7434 u28 28),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4668 u112 112) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z5435,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6905,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3500,(R Z7616 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z483,(R (R Z4881 u76 76) u124 124),Z483,Z483⟩,⟨Z1235,(R Z5625 u112 112),Z1235,Z1235⟩,⟨(R u46 Z2469 46),Z7106,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3694⟩,⟨⟨Z705,Z5030,Z705,Z705⟩,⟨(R u126 Z1539 126),Z6730,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7230,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z88,Z4358,Z88,Z88⟩,⟨Z909,(R (R Z5333 u93 93) u112 112),Z909,Z909⟩,⟨(R u102 Z1757 102),(R Z6839 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z3326,(R Z7466 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z333 71),(R Z4743 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1126 u118 118),(R Z5486 u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2036,(R Z6949 u28 28),Z2036,Z2036⟩,⟨Z3547,(R Z7690 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z548,(R Z4930 u112 112),Z548,Z548⟩,⟨Z1315,(R (R Z5685 u100 100) u124 124),Z1315,Z1315⟩,⟨Z2560,(R (R Z7135 u28 28) u52 52),Z2560,Z2560⟩,Z3789⟩,⟨⟨(R u71 Z745 71),Z5200,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1566,Z6748,Z1566,Z1566⟩,⟨(R u117 Z2854 117),(R Z7263 u52 52),(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4226 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,(R (R Z5234 u93 93) u127 127),Z798,Z798⟩,⟨Z1635,Z6774,Z1635,Z1635⟩,⟨(R Z2925 u118 118),Z7324,(R Z2925 u118 118),(R Z2925 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4442 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1004 84),Z5391,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1893 u38 38),Z6868,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3384,Z7532,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4799 u76 76) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7043 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3615,(R Z7743 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z650 u93 93),Z4960,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1369,(R Z5830 u124 124),Z1369,Z1369⟩,⟨Z2642,(R Z7172 u52 52),Z2642,Z2642⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4263,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),Z5287,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1655,Z6793,Z1655,Z1655⟩,⟨(R u57 Z3020 57),Z7403,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z290,(R Z4624 u112 112),Z290,Z290⟩,⟨(R u84 Z1021 84),(R Z5415 u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z6891 u28 28),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨Z3437,(R Z7594 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z430 65),(R Z4832 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),(R (R Z5575 u93 93) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2401,Z7081,Z2401,Z2401⟩,⟨Z3656,Z7777,Z3656,Z3656⟩⟩,⟨⟨Z683,Z4985,Z683,Z683⟩,⟨Z1393,Z6715,Z1393,Z1393⟩,⟨Z2663,Z7203,Z2663,Z2663⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4319,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z891 84),(R Z5313 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1706 u105 105),(R Z6816 u52 52),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7444 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4686 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5441 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z6915 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3506,(R Z7641 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4886 u76 76) u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1248 57),(R Z5631 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2515 57),Z7120,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3754⟩,⟨⟨(R u7 Z714 7),(R Z5036 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1545 126),Z6734,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2830,Z7240,Z2830,Z2830⟩,(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,(R (R Z5338 u93 93) u124 124),Z932,Z932⟩,⟨Z1771,(R Z6843 u28 28),Z1771,Z1771⟩,⟨Z3335,(R Z7477 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),(R Z4748 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R (R Z5492 u112 112) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2049,Z6964,Z2049,Z2049⟩,⟨Z3564,Z7700,Z3564,Z3564⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4936 u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1322,(R (R (R Z5692 u100 100) u112 112) u127 127),Z1322,Z1322⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7143 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R u71 Z751 71),Z5205,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1578,Z6752,Z1578,Z1578⟩,⟨(R u117 Z2864 117),Z7271,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4231,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z808 u112 112),Z5241,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1640,Z6779,Z1640,Z1640⟩,⟨(R Z2930 u118 118),Z7345,(R Z2930 u118 118),(R Z2930 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4464 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1009 84),(R Z5396 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z1898 102),(R Z6876 u52 52),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z3390,Z7547,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4811 u76 76) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1182,Z1182⟩,⟨(R u107 (R Z2241 u105 105) 107),Z7050,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3620,(R Z7749 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z654,(R Z4965 u127 127),Z654,Z654⟩,⟨Z1375,(R Z5840 u112 112),Z1375,Z1375⟩,⟨Z2646,Z7181,Z2646,Z2646⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4284,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5292 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z6798,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7413 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4644 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,(R (R Z5419 u93 93) u100 100),Z1044,Z1044⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6895,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨Z3452,Z7600,Z3452,Z3452⟩⟩,⟨⟨Z446,(R (R Z4837 u76 76) u127 127),Z446,Z446⟩,⟨(R u84 Z1221 84),(R (R Z5584 u93 93) u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2425,Z7090,Z2425,Z2425⟩,⟨Z3665,Z7798,Z3665,Z3665⟩⟩,⟨⟨Z690,(R Z4990 u127 127),Z690,Z690⟩,⟨(R u84 Z1431 84),Z6719,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u84 Z2699 84),Z7210,(R u84 Z2699 84),(R u84 Z2699 84)⟩,(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4323 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,(R Z5320 u112 112),Z897,Z897⟩,⟨(R (R Z1734 u38 38) u42 42),Z6822,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z3317,(R Z7450 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z325 71),(R Z4692 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R Z5448 u100 100),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6923,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3522,(R Z7649 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4893 u76 76) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1276 121),(R Z5641 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7126 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3762⟩,⟨⟨(R u7 Z722 7),(R (R Z5041 u112 112) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,Z6739,Z1554,Z1554⟩,⟨Z2834,(R Z7248 u28 28),Z2834,Z2834⟩,Z4060⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),Z5346,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1790 u43 43),Z6848,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z3351,(R Z7491 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4770 u76 76) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5501 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,Z6985,Z2055,Z2055⟩,⟨Z3572,(R Z7710 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z602,(R Z4940 u100 100),Z602,Z602⟩,⟨(R Z1336 u122 122),(R (R Z5705 u100 100) u124 124),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7150 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3829⟩,⟨⟨Z770,Z5209,Z770,Z770⟩,⟨(R (R Z1601 u93 93) u127 127),Z6756,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7276 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4241,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z5250 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1644,(R Z6783 u28 28),Z1644,Z1644⟩,⟨(R u57 Z2947 57),(R Z7357 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4490 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1013 84),(R (R Z5401 u112 112) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6883 u52 52),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4818 u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R Z5563 u93 93),Z1197,Z1197⟩,⟨Z2336,Z7059,Z2336,Z2336⟩,⟨Z3642,(R Z7754 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z663,(R (R Z4972 u93 93) u112 112),Z663,Z663⟩,⟨Z1384,(R (R Z5846 u112 112) u127 127),Z1384,Z1384⟩,⟨Z2652,Z7191,Z2652,Z2652⟩,Z3899⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4288 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z869,(R (R Z5297 u112 112) u127 127),Z869,Z869⟩,⟨(R u1 Z1674 1),Z6805,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7418,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4662 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u117 Z1056 117),(R Z5426 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),Z6900,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3475,(R Z7610 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R Z465 u42 42),(R (R (R Z4848 u76 76) u100 100) u127 127),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u84 Z1225 84),(R Z5592 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7100,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3689,(R Z7821 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R Z701 u110 110),(R Z4999 u100 100),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6724,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u117 Z2758 117),Z7220,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4343 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),(R Z5326 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1744 102),Z6832,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z3321,(R Z7459 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4730 u124 124) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1116,(R (R Z5453 u100 100) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2022 71),Z6938,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3531,(R Z7671 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u107 Z535 107),Z4922,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5652 u124 124) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2547 121),(R Z7130 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩,⟨⟨(R u71 Z736 71),(R Z5050 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1560,Z6743,Z1560,Z1560⟩,⟨(R Z2849 u53 53),(R Z7254 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z4092⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4396 u93 93) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),(R Z5351 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1819,(R Z6854 u52 52),Z1819,Z1819⟩,⟨Z3357,(R Z7510 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4782 u76 76) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R (R Z5509 u93 93) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),(R Z6996 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3591,(R Z7733 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z621,Z4949,Z621,Z621⟩,⟨(R Z1340 u122 122),(R Z5818 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2613,(R Z7156 u52 52),Z2613,Z2613⟩,Z3858⟩,⟨⟨Z775,(R Z5221 u127 127),Z775,Z775⟩,⟨(R (R Z1605 u93 93) u127 127),Z6761,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2910,(R Z7292 u52 52),Z2910,Z2910⟩,(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4223,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z782,(R Z5229 u93 93),Z782,Z782⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6769 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2922,Z7300,Z2922,Z2922⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4420 u93 93) u127 127),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1000 84),(R (R Z5361 u100 100) u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6863,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3378,(R Z7522 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z366 71),(R Z4794 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R (R Z5519 u93 93) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7017,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3611,(R (R Z7739 u28 28) u52 52),Z3611,Z3611⟩⟩,⟨⟨(R Z646 u93 93),(R Z4954 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1363 u28 28),Z5825,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2635 u52 52),(R Z7165 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4255,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z5256 u100 100) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1652,Z6788,Z1652,Z1652⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7378,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨Z287,(R (R Z4508 u100 100) u124 124),Z287,Z287⟩,⟨(R u84 Z1018 84),(R Z5407 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1954 102),Z6888,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3430,(R Z7590 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),(R (R Z5569 u93 93) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7076,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3651,Z7769,Z3651,Z3651⟩⟩,⟨⟨Z679,(R (R Z4978 u93 93) u127 127),Z679,Z679⟩,⟨Z1390,(R (R Z5868 u124 124) u127 127),Z1390,Z1390⟩,⟨Z2659,Z7197,Z2659,Z2659⟩,Z3963⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4307 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R Z5310 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1698 65),Z6812,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z3231,Z7436,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4670 u112 112) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5436 u112 112),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6906,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3501,Z7617,Z3501,Z3501⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4882 u76 76) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 Z1239 57),Z5626,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7107,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3696⟩,⟨⟨(R u7 Z707 7),Z5031,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),Z6731,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7231,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4363 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,(R Z5334 u93 93),Z915,Z915⟩,⟨(R u106 Z1758 106),(R Z6840 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z3327,Z7467,Z3327,Z3327⟩⟩,⟨⟨Z334,(R (R Z4744 u76 76) u112 112),Z334,Z334⟩,⟨(R Z1127 u118 118),(R Z5487 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2038,(R Z6957 u52 52),Z2038,Z2038⟩,⟨Z3548,(R Z7692 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z551,Z4932,Z551,Z551⟩,⟨Z1317,(R (R Z5687 u100 100) u112 112),Z1317,Z1317⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7136 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3818⟩,⟨⟨(R u71 Z746 71),(R Z5201 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1568,Z6749,Z1568,Z1568⟩,⟨(R u117 Z2855 117),Z7265,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4227 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z805 u76 76),(R Z5235 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1637,Z6776,Z1637,Z1637⟩,⟨(R Z2926 u118 118),Z7325,(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4447,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1005 84),Z5392,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6869,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z3385,Z7534,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z370 71),(R Z4800 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R (R Z5526 u93 93) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2233 107),Z7046,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3616,(R (R Z7746 u28 28) u52 52),Z3616,Z3616⟩⟩,⟨⟨(R Z651 u93 93),Z4961,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1370,(R Z5835 u124 124),Z1370,Z1370⟩,⟨Z2643,Z7173,Z2643,Z2643⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4264,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z5289,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1657,Z6794,Z1657,Z1657⟩,⟨(R u57 Z3022 57),Z7404,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u102 Z291 102),Z4628,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1022 84),(R Z5416 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6892,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z3443,(R (R Z7595 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨(R Z436 u105 105),(R Z4833 u76 76),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u84 Z1215 84),(R (R Z5576 u93 93) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2404,Z7083,Z2404,Z2404⟩,⟨Z3658,(R Z7780 u52 52),Z3658,Z3658⟩⟩,⟨⟨Z684,Z4986,Z684,Z684⟩,⟨Z1421,Z6716,Z1421,Z1421⟩,⟨Z2664,Z7204,Z2664,Z2664⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4320,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z892 84),Z5314,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1712,Z6817,Z1712,Z1712⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7445 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4687 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5442 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z6916,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3517,(R Z7643 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z496,(R (R (R Z4887 u76 76) u112 112) u124 124),Z496,Z496⟩,⟨(R u121 Z1265 121),(R Z5632 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2516 57),Z7121,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3756⟩,⟨⟨(R u7 Z716 7),(R Z5037 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),Z6735,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2831,Z7241,Z2831,Z2831⟩,(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4374 u93 93) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z5339 u93 93) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1787 u43 43),(R Z6845 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z3337,(R Z7481 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4749 u76 76) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R (R Z5493 u112 112) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u38 38),(R Z6972 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3566,(R Z7703 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4937,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1326,(R Z5695 u100 100),Z1326,Z1326⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7145,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3825⟩,⟨⟨Z754,(R Z5206 u124 124),Z754,Z754⟩,⟨Z1584,Z6753,Z1584,Z1584⟩,⟨(R Z2876 u127 127),Z7272,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4115 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4232,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z809 u76 76) u112 112),Z5242,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1641,Z6780,Z1641,Z1641⟩,⟨(R u57 Z2939 57),Z7346,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4467 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5397 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1899 102),Z6877,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3412,(R Z7559 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4812 u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1184,Z1184⟩,⟨Z2295,(R Z7051 u52 52),Z2295,Z2295⟩,⟨Z3633,(R Z7751 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u46 Z656 46),(R Z4966 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1376,(R (R Z5841 u112 112) u124 124),Z1376,Z1376⟩,⟨Z2647,Z7183,Z2647,Z2647⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4285 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z5293 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),Z6799,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z3059 121),Z7414,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4649 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1046 u53 53),(R Z5423 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,Z6896,Z1977,Z1977⟩,⟨Z3469,(R Z7603 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z452,(R (R (R Z4842 u76 76) u100 100) u112 112),Z452,Z452⟩,⟨Z1222,(R (R (R Z5586 u93 93) u124 124) u127 127),Z1222,Z1222⟩,⟨(R Z2426 u43 43),Z7096,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3666,(R Z7801 u52 52),Z3666,Z3666⟩⟩,⟨⟨Z692,(R Z4994 u100 100),Z692,Z692⟩,⟨(R (R Z1443 u76 76) u124 124),Z6720,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u84 Z2705 84),(R Z7213 u52 52),(R u84 Z2705 84),(R u84 Z2705 84)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4340,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),Z5321,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1736 u42 42),(R Z6827 u52 52),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z3318,(R (R Z7451 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z326 71),(R Z4702 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1107,(R Z5449 u100 100),Z1107,Z1107⟩,⟨(R u71 Z2018 71),Z6925,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3524,(R (R Z7650 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4896 u76 76) u124 124),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1277 121),(R Z5642 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2541 121),Z7127,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩,⟨⟨(R u7 Z723 7),(R Z5045 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1556,Z6740,Z1556,Z1556⟩,⟨Z2842,(R Z7249 u28 28),Z2842,Z2842⟩,Z4061⟩⟩,⟨⟨⟨Z141,(R (R Z4393 u93 93) u112 112),Z141,Z141⟩,⟨Z943,Z5347,Z943,Z943⟩,⟨(R Z1791 u43 43),Z6849,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z3352,Z7493,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),(R Z4776 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z5502 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2059 102),(R Z6990 u52 52),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3575,Z7712,Z3575,Z3575⟩⟩,⟨⟨Z609,Z4944,Z609,Z609⟩,⟨(R Z1337 u122 122),(R (R Z5706 u100 100) u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7151,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3830⟩,⟨⟨Z771,(R Z5210 u100 100),Z771,Z771⟩,⟨(R (R Z1602 u93 93) u127 127),Z6757,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7278,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4244,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z5251 u100 100) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1646,Z6784,Z1646,Z1646⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7359 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4492 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1014 84),(R (R Z5402 u112 112) u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6884,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z3424,Z7580,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4819 u76 76) u93 93) u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1198,(R (R Z5564 u93 93) u124 124),Z1198,Z1198⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7071,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3644,(R (R Z7757 u28 28) u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u46 Z665 46),(R Z4973 u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1385,(R (R (R Z5852 u112 112) u124 124) u127 127),Z1385,Z1385⟩,⟨Z2655,(R Z7192 u28 28),Z2655,Z2655⟩,Z3915⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4291,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,(R Z5302 u127 127),Z873,Z873⟩,⟨(R u1 Z1675 1),Z6807,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7421 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4665 u112 112) u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1062 117),(R (R Z5429 u93 93) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1987 7),Z6902,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3489,Z7611,Z3489,Z3489⟩⟩,⟨⟨Z472,(R (R Z4876 u76 76) u112 112),Z472,Z472⟩,⟨(R u84 Z1226 84),(R Z5595 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2456 46),Z7101,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3690,(R Z7825 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5000 u100 100) u124 124),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6725,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u117 Z2761 117),Z7222,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4344 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),(R Z5327 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 Z1746 106),Z6834,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z3322,Z7460,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4731 u124 124) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,(R Z5481 u112 112),Z1119,Z1119⟩,⟨(R u71 Z2023 71),Z6939,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3534,Z7672,Z3534,Z3534⟩⟩,⟨⟨(R u107 Z538 107),(R Z4923 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5680 u100 100) u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2548 121),(R Z7131 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩,⟨⟨(R u71 Z739 71),(R (R Z5056 u124 124) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1562,Z6745,Z1562,Z1562⟩,⟨Z2850,(R (R Z7255 u28 28) u52 52),Z2850,Z2850⟩,(R Z4093 u112 112)⟩⟩,⟨⟨⟨Z163,(R Z4399 u93 93),Z163,Z163⟩,⟨Z969,(R Z5355 u100 100),Z969,Z969⟩,⟨Z1822,Z6856,Z1822,Z1822⟩,⟨Z3359,(R Z7512 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4783 u76 76) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z5513 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6999 u28 28) u52 52),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3593,(R Z7734 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z625,(R Z4950 u124 124),Z625,Z625⟩,⟨Z1341,(R Z5820 u112 112),Z1341,Z1341⟩,⟨Z2629,Z7157,Z2629,Z2629⟩,Z3859⟩,⟨⟨Z776,(R Z5222 u93 93),Z776,Z776⟩,⟨Z1606,(R Z6762 u52 52),Z1606,Z1606⟩,⟨Z2911,Z7294,Z2911,Z2911⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4224,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R Z5232 u93 93),Z783,Z783⟩,⟨Z1633,Z6771,Z1633,Z1633⟩,⟨Z2923,Z7313,Z2923,Z2923⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4422 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5362 u100 100) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6864,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3380,(R Z7524 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4797 u76 76) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R (R Z5520 u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7020 u52 52),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3613,(R Z7740 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z647,Z4958,Z647,Z647⟩,⟨(R Z1364 u28 28),(R Z5826 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2637 u52 52),Z7166,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4259 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R Z5257 u100 100) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1653,(R Z6791 u52 52),Z1653,Z1653⟩,⟨Z3018,(R Z7381 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4510 u100 100) u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1019 84),(R Z5410 u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1957 102),Z6889,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3433,(R Z7591 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z424 65),(R Z4830 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,(R (R (R Z5570 u93 93) u112 112) u124 124),Z1210,Z1210⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7077,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3653,Z7771,Z3653,Z3653⟩⟩,⟨⟨Z680,Z4983,Z680,Z680⟩,⟨Z1391,Z6713,Z1391,Z1391⟩,⟨Z2661,(R Z7200 u52 52),Z2661,Z2661⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4308 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R Z5311 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),Z6813,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7437,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4682,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z5437,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6910,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3503,(R Z7633 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u106 Z485 106),(R (R Z4883 u76 76) u112 112),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1242 57),Z5629,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2507,Z7110,Z2507,Z2507⟩,Z3750⟩,⟨⟨(R u7 Z710 7),(R Z5034 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1542 126),Z6732,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7236 u52 52),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R (R Z4041 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4364 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z5335 u93 93),Z917,Z917⟩,⟨Z1765,(R Z6841 u28 28),Z1765,Z1765⟩,⟨Z3328,Z7469,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z335 7),(R Z4745 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u118 118),(R Z5488 u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2047,(R Z6961 u28 28),Z2047,Z2047⟩,⟨Z3550,(R (R Z7695 u28 28) u52 52),Z3550,Z3550⟩⟩,⟨⟨Z557,Z4934,Z557,Z557⟩,⟨Z1319,(R (R Z5690 u100 100) u112 112),Z1319,Z1319⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7138,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3822⟩,⟨⟨(R u71 Z748 71),Z5202,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1569,Z6750,Z1569,Z1569⟩,⟨Z2858,Z7267,Z2858,Z2858⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4228 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z806 u76 76) u112 112),Z5239,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1638,(R Z6777 u52 52),Z1638,Z1638⟩,⟨(R Z2927 u118 118),(R Z7333 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4448,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1006 84),Z5394,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z6872 u52 52),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z3386,(R Z7537 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z386,(R (R Z4801 u76 76) u100 100),Z386,Z386⟩,⟨(R u71 Z1174 71),(R (R Z5527 u93 93) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2234 107),Z7047,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3617,(R Z7747 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z652,Z4963,Z652,Z652⟩,⟨Z1372,(R (R Z5837 u124 124) u127 127),Z1372,Z1372⟩,⟨Z2644,(R Z7178 u28 28),Z2644,Z2644⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4266 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z5290 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1658,Z6795,Z1658,Z1658⟩,⟨(R u57 Z3029 57),Z7406,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4642 u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1023,(R (R Z5417 u124 124) u127 127),Z1023,Z1023⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6893,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z3445,(R Z7596 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z440,(R Z4835 u76 76),Z440,Z440⟩,⟨(R u84 Z1219 84),(R (R Z5579 u93 93) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2411,Z7084,Z2411,Z2411⟩,⟨Z3661,(R Z7789 u52 52),Z3661,Z3661⟩⟩,⟨⟨Z686,Z4988,Z686,Z686⟩,⟨(R u84 Z1422 84),Z6717,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2665,Z7207,Z2665,Z2665⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4321 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),(R Z5315 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1715,Z6818,Z1715,Z1715⟩,⟨(R u126 Z3305 126),(R Z7446 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4688 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5446 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z6920,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3519,(R Z7645 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z499,(R (R (R Z4888 u76 76) u112 112) u127 127),Z499,Z499⟩,⟨(R u121 Z1270 121),(R (R Z5636 u112 112) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2521 57),Z7122,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3759⟩,⟨⟨(R u7 Z719 7),(R Z5039 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1547 u93 93),Z6737,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2832,Z7243,Z2832,Z2832⟩,Z4054⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4375 u93 93) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),Z5344,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,(R (R Z6846 u28 28) u52 52),Z1788,Z1788⟩,⟨Z3339,(R Z7486 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4750 u76 76) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5497 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u38 38),(R Z6980 u52 52),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3568,Z7705,Z3568,Z3568⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4938 u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1328,(R (R Z5696 u100 100) u124 124),Z1328,Z1328⟩,⟨Z2596,Z7146,Z2596,Z2596⟩,Z3827⟩,⟨⟨Z758,(R Z5207 u127 127),Z758,Z758⟩,⟨Z1585,(R Z6754 u28 28),Z1585,Z1585⟩,⟨Z2878,Z7273,Z2878,Z2878⟩,(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4234,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5245 u124 124),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1642,Z6781,Z1642,Z1642⟩,⟨(R u57 Z2941 57),(R Z7353 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,(R Z4468 u127 127),Z247,Z247⟩,⟨(R u84 Z1011 84),(R Z5398 u112 112),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6881 u52 52),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z3413,(R Z7568 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4813 u76 76) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1186,(R (R Z5559 u93 93) u112 112),Z1186,Z1186⟩,⟨(R u46 Z2299 46),Z7052,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3635,(R (R Z7752 u28 28) u52 52),Z3635,Z3635⟩⟩,⟨⟨Z657,(R (R Z4967 u93 93) u100 100),Z657,Z657⟩,⟨Z1378,(R (R Z5842 u112 112) u127 127),Z1378,Z1378⟩,⟨Z2649,Z7188,Z2649,Z2649⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4286 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R Z5295 u112 112),Z859,Z859⟩,⟨(R u1 Z1668 1),Z6801,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7415,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4650 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1049 u53 53),(R (R Z5424 u93 93) u112 112),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),Z6898,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3471,Z7605,Z3471,Z3471⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4843 u76 76) u100 100),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1223,(R Z5590 u100 100),Z1223,Z1223⟩,⟨(R u107 Z2438 107),(R Z7097 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3668,(R Z7810 u52 52),Z3668,Z3668⟩⟩,⟨⟨Z695,(R (R Z4995 u100 100) u112 112),Z695,Z695⟩,⟨Z1461,(R Z6721 u28 28),Z1461,Z1461⟩,⟨(R (R Z2713 u100 100) u124 124),(R Z7217 u28 28),(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4341 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),Z5322,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6829 u28 28),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z3319,Z7454,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z327 71),(R Z4708 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R Z5451 u100 100),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z6936 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3528,Z7653,Z3528,Z3528⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4901 u76 76) u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1282 u93 93),(R Z5645 u124 124),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2542 121),(R Z7128 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩,⟨⟨(R u7 Z725 7),(R Z5046 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,Z6741,Z1557,Z1557⟩,⟨Z2843,(R Z7250 u28 28),Z2843,Z2843⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨Z156,(R (R Z4394 u93 93) u112 112),Z156,Z156⟩,⟨(R u84 Z945 84),Z5349,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1805 107),Z6851,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z3353,Z7494,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4777 u76 76) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z5506 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2072 102),(R Z6992 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3579,Z7713,Z3579,Z3579⟩⟩,⟨⟨Z615,(R Z4945 u112 112),Z615,Z615⟩,⟨(R Z1338 u122 122),(R (R (R Z5707 u100 100) u124 124) u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7152,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3833⟩,⟨⟨Z773,(R Z5215 u112 112),Z773,Z773⟩,⟨(R (R Z1603 u93 93) u127 127),Z6758,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7284,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4198 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4246 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z821 1),(R Z5252 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1649,Z6785,Z1649,Z1649⟩,⟨(R u121 Z2955 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4494 u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z1015 84),Z5403,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u117 Z1911 117),Z6885,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3425,Z7581,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4820 u76 76) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),(R (R Z5565 u93 93) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z7072 u28 28),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3645,(R (R Z7761 u28 28) u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u46 Z667 46),(R Z4974 u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1386,(R Z5855 u124 124),Z1386,Z1386⟩,⟨Z2656,Z7193,Z2656,Z2656⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4294,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z881,Z5304,Z881,Z881⟩,⟨(R u65 Z1689 65),(R Z6808 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7425,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4666 u112 112) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1070 u93 93),(R (R Z5430 u93 93) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z6903,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3491,Z7612,Z3491,Z3491⟩⟩,⟨⟨(R u106 Z473 106),(R Z4877 u76 76),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1227 84),(R (R Z5596 u100 100) u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2458 46),Z7102,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3691,(R Z7830 u52 52),Z3691,Z3691⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5001 u100 100) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6726,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u117 Z2764 117),(R Z7225 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R Z4024 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4347,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),(R (R Z5328 u93 93) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6837 u52 52),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z3324,Z7461,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z331 71),(R Z4735 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u118 118),Z5482,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2030,Z6940,Z2030,Z2030⟩,⟨Z3545,(R Z7688 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z540 u76 76),(R Z4925 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5681 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7132 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3783⟩,⟨⟨(R u71 Z740 71),Z5195,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1563,(R Z6746 u52 52),Z1563,Z1563⟩,⟨(R Z2851 u53 53),(R Z7256 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4400 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),(R (R Z5356 u100 100) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1825,Z6858,Z1825,Z1825⟩,⟨Z3372,Z7514,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z363 71),(R Z4791 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R (R Z5514 u93 93) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z7002,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨Z3594,(R Z7735 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z626,(R Z4951 u127 127),Z626,Z626⟩,⟨Z1355,(R (R Z5821 u112 112) u124 124),Z1355,Z1355⟩,⟨Z2632,Z7158,Z2632,Z2632⟩,Z3860⟩,⟨⟨Z777,(R (R Z5223 u93 93) u100 100),Z777,Z777⟩,⟨Z1614,Z6763,Z1614,Z1614⟩,⟨Z2912,(R Z7297 u28 28),Z2912,Z2912⟩,(R Z4205 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4225 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,(R (R Z5233 u93 93) u124 124),Z787,Z787⟩,⟨Z1634,Z6772,Z1634,Z1634⟩,⟨Z2924,(R Z7322 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4423 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5390 u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6867 u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3382,(R Z7526 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4798 u76 76) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R (R Z5524 u93 93) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7040,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3614,(R Z7741 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z649 u93 93),(R Z4959 u112 112),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1365 u28 28),(R Z5827 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2640,(R Z7170 u52 52),Z2640,Z2640⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4260 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z5285 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1654,Z6792,Z1654,Z1654⟩,⟨(R u57 Z3019 57),(R Z7401 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4621 u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1020 84),(R Z5411 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z1963 102),Z6890,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3434,(R Z7592 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4831 u76 76) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R (R (R Z5571 u93 93) u112 112) u127 127),Z1212,Z1212⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7080 u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3654,(R Z7774 u52 52),Z3654,Z3654⟩⟩,⟨⟨Z681,(R Z4984 u112 112),Z681,Z681⟩,⟨Z1392,Z6714,Z1392,Z1392⟩,⟨Z2662,Z7202,Z2662,Z2662⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4311 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z888 u20 20),(R (R Z5312 u124 124) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1704 65),Z6815,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7442 u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4684,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5438,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6912,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3505,Z7635,Z3505,Z3505⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z4884 u76 76) u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1245 57),(R Z5630 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2509 57),(R Z7118 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3753⟩,⟨⟨(R u7 Z713 7),(R Z5035 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),Z6733,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2825,(R Z7238 u28 28),Z2825,Z2825⟩,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4368 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,(R Z5337 u93 93),Z928,Z928⟩,⟨Z1768,(R Z6842 u28 28),Z1768,Z1768⟩,⟨Z3333,(R Z7472 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z336 7),(R Z4746 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5491 u112 112),Z1129,Z1129⟩,⟨Z2048,Z6963,Z2048,Z2048⟩,⟨Z3563,Z7698,Z3563,Z3563⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4935 u124 124),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1320,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1320,Z1320⟩,⟨(R (R Z2584 u52 52) u58 58),Z7140,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3823⟩,⟨⟨(R u71 Z749 71),Z5203,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,Z6751,Z1574,Z1574⟩,⟨(R u117 Z2863 117),(R Z7270 u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4230,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R Z5240 u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1639,Z6778,Z1639,Z1639⟩,⟨(R Z2928 u118 118),Z7336,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4450,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5395 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1897 u53 53),Z6875,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3388,Z7541,Z3388,Z3388⟩⟩,⟨⟨Z387,(R Z4807 u76 76),Z387,Z387⟩,⟨(R u71 Z1175 71),(R (R Z5529 u93 93) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2235 107),Z7048,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3619,(R Z7748 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z653,(R Z4964 u124 124),Z653,Z653⟩,⟨Z1373,(R Z5838 u112 112),Z1373,Z1373⟩,⟨Z2645,Z7179,Z2645,Z2645⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4268 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z5291 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R Z6796 u28 28),Z1659,Z1659⟩,⟨(R u57 Z3031 57),(R Z7409 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z294,(R Z4643 u124 124),Z294,Z294⟩,⟨Z1025,(R Z5418 u93 93),Z1025,Z1025⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6894,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z3446,Z7598,Z3446,Z3446⟩⟩,⟨⟨Z443,(R (R Z4836 u76 76) u124 124),Z443,Z443⟩,⟨(R u84 Z1220 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2423 u43 43),Z7088,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3663,(R Z7796 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z689,(R Z4989 u124 124),Z689,Z689⟩,⟨(R u84 Z1425 84),Z6718,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u84 Z2696 84),Z7208,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4322 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z895,Z5319,Z895,Z895⟩,⟨Z1728,(R Z6819 u28 28),Z1728,Z1728⟩,⟨(R (R (R Z3315 u112 112) u124 124) u127 127),(R Z7448 u28 28),(R (R (R Z3315 u112 112) u124 124) u127 127),(R (R (R Z3315 u112 112) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4691 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R (R Z5447 u100 100) u112 112),Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R Z6922 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3521,(R Z7647 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z514,(R (R Z4892 u76 76) u124 124),Z514,Z514⟩,⟨(R u121 Z1271 121),(R (R Z5637 u112 112) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2535 121),Z7123,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨(R u7 Z720 7),(R (R Z5040 u112 112) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R Z6738 u28 28),Z1553,Z1553⟩,⟨Z2833,(R Z7246 u52 52),Z2833,Z2833⟩,Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4376 u93 93) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),(R Z5345 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1789 u43 43),(R Z6847 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z3341,(R Z7488 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z340 7),(R Z4768 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5498 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2054 u38 38),(R Z6982 u28 28),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3570,Z7707,Z3570,Z3570⟩⟩,⟨⟨Z599,Z4939,Z599,Z599⟩,⟨Z1331,(R (R Z5697 u100 100) u127 127),Z1331,Z1331⟩,⟨Z2602,Z7147,Z2602,Z2602⟩,Z3828⟩,⟨⟨Z765,(R Z5208 u93 93),Z765,Z765⟩,⟨(R Z1600 u93 93),Z6755,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2888,Z7275,Z2888,Z2888⟩,(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4236,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R Z5246 u127 127),Z811,Z811⟩,⟨Z1643,Z6782,Z1643,Z1643⟩,⟨(R u57 Z2946 57),(R Z7355 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z268,(R (R Z4486 u100 100) u112 112),Z268,Z268⟩,⟨(R u84 Z1012 84),(R Z5400 u112 112),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z1902 102),Z6882,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3415,Z7571,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1191,(R Z5560 u93 93),Z1191,Z1191⟩,⟨Z2310,Z7057,Z2310,Z2310⟩,⟨Z3641,(R Z7753 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u46 Z659 46),(R Z4971 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1379,(R (R Z5845 u112 112) u124 124),Z1379,Z1379⟩,⟨Z2651,Z7189,Z2651,Z2651⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4287 u112 112),Z35,Z35⟩,⟨Z864,(R (R Z5296 u112 112) u124 124),Z864,Z864⟩,⟨(R u1 Z1672 1),(R Z6804 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7416,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4654 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1053 117),(R Z5425 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),(R Z6899 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3472,Z7607,Z3472,Z3472⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4847 u76 76) u100 100) u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1224,(R (R Z5591 u100 100) u112 112),Z1224,Z1224⟩,⟨(R u107 Z2440 107),Z7099,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3670,(R Z7817 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R Z700 u110 110),(R Z4996 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6723,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u117 Z2757 117),Z7219,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4342 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),(R Z5325 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6831,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z3320,Z7456,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z328 71),(R Z4722 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1110,(R (R Z5452 u100 100) u124 124),Z1110,Z1110⟩,⟨(R u71 Z2021 71),Z6937,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3530,(R Z7658 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4903 u76 76) u124 124) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1288,(R Z5646 u127 127),Z1288,Z1288⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7129 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3776⟩,⟨⟨(R u71 Z733 71),(R Z5049 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1559,Z6742,Z1559,Z1559⟩,⟨(R Z2848 u53 53),(R Z7252 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨Z159,(R (R Z4395 u93 93) u112 112),Z159,Z159⟩,⟨(R u84 Z948 84),(R Z5350 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1814 u100 100),Z6853,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3355,(R Z7502 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),(R Z4779 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R (R Z5508 u124 124) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6994 u28 28),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3589,(R Z7716 u52 52),Z3589,Z3589⟩⟩,⟨⟨Z620,Z4946,Z620,Z620⟩,⟨(R Z1339 u122 122),(R Z5817 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7153,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3854⟩,⟨⟨Z774,(R Z5220 u124 124),Z774,Z774⟩,⟨(R Z1604 u127 127),Z6759,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2909,(R Z7285 u52 52),Z2909,Z2909⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4247 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z5253 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1650,Z6786,Z1650,Z1650⟩,⟨(R u121 Z2957 121),Z7370,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4502 u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z1016 84),Z5405,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u117 Z1914 117),Z6886,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3427,(R Z7588 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4823 u76 76) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1204 u20 20),(R (R Z5566 u93 93) u112 112),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7073,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3647,(R (R Z7766 u28 28) u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u46 Z670 46),(R Z4976 u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1388,(R (R Z5862 u124 124) u127 127),Z1388,Z1388⟩,⟨Z2657,Z7194,Z2657,Z2657⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4304,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R Z5305 u124 124),Z882,Z882⟩,⟨(R u65 Z1692 65),Z6810,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z3203 126),(R Z7432 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4667 u112 112) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R Z5431 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6904,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3498,Z7613,Z3498,Z3498⟩⟩,⟨⟨(R u106 Z476 106),(R Z4878 u76 76),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1232,(R (R Z5597 u100 100) u127 127),Z1232,Z1232⟩,⟨Z2463,(R Z7105 u52 52),Z2463,Z2463⟩,⟨Z3692,(R Z7832 u52 52),Z3692,Z3692⟩⟩,⟨⟨(R Z704 u110 110),(R Z5029 u112 112),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1473 u61 61),(R Z6729 u52 52),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7227,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4350,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,(R Z5332 u93 93),Z907,Z907⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6838,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z3325,Z7463,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4737 u76 76) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),Z5485,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2035,(R Z6944 u52 52),Z2035,Z2035⟩,⟨Z3546,(R Z7689 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z547,Z4929,Z547,Z547⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5684 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7134 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3784⟩,⟨⟨(R u71 Z742 71),(R Z5196 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1564,Z6747,Z1564,Z1564⟩,⟨(R u117 Z2852 117),Z7258,(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4402 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z998 84),(R Z5357 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,(R Z6861 u52 52),Z1831,Z1831⟩,⟨Z3373,Z7515,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4792 u76 76) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),(R Z5515 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7007 u52 52),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3596,(R Z7736 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z629,(R Z4952 u93 93),Z629,Z629⟩,⟨Z1358,(R (R Z5822 u112 112) u127 127),Z1358,Z1358⟩,⟨Z2633,(R Z7161 u52 52),Z2633,Z2633⟩,Z3861⟩,⟨⟨Z779,(R Z5227 u93 93),Z779,Z779⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6764,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2914,Z7298,Z2914,Z2914⟩,(R Z4206 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31429 ok31429)
