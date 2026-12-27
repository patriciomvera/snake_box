import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s31962 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 8855419034664868462636) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 972852292611670024) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 7453376409769309945894) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11342585993) (lf 128654941151338) (lf 11342585993) (lf 11342585993)) (node (lf 90068884478223274941366282) (lf 1026938374865059926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 7969885229540465754124) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017742) (lf 8781541999571487998020) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11879587985) (lf 8412679153700431380508) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526761) (lf 1026937269984591944) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761551593620) (lf 7674566193072293806102) (lf 118761551593620) (lf 118761551593620)) (lf 3514795)) (node (node (lf 1269787) (lf 1144031964371599446) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 9372026971011221946454) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418591) (lf 7674737332057157451802) (lf 69825364418591) (lf 69825364418591)) (lf 3522881))) (node (node (node (lf 1204359) (lf 98966516621340) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 116560447832148) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453641) (lf 8781316788803793485836) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 7674737340853250474026) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479126669) (lf 112159514787912) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 1035953270701211748) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 7305604288900155785236) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 1071971067906211920) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 1080958479844114476) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 1144039658134208584) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 7969786155846221561878) (lf 135804250415255) (lf 135804250415255)) (lf 3326223)) (node (node (lf 8043618171440365453450) (lf 1026919682630516780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 401441) (lf 9372026978707803340900) (lf 401441) (lf 401441)) (node (lf 15101264032) (lf 792721501656055840) (lf 15101264032) (lf 15101264032)) (lf 3293515))) (node (node (node (lf 2483134469) (lf 100067101990956) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1053944579466543162) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 7969687071156861091852) (lf 120410416455883) (lf 120410416455883)) (node (lf 827469) (lf 7674728336952530599984) (lf 827469) (lf 827469))) (node (node (lf 385055) (lf 1144039659006836836) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 116560447045704) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670284) (lf 8781415872393642328084) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8523800679)) (node (node (lf 14295408773) (lf 12215189576) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 8855473095452583051340) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 7674755344256643710998) (lf 53332287332425) (lf 53332287332425)) (lf 3326235)) (node (node (lf 10537361549) (lf 8412553061706957799468) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 7453178234893030866952) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 891800693458386976) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342681))) (node (node (node (lf 73735) (lf 112162266734668) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 1008918478797406284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 7969759128750899150860) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332299202606) (lf 7305793463174249873470) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214731789) (lf 837768497206870044) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1144039661892517988) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 8781541973183208931348) (lf 14698569923) (lf 14698569923)) (lf 140204310388927)) (node (node (lf 10805764245) (lf 139649252048968) (lf 10805764245) (lf 10805764245)) (node (lf 1414162721943142426) (lf 9371981933915436531796) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14698561690) (lf 7453232287984164061210) (lf 14698561690) (lf 14698561690)) (lf 3260711)) (node (node (lf 2214846493) (lf 8855355984270085161004) (lf 2214846493) (lf 2214846493)) (node (lf 117111747289221) (lf 7453340364479616499720) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012120989734) (lf 7969786163542802956324) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 9371954890327439704108) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 5903624713299868942348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175128745) (lf 8781559997477323096102) (lf 16175128745) (lf 16175128745))) (node (node (lf 352267) (lf 12214919240) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 1144031965176905814) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 909804096851623948) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762097385646) (lf 972885277960503364) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1204243) (lf 98967590600748) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 1144030862041055304) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 7969732112650693017622) (lf 48934106488855) (lf 48934106488855)) (lf 3260681)) (node (node (lf 50031738740763) (lf 1080989266169692260) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732696719070832476190) (lf 8855464095949909688410) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105785658223678075989245982) (lf 972862188216320026) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162439))) (node (node (node (lf 1335435) (lf 12080971911) (lf 1335435) (lf 1335435)) (node (lf 125905424130181) (lf 125356540854372) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933166948361) (lf 7231799293808627335180) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857656139978) (lf 7969903260431649685546) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 6346382602072256233604) (lf 128652189450312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 1053968768722354278) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 7010483405318030360596) (lf 62127843385361) (lf 62127843385361)) (lf 1666396739890462770)) (node (node (lf 46731190509573) (lf 12080971848) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388643) (lf 7896161338824648720460) (lf 12282388643) (lf 12282388643)) (node (lf 972895731106496662) (lf 7674701301061115166742) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277077)) (node (node (lf 18143888236557) (lf 1144013272942362668) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 5903588682303826657288) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7453340377673756033056) (lf 1859683) (lf 1859683)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 1026915282369413164) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196643) (lf 116560312827976) (lf 96218610196643) (lf 96218610196643)) (node (lf 129207314784459) (lf 7231844329804901122060) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 7674737344151785357360) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 98967322066972) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 1080976072969683020) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653840) (lf 7453277320681902964756) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 17114783959)) (node (node (lf 7822230220957683957892) (lf 119858982617178) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855784546461073558) (lf 8265105231896812109908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210438565960) (lf 972859989193064470) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3522845)) (node (node (lf 720662262378037388) (lf 918828887084433452) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530236715075) (lf 7674566185375712411656) (lf 55530236715075) (lf 55530236715075)) (node (lf 6778560549) (lf 909815091967901728) (lf 6778560549) (lf 6778560549)) (lf 3211615))) (node (node (node (lf 1122439) (lf 117659824873558) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 1080976072835465292) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 7453277316283856453644) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090831) (lf 7453376422963449479230) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473609) (lf 981883685282988060) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 1026922976333332538) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 972858889681436692) (lf 48933972254741) (lf 48933972254741)) (lf 17114710206)) (node (node (lf 14563942551) (lf 1026932876501614668) (lf 14563942551) (lf 14563942551)) (node (lf 105015911276715) (lf 8855419057754612645974) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 7453250302382673575962) (lf 53332690034775) (lf 53332690034775)) (lf 3195179)) (node (node (lf 10625756950164884652048) (lf 8265096202707324796972) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 954875284410613892) (lf 7305793433487435923464) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577847527) (lf 7453367401470543560740) (lf 16577847527) (lf 16577847527)) (lf 3260783)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 9371972904725949218860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 6493920523659648335884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15436906664) (lf 7305703380186586021930) (lf 15436906664) (lf 15436906664))) (node (node (lf 1400971) (lf 123157517230176) (lf 1400971) (lf 1400971)) (node (lf 129204361715875) (lf 1053962171652587610) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040730831) (lf 6493929535256949604372) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 8781587036667273412678) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 918828893258481708) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328744) (lf 1080981565829988424) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 103367511432038939215151174) (lf 7453250300183650320406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195149)) (node (node (lf 85232590957989897477251082) (lf 100067639132204) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551833775) (lf 8855464099248444571744) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332689952801) (lf 7969741125347505913888) (lf 53332689952801) (lf 53332689952801)) (lf 3293511))) (node (node (node (lf 1597603) (lf 125355600994404) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 139650192015486) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12101460473106039095304) (lf 7969669056758351577100) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1071985919098699946) (lf 8781623050071129653290) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046286980775231620) (lf 1080976068271767563) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3020201997) (lf 1144042960293183594) (lf 3020201997) (lf 3020201997)) (node (lf 101553901350691461298454544) (lf 7674566191972782178324) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1859795)) (node (node (lf 10537312403) (lf 119858848399450) (lf 10537312403) (lf 10537312403)) (node (lf 6863008549520194945170) (lf 8043744298613848326220) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108003719927611542) (lf 7453367393773962166294) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227927)) (node (node (lf 1279039888305635340) (lf 954863188104085548) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 5682263782215928414216) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 7453367399271520305184) (lf 15772459235) (lf 15772459235)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 12215287815) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 125356405981256) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634004080183119200394) (lf 7969714092754625363980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574767) (lf 7674755358550294872112) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433739) (lf 810742501396021276) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 1026937275487649876) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 7453340371076686266388) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 1252047976952643590) (lf 139650191917182) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1107989974220062870) (lf 8855401042256591503444) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272277) (lf 6493974574551758274586) (lf 15101272277) (lf 15101272277)) (lf 3277089)) (node (node (lf 6375612447) (lf 1008900880974020652) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 7453250292487068925960) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 8781587015776552484896) (lf 125909316706469) (lf 125909316706469)) (lf 3342687))) (node (node (node (lf 1122313) (lf 123157382692871) (lf 1122313) (lf 1122313)) (node (lf 11879653541) (lf 1008922876843917396) (lf 11879653541) (lf 11879653541)) (node (lf 114362968260748) (lf 7231979437793722482700) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203907735727) (lf 7674755366246876266558) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5436219409) (lf 1053941279321047068) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 8634103149472806371386) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522401300) (lf 7453178242589612261398) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195139)) (node (node (lf 14563844233) (lf 1144026466813460556) (lf 14563844233) (lf 14563844233)) (node (lf 1532085) (lf 8855446079352376918102) (lf 1532085) (lf 1532085)) (node (lf 53332690001951) (lf 7674638252865355120666) (lf 53332690001951) (lf 53332690001951)) (lf 3178801)) (node (node (lf 123156108116112) (lf 8855392013067104190508) (lf 123156108116112) (lf 123156108116112)) (node (lf 1026937276964839556) (lf 7453376393276635529224) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577781927) (lf 7969903257133114802212) (lf 16577781927) (lf 16577781927)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 12080701451) (lf 1138821) (lf 1138821)) (node (lf 99517145063587) (lf 9372026947921477763116) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535120453701) (lf 7453151215494289850380) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960491) (lf 7453340383171314171946) (lf 7449960491) (lf 7449960491))) (node (node (lf 80999653353768227677749252) (lf 128655075401834) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 1035951071677956192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071971074416656582) (lf 5903651739295679725588) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194289) (lf 8781587038866296668234) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403111059) (lf 1008900885806055468) (lf 10403111059) (lf 10403111059)) (node (lf 1080961228892078224) (lf 1026943867054456904) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441748167) (lf 7231916392896497319958) (lf 119311441748167) (lf 119311441748167)) (lf 3211535)) (node (node (lf 120409073868947) (lf 954862088592457772) (lf 120409073868947) (lf 120409073868947)) (node (lf 139650796011694) (lf 8634112179761805312100) (lf 139650796011694) (lf 139650796011694)) (node (lf 12986944728738332016672) (lf 7231916398394055458848) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162443))) (node (node (node (lf 1409359877) (lf 139649252048907) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 981886985428484154) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 7010456379322219577356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 876589) (lf 7969849220534656024624) (lf 876589) (lf 876589))) (node (node (lf 647185) (lf 1008923970718318603) (lf 647185) (lf 647185)) (node (lf 11611234469) (lf 981886985562701882) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353741) (lf 6494019607249497178132) (lf 132506252353741) (lf 132506252353741)) (lf 2023543)) (node (node (lf 10537312389) (lf 128654941421674) (lf 10537312389) (lf 10537312389)) (node (lf 99517749035156) (lf 8855419052257054507084) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973401685) (lf 7453376400973216923670) (lf 5973401685) (lf 5973401685)) (lf 3162395)) (node (node (lf 88521223397517) (lf 1080963977670688812) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 7453160220494521352200) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 8781532972581023940640) (lf 15504007363) (lf 15504007363)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 102266662084666) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 139650057355336) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 7969732107153134878732) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 7969930285327948841008) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695919) (lf 8412490002516081475612) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 1053962171786805338) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 7453367392674450538516) (lf 14295916691) (lf 14295916691)) (lf 69826438225983)) (node (node (lf 14429642899) (lf 117659019165768) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 9371954912317672259668) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 7453205266386399789082) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309861)) (node (node (lf 4228112407) (lf 7822338316140471222316) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 7674638242969750470664) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 7969741127546529169444) (lf 61029808136231) (lf 61029808136231)) (lf 3490145))) (node (node (node (lf 1188989884648439812) (lf 125356406300772) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400875) (lf 1080980470881976404) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 7453367388276404027404) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485263) (lf 936853182406590526) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940557) (lf 1026906483658915868) (lf 14026940557) (lf 14026940557)) (node (lf 7583703087) (lf 1053954470104891464) (lf 7583703087) (lf 7583703087)) (node (lf 118761551708356) (lf 7010483406417541988374) (lf 118761551708356) (lf 118761551708356)) (lf 3293443)) (node (node (lf 118757994446996) (lf 1026937274548125780) (lf 118757994446996) (lf 118757994446996)) (node (lf 1482909) (lf 9371972927815693402198) (lf 1482909) (lf 1482909)) (node (lf 69825364451415) (lf 7969849208440028119066) (lf 69825364451415) (lf 69825364451415)) (lf 3391803)) (node (node (lf 2886000675) (lf 8634040091381441675308) (lf 2886000675) (lf 2886000675)) (node (lf 56630151028807) (lf 7969903241739952013320) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 7453250308979743342630) (lf 127008828350631) (lf 127008828350631)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 9371927868729675431980) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8781623031379431981064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 7674755353052736733222) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 756683911430455428) (lf 128654940913675) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267570048622602) (lf 1035945574119817302) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 8781541968785162420236) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762366017710) (lf 7674755369545411149892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14027071633) (lf 8486529180390187106332) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 1035944469373550664) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 7969714098252183502870) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 32437673631771) (lf 1144034163394855002) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 8412724223781565628506) (lf 4228341791) (lf 4228341791)) (node (lf 105784551419033653416149022) (lf 7969885237237047148570) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567))) (node (node (node (lf 1335431) (lf 85771235688476) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 117659959459926) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166964745) (lf 5903633720499123699724) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962027) (lf 7969885246033140170794) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552868493) (lf 119856096297032) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 1053967669210726500) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 7453178241490100633620) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 1071975465952723032) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1144008874627416108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 1053968763756265544) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 8781442895090918227990) (lf 118211661586583) (lf 118211661586583)) (lf 3178773)) (node (node (lf 981886983751221386) (lf 1035926881885274156) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175926021586976) (lf 9372026979807314968678) (lf 175926021586976) (lf 175926021586976)) (node (lf 15101198496) (lf 8781442900588476366880) (lf 15101198496) (lf 15101198496)) (lf 3342667))) (node (node (node (lf 4630618117) (lf 94567328710700) (lf 4630618117) (lf 4630618117)) (node (lf 1324114368157466630) (lf 1080966177230815290) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 129206509478091) (lf 6272613637970259607564) (lf 129206509478091) (lf 129206509478091)) (node (lf 827437) (lf 7969876242132420296752) (lf 827437) (lf 827437))) (node (node (lf 647199) (lf 1053968765970890854) (lf 647199) (lf 647199)) (node (lf 11879686285) (lf 123157516910664) (lf 11879686285) (lf 11879686285)) (node (lf 1008921229322190992) (lf 7010555462912068419604) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8523800663)) (node (node (lf 14295670933) (lf 112162401222732) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322663) (lf 8855491109851092566092) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 7969903249436533407766) (lf 6510288981) (lf 6510288981)) (lf 3375389)) (node (node (lf 88521223348365) (lf 8486340038001930223660) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 7231844327605877866504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 8781541979780278698016) (lf 1876069) (lf 1876069)) (lf 3359067))) (node (node (node (lf 188423) (lf 112162266767436) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 1026932877306921036) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448781) (lf 8781415867995595816972) (lf 5436448781) (lf 5436448781)) (node (lf 110621361574202983892762670) (lf 7453367415764194721854) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288473613) (lf 98966516072476) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 1144040761404145766) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 7674755343157132083220) (lf 14698569875) (lf 14698569875)) (lf 17114775790)) (node (node (lf 10134659209) (lf 954875282463555660) (lf 10134659209) (lf 10134659209)) (node (lf 12819325099) (lf 8855491114249139077204) (lf 12819325099) (lf 12819325099)) (node (lf 14698496154) (lf 7969741122048971030554) (lf 14698496154) (lf 14698496154)) (lf 3309863)) (node (node (lf 2214830097) (lf 9371864818334892130348) (lf 2214830097) (lf 2214830097)) (node (lf 125907840311429) (lf 7674701293364533772296) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911075) (lf 7231979450987862016036) (lf 16040911075) (lf 16040911075)) (lf 3506535)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 8486529189186280128556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 6051198665889813790732) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175112361) (lf 972868785286086694) (lf 16175112361) (lf 16175112361))) (node (node (lf 614411) (lf 112162400952396) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 1008926175378800730) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 8781559983183671934988) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 7674755370644922777670) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1543675923) (lf 100067102228524) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 1008923970718318664) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470535) (lf 7453232285785140805654) (lf 52232641470535) (lf 52232641470535)) (lf 3293449)) (node (node (lf 50031738707987) (lf 1144039660952993892) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911309487) (lf 9371981937213971415130) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 7010501426313609642016) (lf 1843297) (lf 1843297)) (lf 3211591))) (node (node (node (lf 1597579) (lf 12080971915) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 126456052482150) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 7305586270103599759372) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139946) (lf 909820589526040618) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7526974222789667537028) (lf 131948912115719) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3020251173) (lf 1080990366486626406) (lf 3020251173) (lf 3020251173)) (node (lf 101553310987325458780586000) (lf 7231844334202947633172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023651)) (node (node (lf 1243008891726479364) (lf 112162267005004) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12282388627) (lf 8412670172889455689804) (lf 12282388627) (lf 12282388627)) (node (lf 1108004270019068054) (lf 7969849206241004863510) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293461)) (node (node (lf 15944730714125) (lf 837769597792239660) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644342851) (lf 7010393326728413020168) (lf 6644342851) (lf 6644342851)) (node (lf 6913040483) (lf 7969849211738563002400) (lf 6913040483) (lf 6913040483)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 1035922481624170540) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707747) (lf 117659824472136) (lf 100616656707747) (lf 100616656707747)) (node (lf 129207314800843) (lf 7305631306099873546252) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574827) (lf 7969885249331675054128) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187975) (lf 100066833694748) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 963886880704348244) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 7674638249566820237332) (lf 1728595) (lf 1728595)) (lf 17114783927)) (node (node (lf 1237015) (lf 125356540756068) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 8412679184486756958292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509781) (lf 6051252716781923729434) (lf 123709622509781) (lf 123709622509781)) (lf 3178785)) (node (node (lf 2214846491) (lf 954857684640268332) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128323) (lf 7969714090555602108424) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603336999258325028) (lf 8781559994178788212768) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244383))) (node (node (node (lf 1237127) (lf 117659824906326) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 1144026467618766924) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 7674638245168773726220) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090799) (lf 7674737351848366751806) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957257) (lf 1008905283047260188) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 7896125300132025040954) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522516036) (lf 5903651740395191353366) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 140204243271870)) (node (node (lf 14563860617) (lf 1035940075756372044) (lf 14563860617) (lf 14563860617)) (node (lf 105015911276699) (lf 9371927891819419615318) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034767) (lf 7969759136447480545306) (lf 53332690034767) (lf 53332690034767)) (lf 3244331)) (node (node (lf 10805813393) (lf 8412670155297269645356) (lf 10805813393) (lf 10805813393)) (node (lf 1026932878448541828) (lf 7453367386077380771848) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 7453376408669798318116) (lf 16040911047) (lf 16040911047)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 1315106069256880132) (lf 8855473077860397006892) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1035945575395639430) (lf 7010429357724455305228) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16108011688) (lf 7453277332776530870314) (lf 16108011688) (lf 16108011688))) (node (node (lf 1663115) (lf 125356540485732) (lf 1663115) (lf 1663115)) (node (lf 129205167055019) (lf 1080983769416859738) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 7010438369321756573716) (lf 13893198023) (lf 13893198023)) (node (lf 7583965233) (lf 972886377472131142) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403094675) (lf 954857690277511212) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 1026940568519524424) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151126) (lf 7969759134248457289750) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244301)) (node (node (lf 85232590957989897410068490) (lf 837768498280611884) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192430) (lf 9371972933313251541088) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332287299617) (lf 6494019613846566944800) (lf 53332287299617) (lf 53332287299617)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 126455112622182) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 102266661568570) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 8781325796003048243212) (lf 1663051) (lf 1663051)) (node (lf 925803) (lf 7231979457584931782704) (lf 925803) (lf 925803))) (node (node (lf 139275) (lf 1080976070084001868) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 1144046258828066928) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 7969714097152671875092) (lf 123709085573325) (lf 123709085573325)) (lf 1859763)) (node (node (lf 12147925139) (lf 123157383282784) (lf 12147925139) (lf 12147925139)) (node (lf 12148170917) (lf 8486466156383682871372) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 7674728322658879438870) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 1279038238836817932) (lf 981884785868357676) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 5903624711100845686792) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 7674728328156437577760) (lf 15369789635) (lf 15369789635)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 12215287943) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 126455917625416) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478226456714) (lf 720652912501719052) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438324327) (lf 7969903263730184568880) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695883) (lf 774704902646890524) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 1035944474742407252) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 7969849205141493235732) (lf 14430150867) (lf 14430150867)) (lf 1144050110474928310)) (node (node (lf 1252047977422446598) (lf 954865386858905658) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 9076653868811560468630) (lf 9371909876321398472788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 7010483408616565243930) (lf 123159866687700) (lf 123159866687700)) (lf 3178789)) (node (node (lf 2080595991) (lf 1026915279751938092) (lf 2080595991) (lf 2080595991)) (node (lf 46734143692805) (lf 7231916385199915925512) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369543845) (lf 972865486751203360) (lf 15369543845) (lf 15369543845)) (lf 3375457))) (node (node (node (lf 1188959098322862084) (lf 123157383012448) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11342749833) (lf 1026937275353432148) (lf 11342749833) (lf 11342749833)) (node (lf 112713499443340) (lf 7453340366678639755276) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773485287) (lf 7969903271426765963326) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9731940489) (lf 1080962877085319196) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 8855464078357723643962) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530437) (lf 7969687076654419230742) (lf 119311307530437) (lf 119311307530437)) (lf 3227907)) (node (node (lf 14563942537) (lf 963886879764824148) (lf 14563942537) (lf 14563942537)) (node (lf 1532077) (lf 8486529212276024311894) (lf 1532077) (lf 1532077)) (node (lf 69825498701903) (lf 7969786158045244817434) (lf 69825498701903) (lf 69825498701903)) (lf 3211569)) (node (node (lf 1335331) (lf 8043744281021662281772) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7674737322161552801800) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 909817290991157284) (lf 15503777959) (lf 15503777959)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 9060286475) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 102266796671034) (lf 125905424130211) (lf 125905424130211)) (node (lf 48933166964805) (lf 7674512144379207122956) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 7969849217236121141290) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000833945388945089052676) (lf 131953610252400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695816810634) (lf 1053965470187470944) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1712209) (lf 6272586620770541846548) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 972888576495386698) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 1026915284315570220) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1053965465221333064) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 7305703369191469744150) (lf 119311441748119) (lf 119311441748119)) (lf 3244303)) (node (node (lf 837755303000948874) (lf 963869287847215148) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 516145) (lf 8855473108646722584676) (lf 516145) (lf 516145)) (node (lf 1585320401054597152) (lf 7305703374689027883040) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195211))) (node (node (node (lf 2483101701) (lf 98967589584903) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 1008908583192756282) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 99740291179273090748661770) (lf 7231817308207136849932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925797) (lf 855780692532379696) (lf 925797) (lf 925797))) (node (node (lf 253963) (lf 1008923973604081750) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 1026922981836488762) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 7010528441314304147476) (lf 123709085556881) (lf 123709085556881)) (lf 1040503)) (node (node (lf 12147990677) (lf 131953476305008) (lf 12147990677) (lf 12147990677)) (node (lf 105015642841255) (lf 8634103159368411021388) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 7674737329858134196246) (lf 53332287348809) (lf 53332287348809)) (lf 3195163)) (node (node (lf 10805813403) (lf 1144014372453990444) (lf 10805813403) (lf 10805813403)) (node (lf 14161600707) (lf 7969669054559328321544) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7453376406470775062560) (lf 15504007331) (lf 15504007331)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 102266662117434) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 954875283268862028) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921869) (lf 7453232280287582666764) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 8781587024572645507120) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927837190414745734) (lf 8633850931400998748188) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 7449468967) (lf 1144034164334379098) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 7453376399873705295892) (lf 14698602707) (lf 14698602707)) (lf 1720444884563640414)) (node (node (lf 14429905047) (lf 119858042454088) (lf 14429905047) (lf 14429905047)) (node (lf 1414164371814629418) (lf 8634103163766457532500) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 7674566195271317061658) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162407)) (node (node (lf 6375596055) (lf 8043699245025388494892) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 7969786148149640167432) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219142) (lf 7453250307880231714852) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3514795))) (node (node (node (lf 1188989885118226438) (lf 126455917895782) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 32438747504683) (lf 1144030865665278036) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465223) (lf 7969876222341210996748) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 972881979425620030) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715081) (lf 8412634117704157593628) (lf 10805715081) (lf 10805715081)) (node (lf 7583703085) (lf 1080976068271767624) (lf 7583703085) (lf 7583703085)) (node (lf 118761551708308) (lf 7231844335302459260950) (lf 118761551708308) (lf 118761551708308)) (lf 3318163)) (node (node (lf 118757323341960) (lf 1053958872312397908) (lf 118757323341960) (lf 118757323341960)) (node (lf 1417373) (lf 8634112172065223917654) (lf 1417373) (lf 1417373)) (node (lf 52232909938719) (lf 855768597904474138) (lf 52232909938719) (lf 52232909938719)) (lf 3440955)) (node (node (lf 6644129827) (lf 8855401020266358947884) (lf 6644129827) (lf 6644129827)) (node (lf 56630687899719) (lf 909801897828368392) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 7453277330577507614758) (lf 135805726941383) (lf 135805726941383)) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 8412724198492798189612) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 5534689831825006821388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175128805) (lf 7969903258232626429990) (lf 16175128805) (lf 16175128805))) (node (node (lf 106507) (lf 128654941184106) (lf 106507) (lf 106507)) (node (lf 90068884532266470469812234) (lf 1053959972629332054) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7449731147) (lf 7674755338759085572108) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 7969903274725300846660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027202705) (lf 8634103132980131954716) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849705) (lf 1053958868151468104) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775721031) (lf 7010501420816051503126) (lf 52232775721031) (lf 52232775721031)) (lf 3211529)) (node (node (lf 50031738724379) (lf 1026943871617892448) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 8486511200076538052698) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424664121374) (lf 7674755346455666966554) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178821))) (node (node (node (lf 1597575) (lf 1053928084040663068) (lf 1597575) (lf 1597575)) (node (lf 99517145063557) (lf 119858982715482) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852101) (lf 6493929530858903093260) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411765419) (lf 8781541985277836836906) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552835717) (lf 123151745351691) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 1080989266974998628) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 7969687075554907602964) (lf 62128917192777) (lf 62128917192777)) (lf 811091)) (node (node (lf 1220629) (lf 12215287976) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 1144040757645852744) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 7231979443291280621590) (lf 135804116066455) (lf 135804116066455)) (lf 3195157)) (node (node (lf 1286173) (lf 1053941280394788908) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 5460866824533992112136) (lf 1597507) (lf 1597507)) (node (lf 123709555343520) (lf 7231979448788838760480) (lf 123709555343520) (lf 123709555343520)) (lf 3178833))) (node (node (node (lf 2483200005) (lf 918828891312324652) (lf 2483200005) (lf 2483200005)) (node (lf 1324114368627269638) (lf 1144016572014116922) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 120410282221763) (lf 6493974566855176880140) (lf 120410282221763) (lf 120410282221763)) (node (lf 630829) (lf 8781532981377116962864) (lf 630829) (lf 630829))) (node (node (lf 647215) (lf 1080992562758418538) (lf 647215) (lf 647215)) (node (lf 11611185293) (lf 125356540198984) (lf 11611185293) (lf 11611185293)) (node (lf 1080978823360118928) (lf 7231916391796985692180) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7986798679)) (node (node (lf 117108525670533) (lf 116560447733844) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 9372026965513663807564) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385289) (lf 936831192174034966) (lf 5973385289) (lf 5973385289)) (lf 3391773)) (node (node (lf 10805813389) (lf 8633913990591875072044) (lf 10805813389) (lf 10805813389)) (node (lf 1613893) (lf 7305631303900850290696) (lf 1613893) (lf 1613893)) (node (lf 6778806309) (lf 7674755349754201849888) (lf 6778806309) (lf 6778806309)) (lf 3391835))) (node (node (node (lf 319495) (lf 116560313245780) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 1035940076561678412) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 7231916387398939181068) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090855) (lf 7674728344649111994430) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5435957261) (lf 918833290499686428) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 1080992565644099690) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 7969903248337021779988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204243271870)) (node (node (lf 14563860629) (lf 963882481718313036) (lf 14563860629) (lf 14563860629)) (node (lf 12819325083) (lf 8412697199984778100822) (lf 12819325083) (lf 12819325083)) (node (lf 120410617757850) (lf 6494019610548032061466) (lf 120410617757850) (lf 120410617757850)) (lf 3326247)) (node (node (lf 53328528777233) (lf 7896161321232462676012) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182341) (lf 7969849198544423469064) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 7453340379872779288612) (lf 15504007367) (lf 15504007367)) (lf 3162479)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 8634103141776224976940) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 6124985642184786214924) (lf 127008023044291) (lf 127008023044291)) (node (lf 16108011748) (lf 7010555475006696325162) (lf 16108011748) (lf 16108011748))) (node (node (lf 1155211) (lf 116560447463508) (lf 1155211) (lf 1155211)) (node (lf 129204227498147) (lf 1026940573888315482) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 936825694615896076) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 7969930297422576746566) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 837764099965665324) (lf 1812111379) (lf 1812111379)) (node (lf 132503030800529) (lf 1026938369496236104) (lf 132503030800529) (lf 132503030800529)) (node (lf 65427317907527) (lf 6494019608349008805910) (lf 65427317907527) (lf 65427317907527)) (lf 3326217)) (node (node (lf 85231410240267290920763402) (lf 1144040760464621670) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866551) (lf 9372026973210245202010) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018385) (lf 7453223284083444187168) (lf 53332690018385) (lf 53332690018385)) (lf 3227975))) (node (node (node (lf 1335443) (lf 12215189639) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 128655075737706) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101460473106039095364) (lf 7453160222693544607756) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 130857655943338) (lf 8781559999676346351658) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7527046280383705464964) (lf 1026932874555457612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020251149) (lf 1144040761269928038) (lf 3020251149) (lf 3020251149)) (node (lf 101553901283135817486237712) (lf 7305631310497920057364) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023635)) (node (node (lf 10182981046450943836164) (lf 116560313516116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 8634031101774372962380) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 855766398881218582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162391)) (node (node (lf 18143888187405) (lf 100067101442092) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 7453115184498247565320) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 855771896439357472) (lf 7181492323) (lf 7181492323)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 1053936880133685292) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774371) (lf 119858847760456) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314768067) (lf 7453205258689818394636) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574823) (lf 891809489551409200) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433745) (lf 1026913084487008284) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 981901279213862996) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 8781442893991406600212) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 1252017190627065862) (lf 128655075639402) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1107989974220161174) (lf 8486466160781729382484) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384981) (lf 6125039693076896153626) (lf 14564384981) (lf 14564384981)) (lf 3211553)) (node (node (lf 2214846487) (lf 963864884029227052) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 7453223270889304653832) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789637) (lf 7969930276531855818784) (lf 15369789637) (lf 15369789637)) (lf 3277151))) (node (node (node (lf 1368199) (lf 119858848129114) (lf 1368199) (lf 1368199)) (node (lf 11342766217) (lf 963886880570130516) (lf 11342766217) (lf 11342766217)) (node (lf 114362968260804) (lf 7969786150348663422988) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735783) (lf 7969885257028256448574) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288604689) (lf 1026919681556774940) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 8412679170193105797178) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522515988) (lf 6493947550754970746902) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162371)) (node (node (lf 10805747849) (lf 1053954474265886796) (lf 10805747849) (lf 10805747849)) (node (lf 105015911211163) (lf 8412724221582542372950) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 7305703371390492999706) (lf 69825498701915) (lf 69825498701915)) (lf 3260715)) (node (node (lf 15100813469) (lf 8486457131592242069548) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276495052932) (lf 7674728314962298044424) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 7969885242734605287460) (lf 16040911015) (lf 16040911015)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069726666756) (lf 8855491092258906521644) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1035945575865442438) (lf 7231790286609372577804) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16107995304) (lf 7674638261661448142890) (lf 16107995304) (lf 16107995304))) (node (node (lf 1155085) (lf 125356540518500) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 1144034164200161370) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 7453160227091591118868) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 1071965570348073030) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013707411) (lf 963864889532268588) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 1035947767908483144) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511405016791359471638) (lf 8781415873493153955862) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293453)) (node (node (lf 120407060603027) (lf 98967589814316) (lf 120407060603027) (lf 120407060603027)) (node (lf 139650796044470) (lf 9371981940512506298464) (lf 139650796044470) (lf 139650796044470)) (node (lf 1585320401457315920) (lf 7453250305681208459296) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408201))) (node (node (node (lf 1089541) (lf 128654135877738) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 918836590645182522) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 58829979623499) (lf 5903651734897633214476) (lf 58829979623499) (lf 58829979623499)) (node (lf 876645) (lf 7305766433879904206896) (lf 876645) (lf 876645))) (node (node (lf 253969) (lf 963886877818667092) (lf 253969) (lf 253969)) (node (lf 11879686315) (lf 102266795786298) (lf 11879686315) (lf 11879686315)) (node (lf 132505178595533) (lf 7453223277486374420500) (lf 132505178595533) (lf 132505178595533)) (lf 1728691)) (node (node (lf 14295408787) (lf 125356406538340) (lf 14295408787) (lf 14295408787)) (node (lf 12148170901) (lf 8855401037858544992332) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348821) (lf 882787996645490710) (lf 53332287348821) (lf 53332287348821)) (lf 3293463)) (node (node (lf 1279039888305586188) (lf 1026920782142144556) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 7453151213295266594824) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 7969876233336327274528) (lf 15369789603) (lf 15369789603)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 12215287819) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 128654940913736) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478159274122) (lf 8781370831999322030092) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076833839) (lf 909823888060923952) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433735) (lf 7527046286976412385308) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 1144030865799495764) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 855765299369590804) (lf 14698586323) (lf 14698586323)) (lf 25233899608)) (node (node (lf 10256777031044682629126) (lf 112161460944968) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 8265123246295321624660) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 7231844337501482516506) (lf 1794139) (lf 1794139)) (lf 3195173)) (node (node (lf 4228112411) (lf 1053936877918814252) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 7305703361494888349704) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909249589412) (lf 8781623044573571514400) (lf 125909249589412) (lf 125909249589412)) (lf 3408225))) (node (node (node (lf 9740205138888510980100) (lf 123157382692875) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879653513) (lf 1035944474608189524) (lf 11879653513) (lf 11879653513)) (node (lf 114362968211596) (lf 7969849200743446724620) (lf 114362968211596) (lf 114362968211596)) (node (lf 131407411994831) (lf 909831584642318398) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715085) (lf 1144013271868620828) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 9371972912422530613306) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 693636812295585814) (lf 117112149942421) (lf 117112149942421)) (lf 3252619)) (node (node (lf 87970997764232) (lf 981901278274338900) (lf 87970997764232) (lf 87970997764232)) (node (lf 1532061) (lf 8634103164865969160278) (lf 1532061) (lf 1532061)) (node (lf 69825498701855) (lf 7231979445490303877146) (lf 69825498701855) (lf 69825498701855)) (lf 3309873)) (node (node (lf 2617548835) (lf 8412679162496524402732) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 7969885227341442498568) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526599) (lf 972867685774458916) (lf 131407143526599) (lf 131407143526599)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 92369446854684) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 12215287880) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 7969660049559096819724) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 7453367404769078444074) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 102263910105146) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 1080987067951743072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 7010456383720266088468) (lf 53331750412365) (lf 53331750412365)) (node (lf 16174948529) (lf 8781623067663315697738) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161207443) (lf 1035922483570327596) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 1053967664244621384) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415303) (lf 7453277321781414592534) (lf 135804250415303) (lf 135804250415303)) (lf 3260687)) (node (node (lf 981870491076804746) (lf 981883686356729900) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 516129) (lf 8855491123045232099428) (lf 516129) (lf 516129)) (node (lf 123709622460577) (lf 7453277327278972731424) (lf 123709622460577) (lf 123709622460577)) (lf 3244363))) (node (node (node (lf 4630585349) (lf 98967590330412) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1026922981702271034) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 7305604284502109274124) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 925773) (lf 7305793455477668479024) (lf 925773) (lf 925773))) (node (node (lf 385035) (lf 1144031961552699403) (lf 385035) (lf 385035)) (node (lf 11611234445) (lf 1053944579600760890) (lf 11611234445) (lf 11611234445)) (node (lf 132505178579089) (lf 7305676346494193844244) (lf 132505178579089) (lf 132505178579089)) (lf 974951)) (node (node (lf 14295474325) (lf 139650057699454) (lf 14295474325) (lf 14295474325)) (node (lf 105015642841239) (lf 8855464088253328293964) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288983) (lf 7969885235038023893014) (lf 6510288983) (lf 6510288983)) (lf 3244315)) (node (node (lf 86322065875085) (lf 837764093523214380) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 5903651732698609958920) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 7674737335355692335136) (lf 15772442819) (lf 15772442819)) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 12080701512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 963882482523619404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 6494019602851450667020) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 972874282844225584) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187857) (lf 8855211860285916020764) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 1053967669344944228) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 7674737328758622568468) (lf 14430134467) (lf 14430134467)) (lf 1720444884563640382)) (node (node (lf 118209782145171) (lf 123156577386568) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 8855464092651374805076) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 7969714100451206758426) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211559)) (node (node (lf 6375858207) (lf 8412634126500250615852) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 7231979435594699227144) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219110) (lf 7969759141945038684196) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391845))) (node (node (node (lf 92918464454789) (lf 126455917928550) (lf 92918464454789) (lf 92918464454789)) (node (lf 58827831877675) (lf 981902378591273046) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 7453376395475658784780) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452495) (lf 7674737355146901635140) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456905) (lf 8633995046589074866204) (lf 11879456905) (lf 11879456905)) (node (lf 7583703057) (lf 963886874261880904) (lf 7583703057) (lf 7583703057)) (node (lf 972894631594852500) (lf 7305631311597431685142) (lf 972894631594852500) (lf 972894631594852500)) (lf 3350935)) (node (node (lf 118757994446984) (lf 1144030864859971668) (lf 118757994446984) (lf 118757994446984)) (node (lf 102266662387868) (lf 8855473100950141190230) (lf 102266662387868) (lf 102266662387868)) (node (lf 69825364451407) (lf 7453367395972985421850) (lf 69825364451407) (lf 69825364451407)) (lf 3277119)) (node (node (lf 11208532131) (lf 9371909854331165917228) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 8781559980984648679432) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805726941351) (lf 7453340380972290916390) (lf 135805726941351) (lf 135805726941351)) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 8634085127377715462188) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 5682263784414951669772) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023721) (lf 909818390502785062) (lf 15504023721) (lf 15504023721))) (node (node (lf 221195) (lf 139650057429118) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1080981570393604182) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 7969903243938975268876) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762365821102) (lf 7969930296323065118788) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7674638256168252833928) (lf 8855464061865049227292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390276241) (lf 1080980466318344264) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232775720983) (lf 7453223278585886048278) (lf 52232775720983) (lf 52232775720983)) (lf 3227913)) (node (node (lf 32437673615379) (lf 1053965469382164576) (lf 32437673615379) (lf 32437673615379)) (node (lf 8523341871) (lf 8855446081551400173658) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424395685918) (lf 7969903251635556663322) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227973))) (node (node (node (lf 1204363) (lf 94569275416620) (lf 1204363) (lf 1204363)) (node (lf 125906229469349) (lf 123157517598816) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 7010438364923710062604) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 7674755355251759988778) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552966797) (lf 125353654517832) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288703019) (lf 1144039661758300260) (lf 3288703019) (lf 3288703019)) (node (lf 53331750363153) (lf 6272613642368306118676) (lf 53331750363153) (lf 53331750363153)) (lf 679987)) (node (node (lf 46731190509587) (lf 102266662355002) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550856883) (lf 1144042956669141064) (lf 12550856883) (lf 12550856883)) (node (lf 1108004270019068102) (lf 7453340372176197894166) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227925)) (node (node (lf 18143888236565) (lf 1080962878159061036) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 5682227753418909384712) (lf 4765294659) (lf 4765294659)) (node (lf 123709555343520) (lf 7305766425083811184672) (lf 123709555343520) (lf 123709555343520)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 963864887586111532) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 112162266251336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206375243971) (lf 7010483400919983849484) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 7453376415266868084784) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 774711505353801756) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 139650191573064) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670224) (lf 7305703368091958116372) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17114783975)) (node (node (lf 117110136283269) (lf 117659959361622) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 8043744303011894837332) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 8781587010278994346006) (lf 6510288969) (lf 6510288969)) (lf 3440925)) (node (node (lf 10537312397) (lf 8855274919476792344620) (lf 10537312397) (lf 10537312397)) (node (lf 46734143692867) (lf 7453205256490795139080) (lf 46734143692867) (lf 46734143692867)) (node (lf 55531981545509) (lf 7969903254934091546656) (lf 55531981545509) (lf 55531981545509)) (lf 3162463))) (node (node (node (lf 581639) (lf 116560313278548) (lf 581639) (lf 581639)) (node (lf 11342766245) (lf 1053954475071193164) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082829) (lf 7305703363693911605260) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735787) (lf 7969876249829001691198) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214731785) (lf 954862087518715932) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1144046258962284656) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 8781559987581718446100) (lf 1744981) (lf 1744981)) (lf 17114775742)) (node (node (lf 10805764233) (lf 981896880227827788) (lf 10805764233) (lf 10805764233)) (node (lf 12550758555) (lf 8486484176279750525014) (lf 12550758555) (lf 12550758555)) (node (lf 120410617757850) (lf 7305676349792728727578) (lf 120410617757850) (lf 120410617757850)) (lf 3162411)) (node (node (lf 6509830173) (lf 8043735273822407524396) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276964839618) (lf 855758702299824136) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007335) (lf 7969849213937586257956) (lf 15504007335) (lf 15504007335)) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 1315075282931302404) (lf 8855464070661142249516) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 963883583311200390) (lf 6272559594774731063308) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131956832239784) (lf 7231916403891613597738) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1269899) (lf 117659959091286) (lf 1269899) (lf 1269899)) (node (lf 129205167038635) (lf 1035947773143072858) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 972854491634925580) (lf 14027448519) (lf 14027448519)) (node (lf 7584211025) (lf 936857580453101638) (lf 7584211025) (lf 7584211025))) (node (node (lf 1812127763) (lf 94569274867756) (lf 1812127763) (lf 1812127763)) (node (lf 797232803100295312) (lf 1053959967663112264) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 7010528442413815775254) (lf 52232641372183) (lf 52232641372183)) (lf 3178765)) (node (node (lf 85232590831888008332066826) (lf 1144042959487877226) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866543) (lf 8634103170363527299168) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018337) (lf 7453232291282698944544) (lf 53332690018337) (lf 53332690018337)) (lf 3260743))) (node (node (node (lf 1597587) (lf 102265856811066) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 131953610621040) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101460469257547055112) (lf 7674521151578461880332) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 129207784521898) (lf 972870984309342250) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7527046286980976582794) (lf 1053954472319729740) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1080992565509881962) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 7453205263087864905748) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2023603)) (node (node (lf 1243039678052057092) (lf 117659825143894) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12550824083) (lf 8855392030659290234956) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 7305793441184017317910) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3211543)) (node (node (lf 1279039888305635348) (lf 918834391085056044) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5570617411) (lf 7969624018563054534664) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 7305793446681575456800) (lf 15504023779) (lf 15504023779)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 1080958477897957420) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 123157382692936) (lf 100617059377319) (lf 100617059377319)) (node (lf 8043708269824413548682) (lf 7674566187574735667212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897103) (lf 8781541988576371720240) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695889) (lf 1053934682251280412) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 1008922876978135124) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 7231979442191768993812) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 10256777031044682629126) (lf 131953610522736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986125593821334) (lf 8634040113371674230868) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272279) (lf 6272613645666841002010) (lf 15101272279) (lf 15101272279)) (lf 3244321)) (node (node (lf 4228128799) (lf 981879282807144492) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 7453232278088559411208) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789605) (lf 936836689732173856) (lf 15369789605) (lf 15369789605)) (lf 3318163))) (node (node (node (lf 1630343) (lf 119858848161882) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 981901279079645268) (lf 97318121808009) (lf 97318121808009)) (node (lf 936861435992506508) (lf 8781442889593360089100) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735759) (lf 891817186132803646) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436088337) (lf 1035926880811532316) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 8486529196882861523002) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 7010456384819777716246) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3187075)) (node (node (lf 14563942549) (lf 1080976072030158924) (lf 14563942549) (lf 14563942549)) (node (lf 855786745484361882) (lf 8486511197877514797142) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701911) (lf 7453277323980437848090) (lf 69825498701911) (lf 69825498701911)) (lf 3309867)) (node (node (lf 15100813457) (lf 8634031084182186917932) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172895966150788) (lf 7969876220142187741192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 7674755351953225105444) (lf 16577781959) (lf 16577781959)) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 95119098552483) (lf 9371999926323713490988) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466157489704943750) (lf 7305577262904345001996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 7969786166841337839658) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 126456052113510) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1026943872423198816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714439) (lf 7969669061156398088212) (lf 16040714439) (lf 16040714439)) (node (lf 16175194321) (lf 7969930299621600002122) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161191059) (lf 981879288041783340) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026295952) (lf 1053962166686400584) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215052822) (lf 7010555464011580047382) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162383)) (node (node (lf 120409073885339) (lf 918833291573428268) (lf 120409073885339) (lf 120409073885339)) (node (lf 139650796044462) (lf 9372026976508780085344) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401457315872) (lf 8781415878990712094752) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457353))) (node (node (node (lf 872488965) (lf 131952670539787) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 954865387664212026) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 58829979639883) (lf 6272586616372495335436) (lf 58829979639883) (lf 58829979639883)) (node (lf 876621) (lf 7453340386469849055280) (lf 876621) (lf 876621))) (node (node (lf 385041) (lf 1008922874092453972) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 954865387798429754) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 7453232284685629177876) (lf 132506252353743) (lf 132506252353743)) (lf 135255098540210)) (node (node (lf 117110136283283) (lf 126455918166118) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148056213) (lf 8412697194487219961932) (lf 12148056213) (lf 12148056213)) (node (lf 48934106603593) (lf 8781532967083465801750) (lf 48934106603593) (lf 48934106603593)) (lf 3326231)) (node (node (lf 88521223397525) (lf 1053942379906416684) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 7010438362724686807048) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 882793494203629600) (lf 15772475619) (lf 15772475619)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 12215287947) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 131953475846216) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 7453223273088327909388) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 8781560002974881234992) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695879) (lf 7822194192156302082076) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 1035945574254035030) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 7305793440084505690132) (lf 14295916739) (lf 14295916739)) (lf 2089087)) (node (node (lf 12282159251) (lf 116559507521608) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 8486511196778003169364) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909840411) (lf 7305631313796454940698) (lf 52232909840411) (lf 52232909840411)) (lf 3227941)) (node (node (lf 6375596059) (lf 1080958476085690412) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 7453277314084833198088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 7453232293481722200100) (lf 1892455) (lf 1892455)) (lf 3440993))) (node (node (node (lf 9740205138888510980100) (lf 123157383045216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792726454291169416) (lf 1053958873117704276) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 7305793435686459179020) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 7969930293024530235454) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456909) (lf 1026920781068402716) (lf 11879456909) (lf 11879456909)) (node (lf 3288719405) (lf 1026932871938015304) (lf 3288719405) (lf 3288719405)) (node (lf 119311307415701) (lf 6493974572352735019030) (lf 119311307415701) (lf 119311307415701)) (lf 3260675)) (node (node (lf 972865490509791368) (lf 1008922876038611028) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1482925) (lf 8855464093750886432854) (lf 1482925) (lf 1482925)) (node (lf 52232909938767) (lf 7453340374375221149722) (lf 52232909938767) (lf 52232909938767)) (lf 3359035)) (node (node (lf 2885984291) (lf 8486466138791496826924) (lf 2885984291) (lf 2885984291)) (node (lf 56629748359235) (lf 7674755336560062316552) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526567) (lf 8781623046772594769956) (lf 131407143526567) (lf 131407143526567)) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 98966516588572) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 112162401321036) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852103) (lf 666609716973174796) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 7453376411968333201450) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112709673787525) (lf 1053944576715079738) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913991695749628042) (lf 1144037462735044704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192783) (lf 7231817312605183361044) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124760752) (lf 972891875030270032) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12013756563) (lf 1053936882079842348) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 1080989262411497544) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 7674638250666331865110) (lf 119311441649815) (lf 119311441649815)) (lf 3293455)) (node (node (lf 981886983818403978) (lf 1008905284121002028) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228259873) (lf 9371999957110039068772) (lf 4228259873) (lf 4228259873)) (node (lf 15101264080) (lf 7969786161343779700768) (lf 15101264080) (lf 15101264080)) (lf 3260747))) (node (node (node (lf 1409392645) (lf 98967590363180) (lf 1409392645) (lf 1409392645)) (node (lf 1324083581831888902) (lf 1035930180957028410) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 99740291233317385788735498) (lf 7453178237092054122508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 925741) (lf 7453367408067613327408) (lf 925741) (lf 925741))) (node (node (lf 385031) (lf 1080989264223535204) (lf 385031) (lf 385031)) (node (lf 11879686309) (lf 112162400469064) (lf 11879686309) (lf 11879686309)) (node (lf 132506252353681) (lf 7453250299084138692628) (lf 132506252353681) (lf 132506252353681)) (lf 974935)) (node (node (lf 12147925125) (lf 102266796572730) (lf 12147925125) (lf 12147925125)) (node (lf 100617327796375) (lf 9371972922318135263308) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 8781541974282720559126) (lf 5973401673) (lf 5973401673)) (lf 3277083)) (node (node (lf 10537361557) (lf 7822257251347178405932) (lf 10537361557) (lf 10537361557)) (node (lf 14161633475) (lf 6493947543058389352456) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 7969885240535582031904) (lf 15772442787) (lf 15772442787)) (lf 3277145))) (node (node (node (lf 1105927) (lf 12080734280) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447494) (lf 981896881033134156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5167996941) (lf 7453250294686092181516) (lf 5167996941) (lf 5167996941)) (node (lf 110621361578709332567638062) (lf 8781623053369664536624) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1140957193) (lf 100067639001116) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 1080989267109216356) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 7969885233938512265236) (lf 14430134419) (lf 14430134419)) (lf 1720444884563509310)) (node (node (lf 963870385950048390) (lf 125355600674888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814563866) (lf 8855473099850629562452) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14698561738) (lf 7453223280784909303834) (lf 14698561738) (lf 14698561738)) (lf 3227943)) (node (node (lf 1318945) (lf 8633995055385167888428) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 7305766411889671651336) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 7453277329477995986980) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359079))) (node (node (node (lf 11342520453) (lf 128654940913671) (lf 11342520453) (lf 11342520453)) (node (lf 90067113590792198824411146) (lf 1008923976355545174) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 7674737324360576057356) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 7969885260326791331908) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940553) (lf 8265105201110486532124) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 1008922871206674504) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112082825364) (lf 7453205264187376533526) (lf 117112082825364) (lf 117112082825364)) (lf 3482023)) (node (node (lf 118757994430600) (lf 1026938374059753558) (lf 118757994430600) (lf 118757994430600)) (node (lf 1564735) (lf 9371981935014948159574) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 7453376403172240179226) (lf 69825364451359) (lf 69825364451359)) (lf 3350935)) (node (node (lf 11476967587) (lf 8412697176895033917484) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 7969930263337716285448) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 7453367402570055188518) (lf 131407143297191) (lf 131407143297191)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p31962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32da806c39f1b29402e1cf8d589f5f07540328faea013008401784109f0302240468287050607dc1508f811bad3f0e2bc85771f860e2220bc06f082d401e39f8286a00b136c2b24fa78cce1ba239fcfa70e7d400e0748762a003074c3b14adb8736384a56cc39b073a367255ccad90ac62b6c1c28ab906de1acc3174ad98ac62b624f9c56f13e51e8e3bf87a29fff202439c4ffd892211c27fdc10b02993fe601783ee810701a40414ed3809a3b4a7fbc15702453ae60fe82348ed31da4143471d81223ae2123c065048d031e38e80c69f7b01947de4ff5820a3fce24780da8eb71d6c04e4ff184ea020a394c7eb0e513fbe34884ac9fdb1e243814feb9e921e2a7f4c3ad1f993d6e7ad80c69fcf0b4c7984fe5820a1e323cdc80b0f351e3604882df01b5114e049845286170c2c06d471b8db2162238bc0c70e2e1c6c40487f90e061e3403a80070801115604984549d9b3b342584fe380da0b8406d4fe183aa021c7efc10f02a93f76143800f03193f6e3248b269fb300dc04e4fd78b16161a7e9c47900c20eb47e94fd580c23f4e210840280ef01dc0634fd18f4a12b279ccf39018d01de38d8f8300ed3e6e030803b03ee3e6c14347218e42031a7e7c061029d3f3630e843e9d97164476546f580c21bd27e5c61d123d3cce38b80c684833ccc1204fc39f86031a3fac80d0fea1aa27e4c385127d3f1e34e83169f8b018401d80729e871644258476380c23da43e78763047e003c0028f429ed3018438587351ed13d6e7ad82449f871c743bec7eb0ef93f0634e83129f7f0a841874fbd821e074c0448359031a3ebc7af873c9f771f3c3b747878ff21e1a3c9c77f0f253ee634c83168eb71d6c0634fb780a60aec7dac1ff04611c6638c80c69d97031c2588ecb0e2d3ece0fe82309f633e0c3894faf821e053213fc35904fd3eb626885690ab53ca60368f289f570b8c1cb4fa9811209fa3bcc80d0ef11d3e7af874e9f4f1fac3b64fa585da0e5a7d1c0991f431dbc3e787149f3f03dc160830e9f3b023407b82c11f011bee37d87aa9f371dbc00a87cf0df13e66170825a8e031c043da4f2985c23ca27cbc8130f8b20343e24f959ebe1daa3ffc8010ffd1c7e38f80c68f5f20343d74f93849e0d2a7c8c25306953e3e25c869e9f1b1b0c2b786de9e5b03d4796480f9022203c7884f8b8922036a37ec0f30df93d161408769818e3d143b44f8990121d9a7c3c1f90bb2091a7c2c7f90ebd3e0e3fc87069ebb01947c1415580c6031c7ae81548eef20443bb47738ed21dcc17f4f83807201ca388c80b0e211dc63b882fe9f03014c0544f73811201940fc8f7305021d747bfc80b0ed13d6e7ad875e9eab01947b9475b8e2e202438746fd811a012405446fb818e1bf439046ef8eb61d8c37786fb0e061e447aa4f7d8e36031a37ac0c70e2e1c6c37786f50e061e347aacf5500ed3dee1d38f79818e100c38d8f778ff21e327bac7630f9e1e427b9c1f904813dc61d6850f08113dbe0878f589edb018c0748f6b818e1c5c38d86ef0dea1c0c3988f6980e6000c0a64f67809a3b423b9c80b0ee53d960498f63891a036a7b0cf5d018d3d667ac80c69ebf1fe43984f5d8e623d6e3fc871a9eb31c747abcedd02991dd637d87749eab001c2014f538ca6268a796c08d03863cb2396c8090e593d46031803b01ce3cbe03980c71e5e1c0a7a7c7eb0e7d3cfe79f875a9e9b074c0a64f4b90121d6a7a4c80b0e751e2640487889e8f031c39d8f4590161c6279ccf390e3d067e047819e8e671ccc3f587609e8705340398f418e5a3cfe40487028e4b202c392423b812208ea79ec1f71e7701141074f39847e3cde37d87629e6b0bb41a74f338ec6031c37d871e84770ba414d42338466007411d4f3183f208fa3b8c0c70ee23cbe40487169e5b01440544f2b80da0bb4794c1fd04b51fc603682ed03fa097237fc6ff0fe13c9e35d86dd1e4b3ac436a4f23803e00c41184f21809e3b0a78fc49b08d9068e04781a29e3b19b43724f1b8a8e12947764f198406081435b47018e02201278bc15b069d3c5635e86d49e2706140d74f118d761b7a787c44908e13c3608181f09e171b141fd85109e13165c26687d70f6213b2783c4d30a9a04f427d4f05897a1a7a781c7470f6320043d84f018f5a1f0e40887c29dff1f0c40887fa9dfb04041874efb8a221eb43dcc8110f713be635b8ef7805a00bc2e04ef584120bac14c4ef385d20a5a778c2e705313bbe224846c9ddb1b54264c5950ffe20043eb44c18982033c2644eeb8a6e3ba626684ea9dcf006c01783e89dcb07fc15c82969dc7024c24983b908a93b8603784110d9a103a76fc78f1dbb1fac39945ef882217942f786b681af034c06b80328a531b34294806f0926104276dc06f0926103a76cc11709c93b5e35586b10a551f1e40487c69dab032c0f84ed380d203f413780829da301a413980829d9f040418a4ecd8f123b2e40487a48a5f14bc35685289d9314ac29486cd1d8d3afe04983b31d7d3b1e2478ec580de0ec42084ec380d203fc0414ec180d2123c2084ebf88ca12342274ebd891e103a75dc22f043e00ca75cc2eb05353ade10082968fbb20343ee4eb58d6a1ab4129834e9d6717fc7544eb18ff63abe408880e9d5b04840ce4eab89ae13640194ea984020b9c1304ea78ad213442ac453b8a761284752c3fb0859) (ReplayFast.packedGroup 6 0x3f3c5e640159ed207e416582fb002a31345e382a505023eec38a903b189a405c81c8cae802b07e403282cb011240f45d682a50fc20a042eb876b1f763d7c38a904102c22ee40e9810f029e1c7c28183ff08ee2fc420b83a5076200540218beaa0832eb48109039176940f60b68167207e0a9481e503fa05230b281ec1f905960a047dd871520523254616803f0356026281cc03f01310bee7b482fb20722f1c81dc163206540e60b6903782c240c68148bb885f73da40fc873120622f1c079804905f61dcc1518ed11b191dce165877305010bee079808d05f601a40fc8065059602243f082810c9f193c7dd871f206b075c6e4464f88ee193c06d82f11b9540ce8148cfea063409c5da8fcf1ee62f32817c1c50151409e813902d8542071437e502b992a40a67ab87331e99409e7b481f905964096140876b1f0a08fa811c1671929407e0798082a03b043c0e587131ebe053280cc355072540561d883eaa02703e4808c46b015940360fb803b1fc13da67b4900c9f4301040fb80991f420a02806c3a11b1d3ade56c8eb708d93fd615081a50df93da67b48c5b054a3fd462d8cb7201700fc07190078356026438987271ff704340954ff598b6038c15282cb02da2f3c01b80730e0a1c2c3888775013a18f417f43b5876e0ed435b4fe980d2059c685806303a63d3476e80c708ee036c1788e090916381a7b4cf69196e3f3c7f44f6985963cb40b682a1179e05840748d0b03a63da47a68fbb1dba0a04384800500e53fc60398f411e993fa67b98dd69fcf03a4165803b054607dc7f0c2810ed63f667c180729fab1b243714fcf85960a8c7e6c0451f8707dc140820f0eae1daa3b7c2ad0edd3e6e0d583509f33040c2614f879f0a3d5a7bacddb1ee7014c0e2901886a30434799434986921abc1a84f719eea100a7aec1dd1f851dbe16a876e8eb702143ad424180ca09027adc0651eb517be03785ee9ea302247cd46ef80ce1bba7a1c1cd1ea114a6294852a9e670b54803427f811209fa408c47d1e8520360458fcc9017022c7f4471b89161c6a404c2d91fc120060338f868ff3120c7b847f7839a3fea3f9c06f1fe11fbe0378ff48fdb07347e747eb88f63f523f2c0851fb11f861698f7280e70184039407980c201e203ac06100e901ee030807a831b021c0c6423f80ca08fa04ec08501390a16044828485030224140418f810e063a0c9c0870325101603384048807019c2014099810a026221dc08b0875100603384008813019c204440780ce101a0c8c0870321090e0328242848b0194122414f80c6053a0a8c06302a1054e0318152829b018c0a64439811610e221ec08b0879026e042809a850f0224143443f811610fa141c08905051eee40087ba8e8b20343a246f38ff21bca3abc7f90ead1c9e3fc87268fb7202479946ed90121bb23ccc8090fc91e0e40487988f031e0c3c047498f061d223ecc7db0fb11ef63ed87bc8f6b1f6c3da47df8fe61f823cbc7f30f2d1f4640887de8eff1dfc3f747cf8efe1f423e0c77f0f811eae3bf87aa8f9b1f3c3f647598f9e1d623dfc7eb0f991d563f587be8ea31fac3a846f190161bc237cc80b0ea91aa63fb86a8802b1be400a46f78dee0052379c6f300291bc637880148ddb1bb400a4f5780ca3f9a7a6c10f00c63d3277ac1cb20393bce0368f989de3024477a4ee581223bc276dc0911de53af60488ee49d6f016c7684eb380de3af2227c093089d02c604680b0815b02340564ead80da3aca12dc06d04b51146049845084c301b4130425d80da097212fc06d04bd0a7e048829e852f024414b429981220a6214dc09105353aa60488eb6853b024414e441180de10420afc06b02bd02ae04680aa8153023405440af811a02ba71bc08f1d590676047819c8337023c0cd41a1811e0682209c06f082510560378414881f01bc2074adb87723b6a56cc0ff1ecd1d9e0368ea88ebf141c703473985e23e2a398c7310e7237f471b90111aee05846688e1903f2021c71b82cd02ce2f840748f5d0e0620243b382a705011ce63988ad90e721d7c56d900b1eae404c8064f57810e0b3c6fc8bcf1b1e316c1ac80e9035200dc1528f5695b72b6c0b082cf011240546518d61178230fc0fc82a505021c1e3b587f90e0e406a80ac08902c20b3c0ea8359203e07e480a8286a0432ed40d58baca03f022462d8cb7054a04340d582830e7e063239cc7390ebf35bc6fd8e13010e0d6416c81f90ebd4076043810d034e063239cc73915b53f762de80328e731ce47ee900b202707e404482cf06b21d7e143876b0ff21d7a39cc089059e2b64398873903f2058480987f90ed60a1c1ac8bc11946406c798cf3f1e611d7e3af8f3180ca3cc280dc0e91eb91ce607a8089059e2b643988bcf1ac2018407481d506b2058465b8039021a01cc38188090e721d9c0c681a51f01406607a808d058a02a256cc73102ce2b6280bd0170352069c60c5017989a06ac657476f81120d64143876f0f9e1c548038003013140563b587f920271d7c03282cf1e61401e04481d506b2401c0c64fdd873e363a7d1c5911c0d1cee04487510e9a1fac405876d0e763f727abcfa305051cc63988dfd1c6e35dc70c8f571a4d40461d08da89eaf043c0e982cd00ca3cc47ab87608e630e6c6b78dfb1c263474043835905b207e4143876b0ff21cc47d7500f82da)) (q (ReplayFast.packedGroup 6 0x1f0462d816702da342c65b8d1d016e33246b7c03f20ed34760d5810f05c603f468e82d71c1235bc6eb826f1f7135be01f82a920d934767d08cc99da6375a3e0c2e301fa05b465b87c1016e232c6eb893f84de3e7a465c045205a3f0a3e0cd6102ce342c08781d302e63814034808d01b611dc02488cb05ae382424884971c0e380c70085070b1a107c0a787370f261eac3e08401095615241d283a708ae139c1f48dfe9197358404680871fd11cc66fc8d61002a37f41ac873118b633246eb826f02da059c65b8349035624fc1ba88ca999307dc7cd900e8e6335846fe81d51bf20d6400a816702da342c65b810f029a1cc43978dd71e923e740d2818c98d332dc5ebc2c31e591cc60fb82d5021a01147998ff51f85005600a8d6f1c2637ec16987311da22f5c8148d1d1bbe36740738cc918d200dc7f04cc981ce0b4c71f80f91ca2418482d8cc902ca394a71fc08d01ce072c04382d300ca38fc72890651f9e01cc72b870320fe1f6a71fc0e70396021c169806520aa1c7c79b8f56822304440af4ddf9c2640a468e82d31bbe037405c80eb01be3944634808d1f9e395c71f8e4720f717643f08f550eca1dfc31f865c9c7f02347e78e571c2607e404382d300ca38fc2eb87e11eaa0a843ae87651e5a3dfc3bf8cc9050e198c086803906aa1b5c37883a51d66056c1ca4e3f891e3b1c20884151c7e0ef41dd851f0c62394c2148161199213f472ac4e91609377e0fc808705a6019472a8c69006e01cc38187051f121c443928281055205846ef8cc9021a06ac376812d01360e942738457079638fc825c05b07d1395603581f905a6019472a80f5011a021c0eb907b08ee122c825507b8e321f6c7bf8703050201cc15080391e5a33227e7c06b0e713b4600a907b1b3a37ec70981f91ade021c16980650e6240a468e8ed101ba03840778c691ca201240b18cc9021a069c7e78e47210201147e18e2b05421c8c05686ed08d60e9c71f4fcf9ade367466481a7021a384c043848f1f9e420656c8dde9f9f07e41698065008a38ac3918f4b0dda3d541d28f698bae1042768cdfb1ade40a468e8d9d0396021c169806502c605ac6648e53034e42046348fa11bbe3da47e78ed09ed305ac72980ff1ca2164c0f4874b1ed21f6a840c06905a6019404680f321021f6c3a581e90b1e3952840c47701b60bc472b907f891639523a6c1e901361c443a6507d809a020a83dc0151c2637ec6b7902902ce347283bc2a91f853f3e025804d1992377c0d58fa09ed311f472a4e2b808a04aa70fc3b507d9005600a8e1f07423652153c46b054d387e7b480151ad20b3470f80f101d2389c5e88fcf1e9a1cd479b823f03ea2b646ed4e1f9ed200546b48e1f1c5641dc62f50798762103a83bcbd1006e01cc3828711059a40046888161197e41d60d5901b8136191404c4e2b802a3da46b48e1f17a21cc480d81d71c5541ce1a2833d0d6d41c62d8862e9c3b021c032803500a2014c02a8073197e376c70e8705021a07d439286f90de204bc1e68212a03703d404682cd20023444035808700ca058465f901b0e061f6c23b80db05e238b4837c48b1c5541b604c812b0e4e1c4a70fc0151c3e317c6b4816702da344465f810f1e9a06ac01f906b8e5e1c940954fe78e66091270fc7311ed200546b482cd1c3e074c7e74e1f82da32fc086808d01f6021c032906b047e07d46ed8e1f1efa3d7c7f34e1f9c3e2b64713506b8ec23b747f3c14d1f9f059c68840159ed207e41668015054a409200ac3a1002a30fc6ac8fcf17823f9c8354fcf82da328c7e7906b9ee6357a3b9c0510ee541a674e848b1d353e861548fa08c1f1a34307506788c2026a7b4cd611ed237e2832c0f905a607e40328035007a38fc23580ad05420a043f0876b1efe175c7c187191d8e01ec1fc8e46a0c7164c0f450618072418282ad05508f601bc723506181d6417e1698fe19e6201ca70fcfe108f601bc70f505b8856416a82ec03107d5416e798807aa0b310ac03d474f8b1e141c0f4874f029d415e287814ea0ab11dc23f904b81b60bc472b4fd18fb63f427f0c47708fe036c1788e2c802b0e8400a472988fa2fea17dc2fb07251c1e39486f68c9f0ec420b42a7854202b200acf6903f20b2c00a80e90c9e0a9c3838c4c9b8f058481f4ce583f2413a153c64f002a03a47b481f905960a9c0b0903f0e0f0a9401b8fe0854f00547b49029054e07e416587e10502175c3b58f8319c9193e383801501d23da40fc82cb0e62412c8148cff0c9e03e46e281651b8e10ac829c07b20a31c0c827cf4b047d193e8148cff1fce3634029808d0c9e41361508773838e02a2327c06b01d207e403282cb01121f84140864f0ee51cfe0c6873f050d412e38380151ed207e41658caf20361c0c7c482a705011c1e00a87071ed141267c18074a08f125c76247079ee61c1a672d01b19ca05a464a4ce581d2406c03d904719ca10ac2118ce31d8e336a383cfe72052341c0b082a70e0d411e074901b00e600f466c470781d207e4165900d05021c1c65a50459f0e1daa821c39507261b2417dc2f10dc500567b4801501c60bec6268bad207b059c81f503b874e100a38ac16118310bee00a80f11ed20bec5e38dc50e2a2b646c6502785e2036a38ad0291f9e33fc0b18cae85f73da48138f7305f50ffe32f8bfc85f70bec81b8bb485f7) (ReplayFast.packedGroup 6 0x3e745e6804519ca3f0c39182a1025e02a4274805517d506461698191012a1cec6fd8dff1f420b8c7048d8d0396380a704c06904de01340b1813b0392036c46782bf062619a43164e0380d20b8c7014dff812a37fa6fdc73b05a637ec7d08e089c7f00640414e099da6381a09dc81d02760722703d0291a0d37ee0d490328e77059c17182d319ca1c3c39d8fa12052341c137816d061e325415090388e7706ac0b6902a8323064439d81911bf631340e5806905c637fc701ccff02c6072413a881c9c03199c3164dff82c6405a6fdcdfb1bfb072c81a4dfb80d20b8c6fcc08d19fd1cee81f808d0e7601a41718cfe9baf0b0c18a4cff81b611dc142473b8396074c67f419182ce064224ec375072d0a1616981f90112019479c419185a606440d29029185a070c7b98c951a0e04347158ce50e45064617182d302da06446168c951f3a1bf468382a11f99064616981f900ca074c81f80690112023437e80db054211dc7a2418d84f60b4c0fc808900ca00540c880fd01ee04040828bc117c22f1c5d6875f17ee0d640d4873b0e7e0a1c0c681e900063dfc3878719093a026a0c8c27b032235dc5e082851b1f0e746ac4c6980ca1fdc022810b20d50a1663482850edf1dbc02481c31946069416981f903b2042c0a6872f0e4a3dfc71582811abe0a8475b80ac98d32f3c142cc3f050a1dbe0b38cf0850b076414283fd82da328a142c2d303f20224032803f0216053439787351dba1bc479b80c7074a091c23b83fd0bae10446bf419184f607e400a8191050a316c634876f17c131a61698fa118d23b4c6f24c6983f23e6c7de8cb702c6332262dc09505a607e40d49017178e36a41ac82870ed63d7c7d7816319fd0a160fc876d050a2f847cd8fbd18d10a1614281671a390a160fc8f9b1f7a0a123b6c09505a607e40d5856b17c240841ac82870ed63d7c7d78161177115ae2b5816d19a115ae16981f906b20a1c3b58f5f1f5e0a160b3816d1929064613d82d303f20224032828518b61d7c6c78be1178e0d6439d828703d21db47bf8f4f0e3206442b58bfa9b1f363c639839d1899363e00a80491ac309d40414d1da052349a685c2e51f3d33261ce8cae996f0e7467f4c5b850a09ec0fc8c5b17c23ccc7de810d18d32ee40b08bb498b70a1413d8c6918e63ef462d4c69838a31a2395cf5f02ce1caa404c1f91e663ef40869022850b09ec142880919172f841ce8bc690130b4c0fc8809034a2f3a142c285034a09ec16981f9011201946348be1175a0d640ea808d050e1dac7bf8f5f0e323ebc23b8bb9191301ac06d4c6984f60b4c0fc8bcf18e60d64143876b1ebe3ebc62dc16718592f3e16981f90dfa2ae615090248e573d346934285834a09ec00a872b050a2eb41618750850b0b4c0fc8285101331cc80b8359050e1dac7af8faf02c630b2142c1a505091d7e0ea81cb1b511d460d286fd01522f1c02881a717691cae00a82e505a607e404480650e562f845fe8bfb06b2075424587688e57005417286e905a60224032816706920a146398c8b191230b41ac8ab909163d7440442858dfa0124180808284f737e413d828518b635845e7872b01be00dc3a887050e220ab404c475181be00dc039472b81be00dc0d481ab0e56363a398c0d909850f3615f830e850b005407b808d04f62f3c6b08df9050a363c07383cd0e4e37f41718731007600e46eb8cb7038e3e72398c0e70396018404380730e061c247c1872d0ea207a43988d0b021e0532398c06b01b611dc7be82d71c123f3c7d18e028e4f0634381807300060014799418d86b20b547ff8f89031a003c14343cd81ee06940d38cb700a20f2616180a8850b005407b827b179e37e46b08731079237f41718f731bae00ec1e680b701d60a1470143cd80e61c1439283cd03863fec65b43c9979e0f240e18cb7021a00e40c6873d0e4e04aa0c6c35903aa0632398c01501ee023413d8bcf1bf235840d28f9d1bae00ec1e48dfd05c607c42c583cd016e02d405c80eb1c061fbc2ce8e011c0e3814211850500f21c0c7c487c71c7e3e021e6c03b03ee018403983cd0e5732dc0b781611c0a1cc468543cd8e0a1be43928703010e0434376820f042604bc15083cd0e551cc608781d300e61c0c396875f029d0f265e78f9d1bae00ec07b82d506b23e043b58f8300f231a47c0876b0eae00ec0fb810d1f863d4410982a107921cae05480551bfd141e07e8049010509ee6b08df90e62363c13d8c5b002a141c664413b8052207441a813b20e208da283c0e1035207dc02082a901321c4c3ab820e84f700546b08df90e62363c1ce8dfd039624fc6eb81f704f602dc0778e031c0e1cac0b181711a1638140878507029e1cbc7bf828105421d3e0e386fc8e5724fc6eb82e301fa32dc02282859f860a8434e831484f724fc6eb81cb050a347413d8cb702c605c46858e05021e1d3c703427b83ee04340228e2b0e461cac7ff87591dea09ec107493f85c624fa68ec08d05c603f40348e13196e058c6858dfb1a39384e02282ab1f850a1604682e3039603f40348087034a069c37e8f9d196e0a846eb816302e207dc6858e051c260314703810f0396141c2c7814f0e5e1cdc7bf87cf050a38fe0c285829c27018c1408f7f0e3237ee23b80da9bbf1a243438d9d8b6e18ba68ec1cb0f83021c0318f6e8e6300546fc8d610e62))) (q (q (ReplayFast.packedGroup 6 0x357a119c56b046630fc070816d1ab115ae05a8ca3046630fc0708d5909d33d5c3b08edd02ce33c4085814c846703746c7876f179d060e096827b002a060c119856b09d22eb40709037178d13a60b6816309d11bb626984f88ad708cc1a88051011a0b8c06e9029177205845e380ef17ee3f3c3f78bfd17e20ffe2ec904d0fc10d46161874e84670b8c0fc80b5016e08cc1a88bb520422eb408680e50e7e2fdc1aa83970dae3e1c1ff435185c602dc06e8351202e1cac2748e090ad603847098c568ad731346b78d8c89d340fc070903286a3059c05b903f205232546b78ed31a0d08ce17180b9016e03740468233176a0d445e380ef17ee40a45dc8fcf0fde2ff483d8bf087ff02e405b80dd0ed61f9c14082a1062a1a3434d83fe86a33dcc5e68ce520521c8c5dc84e902750b0602482e3015a12d418a4233809203746b04183858208cc0c1827b19160d4481481631a4d0d467de8163196d0b060c1827b025a02dc0b68161058108ce0c1812504f604b405b823318b60d440f18c4c86a309ec0968183016e037409282330ea20a840fc9024846715ac5f5418384f607e409680b3016e037400a823306a2060c3b6880919a236a408680ef1ce23b4c6f2804903f201940228fc31c560a8439180ad1e961bb42358f55074a398c2eb8ec1074e39a2404c1f91e660434664476d8e5604347998c7301c236a2395ccaf01c230620c1c27b03f2005409680b704660d44395816703051d7e0fc87728307060c68e472b83f22024395876b205a0a021a8cbe106a22ed20c1c1f91f7a060a160c1f917c22ee41ac8faf1f2a0a1a119c1a517d60b043b682331f3a40f2160c1f90ee60b02119cbeb034a1db411981670ebd2fae0fc8be10ee70d6482282868ebf381c818903f008a1bf4394c2a11f850b0666881a71b5108ce2b58bb4825b09ec00a812d04661ca43af82c118be00dc03987050e22406a1e4c66f0dc50b061608cbf038e0f223afc2c1197e35a40d283c918be00dc0d480731b2a1c0c39681610ee50f266b480f71c3a0f22160cd69007201cc38287110ebe0b0480d8c5e858335a401c80730e0a1c943af813b1bb61c0c3968f4d1a223e0c171808700ca023407b8f9d05823dcc6448d9508ee072c7be82db062a12743378e2c8ebf00e403987050df206940d58c5f01ee38747ce80a91bb60a8439dc1f5041d1ca6119812d1ad209ec00a8e1905b24004688872905b20f346ed803900e61c14388873b007201cc3828725021a3e740d2812a8e5332fc3948c5f006e01cc3828711203606a40b08d948e530b641e68ddb05823cb4394473ba0ea317a1e6c1f520a23f12119c12d002a08cc1718bd101fa35a41e68c5f04ea0c3c39d875e8ee73d34688475f86f60ddc464473b835606a465f816d1b29141e24b8410879b0f342838bd0879b09d45e84233825a386400a8bd101fa35a413d82330e76376c13783cc8e770b640fa823f0ec23b747d78d11073a059c6ca4233825a386413d80151ad20b9471682331bb60fe4394c39d1b290fe61378167069218b44a642ad9da6376a119c1d505b2021c03281f5047e3cdc837871e82770434715412d84f6005409d812d04660fe41568c3e8e2b04147e342ad806e0b4c0fc80730e063e24156828087f308cc39d87031f8a01cc6af80391f3a071c65142338466075c0e58dc90e2a08cc0eb83f91bfa3dcc6f944e79ee637ba1fcc2d31e623f12119c4e703f20b4c1fc828105423cc40398729007a00dc01c8c79183209c42e9833704651c561698ce50e0601cc01b80390e2a40fa394cfc500e600dc62b44e797d6139a393c2e30725139e7e280f705c61c9c7cf808d09cd1c9e13880f7011a0b8c273ce0700d633fa1e5cf731c0d04b609d812d04f60f2c3b98c3e879735dc6c782d303f23d5c3ae8f371efe1c2c1408073054200e47968ca2831b1b24373412d827609ec169808900ca005409680f7020204143af818d18e639c401b80730e061f6c23e8e74831b1d7c16981f906b20fe414341878e1a1eac2584183985a3e6c64a412d827609ec16981f90112019400a87290e4e07543af818d18e600dc03987030e0a3e243888725050e0a040c181870552058404d86ed1bca334422b83a5025a139c1e5904b1cc506360ea875f05a607e40c68f2d19a2043401c80730e061c147c48725050e060c7158f731bc91c9e13d813b05a607e439383f9050e0d646398773806e417a1fcc2d3011201943b58f7f1f063e1438c807300f63d5423b803d006e0fe42eb8c791d8a31f2393c01504f604ec1698727031a2fe43b98cd097f300e482f4beb8e061cee7a58f568e4f0b4c0fc808900ca0d643938287034a1dac7bf8f9d1f063e1438c8fc500e601ec7aa8477007a0fe42eb8de91d8a37aa394c2d303f21cec69383590e4e0a1c0d2876b1f063f140398d07006e1ca239dc2d320011ca67ce8c2c831b0a84160900d1bc904ee13d8015031a04ec5e080fd05c60b4c0fc827515720c3a0c8c6790dc504ee09d80fd020204145e38bf703961ca4142413b83221cec5e381cb05a640a45dc806b05c62fac5d681a91f4233fc5e6801904e204ea5f5c1cb1bf11cee0c882d320522ee4274806b0e762eb47d08bcd05c633943878271061e0a840b090408e770b8c04680db08ee0a140eb8bfa89d30b4c0d2816102d22ed48108bf9021a) (ReplayFast.packedGroup 6 0x2b2350c6a10d4a14426fec15b09a614aa6fdc20704121ada6fcc7c50faa165a6f9c08905961c7a6f7c1fd04ce09726f5c1c1057a02c26f4c485075a17642044de58bb2101a6edccd908a9375e04584830fb5372e16c81dd1ef937262c685869b8f371c2c685931b6d371e74485911b6937161b6819a9b771b0436e4db18202036a6d4c4970829365634e848f0989363e16f82b31b1b07fc14b480f901e1fea6bdc06b1af5361622d8459182913a627484009afb3e5c2ad4d7b80de14ba6bbc4970dc535be08180f5183535a623d842109d2101a2fac3bd0dc617d42084d618bfe098204ccfb10131357e075847902a9356604882e901b534e63158ee29a5b016c0194d278b72347636786b69a230b2c0fb82a30501342e06c80cf1a0f097400e808299ff04640af43f189260fc267ac1cd1ec2054a678c36d19df0ba41c9431986da3b6a188c319019a0c42673ceb10dbd339626285a299b7133429a84ec902b133429a8f8d09da1ec440a4cd989b61582668c113033533263a287d4997f135427c4cb785d63af21f8c3b908210f9e1f3801f07e132d607c80ac995f015423483b307d1328e2b68596992b135427d4c8b889209ea643c4d509fd0d7e1c2835e990b1a5c3144c7d844e0ce263cc15b18e71b442984c69863e2fda62dc6d10699315e26984fc989b134c27d4c3f863e0ce25fec4490ac92fee1ef85d497f312e42d34bf78da2056c1a64bf18f621dea5f5c5b10c512f86224855e97af1f542ca4bd18fae2f3e3ff86d4979b1aec36a4bc785d20e5a0a2c14509fd2f062da85b300652ee62238032976b13542af4bad8d5a157a55cc303061524fe25f85a2919719c406d480985e21a123f3c1e703611dce24a86848edf133c2ae476d80ca1e447bb8f371efa002c123476b811612143ed4769811a03d406d46a98bba1f7c354475f80aa02aa1c4c3590711114e22984550ea30ecc23a474f8ea2074c3a747518ea233bc0ed8d7a8ea307640ea81dd19e91d3e0eb81d51a591cfe388878a8e57018c28787f91dbe053a392c03f00c6038439287f70e531cb43874725835a0262391c5b70c5117ee01e841d0ad7100c274cfed00e9139e2738e4b085238f2273c41d0846390a24ec04901550ffe172869b07fb124434243f98232066a1e5c6c90dc90d461388fc0855b1a6418a42a781fa013c6b0427b89b6157a0dbc113036e066a137c0e50086118404e420f8336067c090855e8307021c03282d903aa3ce209dc5bf1fb904be2fa85fb0d6d04b636586e280e30ef41dd86b6808b022416a83590ed1005600a827b025a037405b8071008a2f4407380eb01be36547138c5f17ae35a47ba812f05c61a746eb412f83ea32fc01c810d1c3204ec688823f0eba3cdc392870b025e01e42a281691c5104ee7d78733047d0116038812d016e09ec00a80451b2a04ec070835118bd04ee6ca8d69197e3b4c0d3826e816b07d411f404582da09ec0968071008a317c6b480b7002a32fc0d5813b055901160b6801504f604b40388d69016e32fc0c1893f1bb601140e281f502ce1bf468882a1016a3d320c1ce19197e060c0d2820f04df376c09dc1f5027608fc7a58722841f09bc68583f88307059c7ce86fd1a22376c1508faf03ea011405ac20f01671d6439a4071825a02d405b80dd04f600540c180e701be01c46ac8c3f01662f5c65140b3807207e40598cf11eae1d7479b8f7f0e160a0403c82a1038a02a40b480551b0e10a46be40b382163d5c399814c80e304b40c180df01d6039c05b80dd04f600540388c4d190a371c05942338f7e161a059cc190ebe31cc01c8ce50e0601e481f82e302d2321c21484230d3a31e463e83151d8e0a842eb87e080e304b40c180eb01ce037413d8015011a01c402880b305c62f5c6e290331f9e1fbc6e583ff1b7502ce038812d0306039c13d81f9016e02cc3b98da8816707e455c8f2c80e304b40c1827b002a08cc171808d01d6039c0fc80b3016e03740328071195e3714086803920663f3c3f78dcb1b7617647aa87e10eba0a8437883a71b620154808407185c6023407581f9016a02dc06e8ce50e061c8c3a982a7021a00e403c83fd0fde01c427381a5093a1cfc1e583551f9e0e4c1a286e289cf3e746f58e0702d2108c6f84071816e339401c810d0e4601c427381a51c55139e171808d016e03740f8859d02f632242598729015d0ff608684e702763f0c0d2812f04260a841e880a900aa3a0a153c2e3011a338c7b987ef205232d466d8c9500763f3c03c8ce7083a176466c87e100aa0a9a1fbc3b507d108ce096818301d6039c13d81f9016602dc03282331b5232bc6e28359021a00e4143876b1f063e1437983a500f23d541fb85d7058236ea119c12d030603ac05980b701ba09ec00a823307fa13a401c875f0e56014c02a8de51f860a840e280af0ad612e40f8472b816e03740e28f9d01521ca46f2456b9cc60c540b482e51ce6140431684291ca913a60fc877319a10ff6815810d007234740fc806506b20a1c3b58f831ebe3e1437980791f5e3d541d283f70bae34e4160c48f082108ce0fc87731ce1060e09680b504f600540c18bc1046630fc0708d5909d20ff2119c351046635dc05b8ca30ad635640778d85046635dc49f8d5f1946011404682e3016e03747e182a10dfa0b040d28c8918d233c22b5c93f1196)) (q (ReplayFast.packedGroup 6 0x13ac28884190b294306019832f217f137c35b4f01899e1dbc78084ea96df15e45b750bd89be057463950bb80b60fb2820c3d1208142e60788fd08fa71f0c3e950b7892a1a7a85ac54309e10446088817ca1670ad434f50b187f6176a857cbcd0daa1afc54450ad87a23baa855c7b5100a2f32854c40f0c05144e0a58512a14f1ed44028f14a14b0f8c851c22d0ba936ee3268dba99eb018c67a50a180d601a40ba509f83ce06ba664c1e70b3633240d7509d84020b9c14f509b819a0a7c016819a8d0f0bac34350998ffe2f3284bd095154618cc55250958c7618d45574faf81d63eba3d0c4850f4117d628e85f4808b07540225089883a42223a6c0e10e993f860758fe09b9701946e54dc988fa37226b4c0eb1ad137f62a68dfc8e57076c395438985aa0e22801c2cd200530e635f8c38807300e4039502d808240b2378c0650de13e060eb8f808e7700ec39d4de589123792833c0e520cd36560828d949b630b8c6d84351820a0d42840c1d9029909fe16a827e902303bc408480d890a2032405c48110151c6e0ee871a90030b5c40047f980ce1fe2794c2651e51416e02d9080856f03dc15b5037807e40da6b0c2ef1ac11fde03187f68fe703f43f947e581be1f9280fc5e720b53af61748ebc909b191442640498092407a778c6231de13aa61738ea8a127182420850918bb215aa847c1970ac542360cb907ea1170c9c1a5425f85c2097a38bc71700020034274502f81ea40ba844c3a7007a01e438187891e96100c06282449fb7091479f80729f671ad41a74f29809a3eca131c2631e510446088817e9c2703e405746ef892a0bac31286848ad715ac3774c4180ae05225b1c9ef0c7e2d8a61cc539099a1452592cc391af12c8e6208e131ab9026604c8fdb16490266326864b164500de01b8098a10f0314061823f210b1ccc0a9449d83ea0b6411f40f381e61272841c8d511b20f5446b508184e20acc2e981ff046941fe26a8560a0f71adc1da90778b7600ca792c6bb1e4a1b6a83ac5eb0a0d3b961008ee4a0df0b647ad409981be0264039506d81ce01ca835c397025a0e4a832c5bd088e18a2830c03901d201ca82fc09300d60d1c19f8f190d6e0f04019468383fa0982340c68101b21a0a82dc6ab0d6209ac78c82e104b9415e0fa823f04261be43ae42b7856e415602a80a89f6317647d850518e261d5c108504d899e13aa3a6c03f0e99412e0fa8fcca0931d741234ebd86c63af2822cfa91f7637ca820c7af09d540fe43483fb10f540f627286b6988306b40d38c40a073076c82b5037835a40da378c08903f21bc281bc0e1013540d63688352a06700840dd836503351d360d6874c97931ac427f4bc589a613fa5e1cbc3179210645e2503181aa032c15a8314a05b0abc04e502b8b061f3c39b44af8df612ba814c7010da9409638084eaa04703a416687db02aa1c0c0018072a04307e41204f5585a63d521e6c2db079937f63688dfca03700442044fe98d963fa280bcdaf084236ca808c7fd0f5e13c2807c78f1eee3b747be8009029d403635886ab0a59400630a86130b5e17527ffc2d90ec53fee01b8f2e9ff300342044c3d987a355c0d58c4a987b06b40d38c3c9fbf1cb40a64bbd8d761b6a5d9c4490c512ec61c28f109753074c7ef4ba7974e2ecc5d281a917612e9e5d38ba903562ef25d3c1ad034e2e9a2b5c013000a15aa7fac4cd1e1517ee1d385fa9fdb091c399814e9fd301b4035838d064e0d4a11bc23706ee08d27f0c7090f1e10842008fdd800e01d27e6c2cd04811bbe37782469f8f1ac435a820a9f870a7c1b982989f830e9c20d84009f7b07d47d8c2db048d3ebe2558fa3a0921ea23c3c7870f393e862f98dee9f3f11a47cec3b3089d3e6e08681ab031d3e5e36586e49f2b3c6412d47a1887619743e687a09f0f0dd40544f818aae064a7bac1d3021e053a7b7c06303b61c7a7b0c4dd1ebb0f0435b4f5185a6091a7a6c05907d53ce60ec814e96872d0c3228a1488a7114c2384f3380da097401480da9e6319b478ec6c70dc53c0e2698ef58da21ada768c15b0da2136c2af83f10a613b0626a859d0ac206dc64a4cb78b6241c465b86289d6f11242394eb18b620a243154e838da2149a73ac56d0ab113be0da8f0309dd39c600d8ff89cd3154464a4d9d812602446ce4e638a8e3c5272bc7ad1cab1ee42894e518d8e3c72617ce51185e11646144e5188b611746994e4781260244838808d0056006472348ad8c8a22b2723c3ed08e5213604980910c8218dc4249071109938b62a58c4c994f024c04684b908e1310e13e8c429937024c04785629887024464d8c43035206ac6534c43993602340488c0f034e310a456c093012218e432188ac9c33133c2764d538126023c26a85649a9f134c2a684fa8bc7178c35b4c9b811a02440478c371a9e06b464d4cd38b5e1ada457c093012218cc31e863b115b22bc83888ac9187153c2d0484b918618e44254c478126024470048999132231431f884c913318cc31c884e912b226444a4c3999a606ac63a48999c3232a40d58c46912b30e46a94841912a21041bb8856912b024c04886390c86225444c4e2b898e11c244ad07111293876049808d08e13276333869e987332740d68c389c33069c0d48c129c2706ac6284e0985ce080412e4e079e820532701c2e103fa098c12e4dff80aa) (ReplayFast.packedGroup 6 0x2f1c1a54b498942166a5a3cb47169145b67518e5d1d363a4c7058c011d3e12142ec80e922d9461e36884df06561ada8c2c4d10af23c2a8c1c15b224614bc26e8410a3030e1451d517f82b60d228bec6b5069545ee63c85529c772b8c36a4dad89463a925aac39b073a367a5a4cb490af22d526d0cda107360e846d64da19c760e746d0471780ce1c5a08ac115022e1ada8bcc119069145de195834a808b07e40225175870a36ea2a0c4a10a8145ce0359171872e0d225a7c6bd16fd15061e785411d0d2c3e2708450960b2c3c582853f169d45be35d86bf17012b9e35d8ae6a2db10842b5516b8762104a8b4c3fb0a29459e25d84b301b5459636686b720ef16e483b516394fe14fc527516187b213fa83dc6cd20f5457e353855aa2bb052c1a44e559caa1fea8adc219044a00ca8acc6d11e2d336e0928cdaa08b0b2c822515781e21a44168877093df190c31a89eea2ab1ee43fd5153818e1efc2c14d7d8d8613442bc8d7d0dbd283650686330c7218d45074b698ada15bc5b449f38ada27ca8a8c4410ac5453e24a8f5d08a93a1601884e498f701c420b445b879e3a1c742845b18f5453626e8ebaa29713748754f1f88663c7a8a4c4dd0d6d1ec63d8904ca19315bc86451478d7e40a47755113879e3baa383c6470dc504ae383812a965b2cb4322863713dd2cb6596863913b1442e8859112a28b133c2ad503582b640d289cc01d00620fa268ec5af1a392d8e5b186330c7227c2895c5b504361752764c1611d91430e8958543218544ae527854514e138ae567854515852bfe04680930192034c7154499814232bc235849901b52bf657f854315f92bfe8958b490a7e2bfa895c5390a8a2c2a892c4bd08e12b8e35d86bd15c5447e29e8a4aa23704f427f4a95a2362a542b48a88a23715bc2b68a7c865f0cb419780329abf022c6af51118b6a082a872d0e508e53e461d984509e130cb42da86b697af15a45eb8ea693bf277c31b86390c6627825cec6390c6626e25a1c6cf1f2128562b7853d1e4914d629a8f0893bf2d0c31e863f13bd283650a863f0c76283250acb9d0c862852887c1e70b2d24163208aa281cb0394887911a91b7241432188daa21f0dcc8874305860a09da887d12b134943862b690e0a20b1b3c2dd86b6a11b014407b80a896db1ac43568b6c81cb0dcc07291389ea712842ca4f4d864e3c0a5b6c2570c0520ee2bc8b6c836713547a640e5a222441431c883d07be181426a84ff024a13e4299908d0ac206041b989a311a226542d686bd1e2a0394401910f0fbe191c2ed912507f6266a072c639135220ec22b89a31ea63c543fe80e50e8a267c0d984b9223d039635d81e70ffa1fec40287451d5e1f643f3909f177a1b742cd803f01c9450e36686b6870f18d431c88d881cb11f42ba80e5070d3d3627c8c9507663d328a0c5510b3d44fe367907a899313245e6513b864e0dba874d0e90da944362a083d109d51b6e32986c10db5441e1299106a20b0dcc882483d907a0dcc886913b22370dcc88d513d81ea02a289dc83d06e644e6882910d8782443422a5137803a3bca89ac56f0db544ce35686e6907b20f41b9913321f628b2899c63921f62642898c8030fbe176a892c6c919b20d94373510f8dd21b8c35683650ac142c62d68653216120f641e8373133218e453b50c38a8e2922669c7d90f7a1ed436184cd0ade430a41ec83d06e60dd4468863911e120f61b9910f224a334c25c84410b46167c25c809303de05a4895883ca25f0c9c896c6cf069d44ae30591278c7224e241ec83d1322036c1c5834905de3f8c34f4cd386e644948978cd3224e18e454d512786e6334c0f38639145a0c9c302912c99a7267c2a181e713220c9c8938cd3225544be4d48639156144b654d91270a862aa41f88f15100a1f642cb856f150a136c7414cd389b63a0c3688cd307e144ae4cd91298ade42662cb90990fad449e2a984db1da21b44669512586e64472891c6d102b614aa890c4b90b45447e04a8474a23b441488dc9a50c862a8a88cc4b90b3d445e186830501b5441631a91049ea73d4c4d451058c72268259dd1051675445602980b0a21f0dcc887837322222cea7aec3bf1eb9444e5338645134944461b9910f06e6441631a9104a21f0f048868450878300c400f83c0a21b036406790b70c160c3a885c6390c6e265a884c49501b5441e367908a96772cec321864113bd2cee50686451675441631c863713b90f061e083b30baa182c118510387d21752880c0f90155398e3ff8e62a16f123485b50ff89c606642b050fd891a114287dc38d21f31b2c3734f098ade3c22587c5390a8a2c3a87bc3271a4d43d61dc849308a143ce73b8e6d0832399a878c2f10d3d43be34b86e2a1db14fc36a50eb8d921ada874c7fd0f8a3a9a873c69f06121842872c455091a11d2871c1351fed2f465e88596a1c315bc5b2414587c2051286fc5ab21612f5e3e28bd6a1bb17541118612a1b70f0422a50d9871a3e5a86bc6c70b5e180a867c49505d6433a86ac6c70c05434e35186d4a1a31b3c1a550cf853e00c422a45278a9e149a1c3c3870eb543363268f26a197040c2634f619ec2115274ac5791d294326360864d0db5431e2528a54a18b041418b4e9587f63a525a3c56d0ade2d1a325c64b0ca62aaa57ec53d0a8e2bf277fc4cf1cea150c77f8bcca187)))) (q (q (q (ReplayFast.packedGroup 6 0x21cc42986d10d96476c4344ce780da01ac42986cb0692339c44351e7891207d47b851e5886618a28f1c13d02e947860c28faca3bf0bd413b51dd8ac221b28edc56f110d47660a4817aa3af01b403588918d661aac1a7487390e622448eac0d500da01ac18f837106920d3c3658396a3a705d40a18552a3a3143c00151cf979217528e6c2eb1bf63f0a7f0c47b1fc10e260ea8388814f029c23950cf8c4a433a816c0e320593d660318f58855b0b94156500f80c6403a7b8c5d91ee23ec23f6c427007a01d2274c7610e1201cc002824680073f842108edd0fda004400184e89753021c5d4467f8d8e19fc37251cb80b20fa28e4c55109f5232e33788ca901f203c5e651c78c563aa430151c5811a024c23951c3811e024c2b251c1872e0d328dfc15d0a5546f68c589c2a377055c1a751b982b6448c35a8c5aa36f1ab435781228143182c05051b598b215925aacb551c720e846d551b38d661aac1a651b18496082a8d7c24f072d45261cb834a8bfb17f435b4fcb82b63f2a050c37b01410a062da8280969f0c9c8ac43c18da245220e0c6bf169d028630283790382028449291a507be11cc1e0911b07be11d435686b10d6a1354872869706ea18ac7049188a35b07b42a885a0838318141bc81c1125a151449441c18382469425c91ab83da168a8cdc49b0b45070649e80a1234a0dd40e0892d126624f48cd843308923bfc49851a98462469e0fe9158a34b2424322892aa3470c7c69350bf8cd6453434f507b8cd618aa6f0c4d320f537761ee84d709fd32d6332862a98c31b3485f4a038baa01645014c59812632d2501ca0322050aa662c8e1718da0aa46f04c5998b20a8c1578c6098b331641528ddc93570e144d551a1870a0d728cdcbeb0d2e11c28ccc0c901a20c3a77ac4db1de93ede06c8fb6a29b0b7c172862aa0cf0b7c14b501385c60c3a7dbc0cf061d3e7e02190669c8316c4715c6990c5532d61d9803295830ecc85b844e94070ecc2ea4281803a00c488141c78c3a0a02056c3bf089d02861bc8375015a028450181c70aa21402501c0ad0142280c2ea86b12235280e05680a1027a13fc35a8053124a464449e8933015a028404684ff0a021ab42698eab0a6607f41a5837f0d764662056c3750159081e7158547158106e672089c3229902b61bc80ad06f60124103853303da169c0bf81390371081e0508605127a081c2ea85b10381081e05681c506f6014c2d181b9897232d2056c0ad06f2430a056c3791f3e0dec0508049011a24948c8919b0b6217540298fa504623edc8c581fd0c5619a433580ad1406404a056c449015a12641a582070d5a06e28cfc15b22b2316c8cec2ed04b9466e302919a837306e42b0519b838224f28bdc2f10d15404e05680cf089d3e962d88beb0c5e07fc8c94f9f86f60284018801f0b6617541bc82309c830c7c77a4bd9889a2faa4c7c639131d2b0e5ec8e41083a39220e0c1c11272194c49b40a186ea0282560cac10a862b0a4b8c64512e1028630280a09bff1b3c8c586b69b43146c35b4ab5870a2ad20e0c92702630e1479340a183820a848098055014203dc056830f07be0f6c06a82e105c60de40e3902f0b460154024808d124a462c103817e81430de40e082a12026028402a917a814307041508f9f124a17340e082a100aa023405083df07ba37fc06580f50932462c7818933176a2a546d040a181423e9409849f38d161a7a098c1c10542028409883c5127a27cc57e8bcd0ffa1ebc49684eb099a24ba4f9c08d00aa01b48c58bf6826300c41ed825d019a37fa050c5d30b9a07041508055009202340508499015a0f6c4f9919123162f1c1058033232a0d14098817aa3331b543fd8eaf1f1a24ba8cac34f22db047435b49f38542015424c80ad07b602342a986d102b60d3c8c8918a893303341cb40a18ba617340e082a120260154024808d093227cc1ed80a1232a104c57e8933069246448c5834b0d5a46648b6820b02ae00ca8b6c29b05920bac8b6855f152946660468beb232f19a433580daa32b0234368919123160d2a4f9c1c1054201546ff83e9019a00c414b90710542442a24cd17f0aa5081e81a855283830dec02a820701ee02b4234830f05be41c417182e507b60f7c80985cd0ba60de40e0902f0b4612624e1c6d1217d12662348563127a2494499849913e62bf42a989c31d45464e317866b052d081e1bd82071f3f32bc2348dff019e3e7c26a81c10ac1081e1bc82068a370c8c1928032840f174c2e6837b202601541038bfb07b6146c8bdd02f0b45146e0468055124a46448c5893d009224cc8c985070382071c8178563133a15b40bf85530a3645ea8c9d0130d3d126604680552322462c36886b709be00cc105825509323f2e1cb8c5a8933023429184988a3714cc28d8c5b19cf1aec5e6837f19cd270e4e183851ce63f2c70d518b8652462a8c8c06d01aa45ca103c20706f6404c6ff918f94121a7a809c0552025270e4e1865313891486290851b0d6d37ae0ac817494130334067868a840f17341bd808d17d618bc334866b052e008c1038a038142036a103c297040e00c47048055009237fc1f480f5072e0de46f581c7124a0d2c78186ad02fe15942a88da1140627cc4cf4a039412280c2b489fca31b055c8b8518b865600ca0dec2ef04b906e60dc81bd02fd408e0329022a313) (ReplayFast.packedGroup 6 0x11dc0788fd31832125461086910ae315c425852a782be3012952c0fb01fa4a8e93a8c08a54307f4132825ca10f121c60f5037a542303407d81732286307460a82cd210e302c56c8c1b206e1e3c3c88edd1e6e0544007823ea10f07d405a90870eca1e4c7e052a185ea406c61083f305de17b41368e091bde05cc6078c0b058e30740b382a3180a14242978914a03749ec0b38c052546304480d8c0d04da49ec0b38c0502e6307424480fb22864a8460a501b85a212242ec82450ec21d9476e879320360542951d27b09120a9c60a8173183a4a867e0878f1dba054c94fc1db183d4a760b38c04a53709d46085299a4f60a6a94bc50f183d49ee60f850524f54a560758074a5270b3c609529183fa08da947c421083e2e9493dc173183915c621084890fd6101c93d8571183d44de134913701053b967728373213940860449020a51b074460f528b8fb60904381800520d94a26044808b181e30642468d588f0b09147ad8f4b00021e12943d28515b2306a942d283174a3d9c07d9272a50703c416d9281884242427c8c4651f213af61668241209607e46058ebd181d400e8018c04a4ff0bc493ec39b182549ee003800d05a203c423d80670e421eac60f80f10d2212c4168858d10223074604817300ee2e9293cc2651d713fbe60882d101e210848488c0d0d2211ec1338c0b007601d4385870d0eea1eac17f86451fdd49de60a82a724eb0e84608527387423022938c2dd08fe103c20885030a3e175c60f8c1d0db207743308dc90f7e1fa2849c5d9074e12242044fd78a06424c60f84c709161b640ee8fd68bd30d8c1bd8eda830f11fc0758691030e01ea2f1c5e90bc53a1e790900097ff0f2406d4bef97fe2fbc2108e8697ff106420e8bfe93c7190c32089e2a4df25f41c2895295770e1455d49bb8a3a146435b49ab935626ea8e1c5250d6d338e8c58c5a88bb1b44295445988b2338c22e8c1a88b3118422c8c189f4703ac7d191c2a4db3acc00f9200a4d7007c208526982163d62933c72f1efe09fa932c15b0aa547de22c91c30c3a1e9c3cd843aa3b301640a451c388b247da8a1c04f010532961d983ec8023055480780110801317e08f819a988719044e44c3786ca126245bc4d3228522d600c91d8913f494444c4827819207c240ec81d0a72150c45d481d916a14f445b44eda4be1ac48e1427d899a14e427641c9811a023c0e4881d104e310c932409784fa024c0468091011e025c62f8c37086a061444f4b2396463292932c83524a220c2650c3df238930f661e8ca0a4c703441c95261819238fa92fc093012218ba92ec4d30a9614b292dc1a903d113de27b83ec9fd71fe47f58f80a4b3199c8598794a4af00c4017833097930f7c5e48bfaa4ab00bc270925383361592928c091012641c2851c3e52145493e2da821d17f549363018adb0c51492e2218628a493042c0a8524783ea090a3c2c70300e51d7e3c4878488d711ac3af524584c209da921c27502f549064658fd4a47f12fc91f49598a8a256291fc1ef0b4d48f62db862a9f2b180c7ca833b0d6d3e561768f94a47704540195239871a441a91bc4d509f648d66688564a46737ec14c52318c8e1a5282ec01d20b948be1ef84f8a37b46f4019513fa31644fa916c4db015948ae03080e90596031a871c4d5064e06648714e8389a63a0a914c56d17793bb635f85691dd91e1e1d4843b0f0e0f5a913ce2d0a96016427c4efb9dd2133477d522582b605ea65ac5b71969488e34c86ee822f044c08b8560a44312e4236521f8cca1c8a90ec2d9048945f6356917ca43709940fe834105da096a848c48921213556175829e9967123c20a4c3b8b3e040c2d041ab987606ac0d38c48987730ec0d68d549943328460b4ca5983a32940d48cb2994332b40d48ca0a43330546068c17091207d41d3841b1ee1414630e88a8a05b010415790512059485e01d8074a42b00ac1f552138cee0a4431552119bf60a5a907c36d041d48362f6825c876f0edc1f5520b8c7e18ec4e94f91891a3e42903c01b240d482623f848918fd1bc616986f0a40f00bc1f5506381de418a902c2e1062d480e24983b9082d48060828269010547fe0068013048147f680f8e030ba9412624586628de31bc482451fb82b605f28fcc5690b2d47de23c84aca3eb133429c90ab09d9469e18f91a7233d47ce35a86af0a5547c61298348a3df1ad42b051ed9d5613e28f5c475098e110c23951e3a16e19a431451df889a157a8b9c05b18b13d8e04781031ec53fbe0788fee80ef018403b50a1812202341638826846308c41b88edaa06f11ec2848fc099b7024417380da853712041d6840084130a6c14b82090c511ca681b87290fed1a1e312868688cf03e424684670156007c22748738b6218aa414c6670dc51e56333862a8047214c01188288b331ebc3ca402390d221cc8b986bf0a7a3fa442c8ce700da01ac1a7831b0d6a0d241bf86d50ffa201440387790f5e1f643c0835d0302336c42e887300da01a400b80230b32128443091eb221e207c09e837b09fe42841ef81df0472477c1d14599a3d601ac034910f0b32207c0ef91e2a3d715a48ee4cdb90d221cc03580690aa6219466d817aa3d30dfc37351db81d201d28b9cce700da01ac8b9834f10a545ce06a806d10a60c9c8b94ce790e6339c29e886919ce14cc6bd4ce799ce)) (q (ReplayFast.packedGroup 6 0x4206381872d21014afe8078cf50112003460784090bae3822952c39f18250c4e1598312a53b270c207527ba0f2305220bc497082d15260788c09068215226ebc10119111bbe136826b04ce17b45d28c11181600ec6eb8c1708424a543818f890f121bbc95492728ddf304417786850c2e344460787670dde306414d9297180a498e1a0927c9baf00ec2f6849b092e3b146eb8c150c2e109c94a87031f121e0c6888c0f0dde306422c8479075210ea6ebc2ef092e1a12683c26d0f8d090e6eb8c130486303417685d7254a09b4683501b81e249ca121c0f1181201a412185d9184249dc60c901b01fa49d280dc4950126409a121c1f501e230240e6824320361d8281bc2a7182a0e9c84380f11812073420c84030f1e406e76e929702a53f9e0fa82d9047e3f863b08f851dba3df4004814c9baf03c495f421185ca1d52078c0fb01e2305c80d82111842304c6eb8c1104ea211e1728fb881e303ec0788c0d04da1f1c00f808281e303c4609884701e2304c11e80fb02e6450c0418c1d182a059c00f8c05069241d40ec8c211282109460d88111d65375e423927b1fcd084680d8c211bae30347f0827518220844248929918353f8680d8c2124f603ec7f08c111fcf40dc94e4fe185e23ee26ebc0fb1bae3ea613680829baf09b400e82ed04ba17cc2f68c172036308262bcfe702a503c60788210908f09d41cd8c10842303ec7b38c0b03ea01a46ac8c0f05a6084413a8c11058e0a8c11f875d0ec23dfc76e8fa906aa315c60b901b18420bc406d927b011e498c4238c0702b63f8262bc06901f635646078f671816084413a8c1105a607d411f875d1efe344430b92e11842187460c8adb1dc6136c1dc816702e614a2108c06901f6356460782d31ece302c0fa823d02e6450c0418c1d182a006400f803501b636c41788c11058e08fc61082a30eba486448786f9081e084462b83d1122503c60788c0d04da17cc68540f1892630642478c1b08ee01a407d92e1184203c460882a704ea375a078c2db01f63d9c60c808b183e306c0788c0b03ea059c602823f1e6e3dba970c2f120ea125c01580daa4e30e7c6044df398421a4423f80f10bae0b2406c850324e2301403181d925ba30341738c0f1be61f3433092df8db2307a96ec1d900c63fb47be81551f0a003c1234fed8012002c7f65271881a49c27e6c08903f23f3296dc2470e663dd285cc69121714b660e681cf25ab30148b6c34118253d461a0815f023645b27a1c1f71ea13cfe79f80748007041460d92d701ba03f45d2810118124b5460681cd0076022406780cd0006305c96c826100e63d0c38182d50e5a304c0a9833b0686140c63d40038202302407e8ba5020a306c06e929700054b6601880cf08214b5e23e8c1ea5ab07341698762a0330b2c15190191f514a9e281850f254d4b4e0ed81d1180a30240b392a9174942f6176802d023e42f435b89c30d9a098285ec02f005a0bb42fb82610a0e42f2966c72d210a0d040a98c04a10b17b43b34fe19eea3012765c47d1d953f0630b829e9baf05cc60a846f1b0a307447fc42512a9204628182db210a2b6405a8c0a8f8f17cc68584108eab01a407e80da8a930e7460943af8a92307c1d78505183a05a460481d11e960cf403080dd073a304c1a08c0d00f61c343d587550fb6002c11f475581ba033c0658fe518361644408863d0955152660f83af0a0a30740b48754875f307c19e806101ba1f1c1d78421183635bc0828c090a9230440e88c190116375c96682cd257a304a3e3cc1f0f8e1e242c581ef181207442c1855511fe100414d83a71832305475f85a291ff07bc3aacc0908421d522a4c7990f8e0cf406783af083a108460a8c1b0766041475f846509821a5c608855508a21a3461086170e360b44609865d0682176460643af82b60cf43c483af181215243aacc1b020a49d22a4c59116150ebe0ef8d6f03d607bc0b48421183a163428288ff1fc23f042008755075e13bc2a452d18ba64a423f6c1051836040460480dd182a36143f684270e1a1eac25592cf8b22307a966c1cf059e1f6a965cc1101ba41b47e28035000a302c94685d31f9a30340fe8267046d4b2604482d51ef94b1661092c18916307a19ec33d174a02e4062847702b64b0460d847b08f211fc60b8c19184241e49018c150bae17fc3f68c0d0e063d2c12252c1867a2e9405c80c508ee056c9638fdba0f232cc2078c150bae1b3c038803d067e3f6c6064fe5859a0b4c6088fe5181d0cf60ad81672582306c95f8c13067a0d1496292c7a10e305a962c0711d654b060ad92c0a5872b6c60c52c188f611e423f8c17183230842f59202a57f0e746044d2d876a34b295dc06d1f8a01cc605803503fa00f401983b5182949de93b92752576307a95ec34118194aee1538d8501de11e42c884ab0f523ddc14d92b58a1e141495a520d85920b2c16682d1181e3034610820104da483295cd28f181249de20c9276a56f1b5c2c35299859a03c424a8c1f18324a6493952b5980a4ace0b58c1ca533022c23d8067251e4a647bb8f7d03b64a72954d28f182203c401d80750e063d2c9548c0d25630b3405a52a9a51e3044078803b00ea1c343d5870b0eea1c0c3c492a90bae4aac6108495183e306414d850f255f141460292ad82d23072955cc1101e20b447f786911c120bfc1518c0ea553) (ReplayFast.packedGroup 6 0xdbc2828c1d01721fa43cf90491016063e30b8fc3181d02e69778c1b183e123460c855701723d3c3df818f0b0a07940b48c0886df37a4971871a85b3308408c8c0703aa02f46068065010e02dc16c92c10e3e031c7be8f370f7e3ddc1b785030712305c2ec84090026091a1c4c5030232301c0ea802f0a3e307c60e86d91b920b0460d436f8232301c04380b703aa02f4606806525821c7c3e68f37005e307c1b785d90826305a1b7c6d9017a303405b802d2092185c7e18f55181d0b6661080bd181a019408c802f0bae0dbc36686cf05b20e2423f848918363acc60b43898c2e175c6108c0703aa021c05b871f0f9a4b7c33142d98232301c05e8c0d023602dc0168fc305b2303a1b7c5d71842046460381d5017a303408e811b016e00b435b85b71f86303c960902085b307541bf8065010e09e41ac8f5506de2af43b08f850efa3df432b8388817b055c08e811b005a098405e8c17017f17e430086b6817b047408d802d04c2096c08c8c07016e02fc5d282d9017a1bce0eb8c1e85b303a41358c1083eb10fc1aa8fc0817b0b6405f8ba5184212240338087017902fe0788275254502f6797803b04ce302a05bc2c903ea308401680bd016e17b413040b783ea308405e85ed065607d461080bf017a02dc164802d04ba09ac60882cb059e303c609862306820d0c35b8c050242301c379826d17491bce7f8868b807637bc60541f5817e02f4164802d0c8e0b4460881f50e4617f6135825c83eb0b4460880bd059200b40fa826b04b507d605f82d7181e189c1688c1105ba304c0fa8c17017a031406080b705920424016832b06820d0c35b8c0509c6048460385fd0bae1a2c5d28e87206e306a345c5fb029a305476e8ebf20b61c2460d8c0b0842485a2fec25d1c0609a46058ba500763fc20fac0bf017a07d460c85fd18420b743458c128bfb00bc0168d610bfe188419585fc8d17009c164802103ea306424980db017e02f4017801b005a0b5c16892ff181e30443138db10d16098412d8601060e0a5c8608f5102e91a2e0fa8c19092602fc16b8c0f0c4e00bc195929c83eb02fc05e843303ea0cac3458c1306821bcc61082d11822407c31446f3805e17fc20b84df217a048a345c32b017e02f401782dd05aa308460785ff0c4617f64e184168b23008401380ff1fe507d621980bf017a0b2401682611ac21c8a05fc0bd03ea308416b8c0f213a0b7405f41f5821207d42488497092a306c60b8c1f183217dc2c88c050a1e40e476f829a8b2300b405e82c90b22098408e83470682304c8e6930a8bef108495c8ba48b2317b405e41f5817a0b240108027005a036c0fa829f181e0b2c60885ed0d0a0c3412e41f5804e0b2401080db017a00bc00d802d065e07d416c82610d0a0974345830d071a4a4c60842d98bee17f20fac02f06aa02f41648109005a04742718121180a11546038c1903ea175c2ff8c171fd6307a0fac2610d160e347e1913a817b303416c82d31826303c1b18c0d059a304401382c9017a1d545d282d9182600846d88c091bb6306c1698c0f05b6308406280b7005e00b414f862307262f1c19589c3164e19cc60f811d082e30148e88c16817b303416c8c13059202f41cb82d3181e0b6405fc363182502f616d8c21092a306424b8c17075a307c0108ddb18360b4c60782cd18220b6460980c5018202fc05e82c9021200b436b867905320a7c159835506da302c60381f50aae3e0439e87410de61f3c01d8585174a164497c4ddb85b630842488fe4964f1b8431186b6962f140c2c68591183a302428f80f1182e2e94210829a8df712543108dda8aff4c3460f8203040a26ec60e8201006200742088c21181e0b5c04492ef019e124c60c86310c3a02647d48ba48133163423f806108563f5413d8099164e2c5c258857f0df54c3601884129d9707447654b6d86522db488252db85b6143c2ec92daa57b018c03292bd18094c2e16a8c0ea613052c0ba5307873a0404604530588fe0b747be4dcb81124bbc7ab8f851b96307a1a8c2df06a14ad6977849b1832116423c84aa8fe7125c172875500321fca94dcc0d03ea305c7d887651f0a1e4c94d92b5183d4a6e24482db0bb201948498409182a00340278c1f01e230240e88f7d01ba03b494d80829d0f09d456c869d1d0d3e2e1728f8aa43b30342eb80f1174a108c2448fdd243a3ef47aa8c131816303c17183509fbb1d947a587930e06100c00380789d9b1084977848905ae3f740ee81db03a2304c6028c0905c64c142eb8ecca60b0b8c21092ef09124c14766cecd212209ac6064ecd82024bbc18b81690d1a3074282858d1d9a101a982c5d9181a09ac1a0825e9fbb1084977848900ce0b5c04487db0e064c147ee85d9181a380c90b8c0a9fbb022416b848900ce4bbc39087930fb61c0c2108fdca60b019c97787210f261f6c38184210bae3f767ee87ea9ef74bbc03380f1054e302460a81d108323dea981ce0904ba303c0f981c785ae071a980d00f08014bfe16482d10eaa304297ed075184120460788c09180a073440852fb8a3e3012977c0eb01de4bba97cc0f118114bde80d8ba4a5eb121c60b848b09064bce6108c19077241d21a8c2b306a14bc607680e925df30240788ba4a5db03c495152eb882a305a974c5f304b94b9e01d8c0aa5cb3b7c0a952e38f7e1e3a970c50f080d))) (q (q (ReplayFast.packedGroup 6 0x30340228c0503a602dc01382e503ca053c3aa87631749053e0978c21008a30140e980870172305c03180b708ee125424887211832307c60d8793075a143c2fb8400823702e460b908718224bc408d412f829e3044978812e829f053c05c8c17018e30340228c0505be303c0fc92db183d053e05c8c17018e30342ec81d5025d031e016814f018e4bc460882e10bf9031e0438045180a074c05b806303ea031c76e80b904a2305a0fac0b9258d053e05c8c17029e0bb40fa9087023509460849039183d07d62eb81d58172305c0228c050212008401380dd25de036c60d848d183e1cac60c414f808a06048db802d029e4bc4608826b1de60cac1a6414f8bda3084097c0b9182e122408dc0b9182e0114602808703a6042405b929702a904662478c1a817302e460f8045180a11dc0ed848f18364bbc08480b7092630640458f588173011460280b7005e006c20784110a06175c08c8c1b01722e94078859101fe302404181cd04a2315c60640b981723044017840f09be140c2088045180a042460f81db029e3b7497885d7008a301405b84e9181a02fc2ff811f1842301c2458ba88173046460d8021004e02e40828f8b2589046660f92ef005e10442eb840f09be140c0228c05016e04240ed847d02aa021c7f68c07181a047c05f40ed80ea001411f40b9808a3014084802f01720b8417182df181a304c607840f0822140c2eb8f39017b1ccc7aa40b9808a301405b8109005e008401380db01ba040460481cd1eb2021c603811f024217ba032c493183e155c60c4045816e04240178119023604746038087008a02e405e8c2105ca0bc417582ef1822304c6078c0d25e20d64032812f01da305c60f836f18323e042418f4681db011405e8c2105de30341758c0f1eae011405e8c2105de30340328119180e0bc460982eb181e0d640fc82e518224bc405c80d9010e02dc084802f0eba3e147bf8f491efa0a1c0c984810c2e03b2097c0bd1842047408d85e2817b011405e8c1105be0b846078c0d025e1d740ea85d71ea90756097875d008a02f460882e1181a0b7c60781d51002305a0eac04501b24022097c119180e011405e8c1105c6304c16f8c0f06b20b8460681f90172036405b8109005e3dfc7a482870326185c30e80ed8aaa115460c40bd808a02f460682ed24f902f697880b9008a036408c8c07010e02dc0178c1f091602f45d280ed182e3da49789021181e0ba48378c1281db4bc42ec904b250e302a05ec0b900ca04646038087016e1c7c79b80bd182e3ec4074c0051e5d02f602280d9023a046c01785ee817304643798c06808b046460386f3004e008405c80db025e30246b780e91842375c608847f01ba011460980bd181a0464603808701da3af2097c0e918424b0409740ed81da305c05c802f1ed104be08c8c07039602e40768c17005e3da405e8c0d0232301c04380b7004e008405c80db01ba3d6a076c0e91842009c01080b901b6037405e8c0d0232301c04380b70bb212240768c0903963d6a076c0dd01e235bc9479091174903a601380210172036c06e8045182602f460680650232301c043811d023602dc01780ed05b2185c20b8c19025e03a41c486b70c460e64607815d03f23d5c3ae8f851efe1e6c7be828703120752074c04501d2304a097c11b023a011460982d9082e30642eb812f03ea305a20bc62101d21ada16cc0ed01720114609811d0236178c8bd41f5804e008405c80db01ba02f46068119180e02dc2408c1f010e075c7ad40ed804e008405c80db01ba011460980bd181a019408c8c07010e047408d80b7021200bc01686d70dc21adc60f81d701da30642418557018e1c7c3908f4f0f7e3cdc3d18f810b120d5428181d5053e3d5c60741d58c2e16dc21f8417075a305a076c6210b0903a63708345073102e605e8c0d01d202e460784770232301c60f81d7050903a605e8c0d0232301c08e92ef03ca306c610848f091a305c60f8567183217642ab80ed174a03a40738c11181205a460e8423243a2c52076d2ef183603c460480ed031f3a1c60840b98232301c3798477017a30340328119180e021c05b80c70e3e3df43908f4f1e6e3ddc3d180b91842063c249848d182e306c2ec81d500263ec20eac47708061fac20f92b31749063e08c8c07010e02dc23b80bd181a01940638f4f0e421e8c05c8109005a30640c7829f06aa3e0460f418f983211dc04380b700ca1c843d1861717d6063c2ab8c1e831f11dc017801b087e10f41d4845707d6305205cc477021200b424b8495182e307c60c85571f020eb40fa4045817a30340328119180e021c05b8109005a075405c81e505b23d3c0228477092e12543908c17183e30643d185571f020eb41ac818f087d011605c811d0236178c05c81e50232301c04380b703aa02f46068065005e046c08e83890e421e8c16c8f4f021200b460f80451832155c7c08359181e3f0c31186170d6e10fc1d68c170a4a105a022cc07008a16162b08454808b019430b8625008a303a1c4cc1f090e120c60b8c1906df105c37d91c285b302e40f28119180e075405e8c0d00ca021c08e811b016e00bc0638c1f090e305c097850683cb008401380dd25de036c2488c1a8173046460381d5017a303405b81090042009c0168c2105b2037497780db1836123c2468c17183e30642ec86d90aae) (ReplayFast.packedGroup 6 0x46603780db00561042063c26b05c2031c2eb826b1c12303c1218c2105c23ccc08c8c17016a2e94151cecd183d090e13582e11f71046617080b5174a0b9c08c4211a48e00ec79f41e59e3209720c7cf51182503f615182fe81e3020c685926a816b03c460480b504ea49d2008c47b039a107c28480fd001a004207ec41f048502d697680f1181249840c78c1b25de100c60281cd00c603f41088c2108fe3b4c0418c0b003e05e40f28c170f8e303416d8fe1016907960c78c1b07e6079494d4211831e306c0788c090fe6084460b92771831063e0c780b71842100c60280f1181203fc60f848b15b2302c0e6806300d24bc4906850d06b209b460680b51fce3e1460992891ef90d6605b8c21080603fc041801f1d661f1c1ac450da41a4bc405b8c21080630140788c09183e122c0e68c170a1a143c027900f182a424c606826d257d100e0788c090806159a286c0b718422b6460580ff010609b494d440381e23024946850d0806307a286c54901e2302460c9277182e147c2868c1c8807406c60882a7182a03c413a92610806126c2a482111842161428f8c1d0b4a10944ae458588fa406c60882a7182a100c977849b0a92140c0788c1708320e9c200878f1eee1efc3d48587096219343288f7b02d616944524211892a08422a4c0f102d630742c28549182e306c201841f183e16942828b0a8a931614022815f02d630740788c0924ea02dc6108ad918160a9c2a492188b0b05ac60e80f118122b6c286856798360e840c7450d9832126c80d8c1104ea0a9c60a846f1b0a23fa201c0f1259e3022121c1cd0a124c020f2c16b180a07947bb824325d9097e23d84192075090e23d82a71da630546058419074e090c20141e582d6301413680f1181249dc60c809300ce097c80d8c110eaa342c2eb903681db305c60680ed18161434610928325ed03b6166806725de11dc06792851842125460c8c1f011617dc0f2871f0fb63cdc38180ed1ece2e920f2c1d103b6302460280f103ca2e9414d87930e1a01ea286c2cd05ea125460c8c1f0bee022c977847725322e9401d92a900ee142e0e88c0886af0bd461084951832307c2fb83ad011607cc03392ef08ee011411e81fd0402302c60782cb05464b4c38f8f7d208a3eec7bb8d110802100c30f92a70a1a142c28786a9180a0d5c8b6436f83b6077496a42e785ce125c135857f25d10b9e001836e84bf4bbc17682e705de304c6078c2103b202249824003800609ac12f40039c06302c01d81011812041460d806101ba4b64039826b1f06382496b8c0f2592000c96a443f83e6406460744178b1a307a1ccd2f11f0601ea1c4c3b125e212c434892fc86b3204460642d58b6217520fac2ef0bda3cca05bc0b7093607d414fcd6f254507d6608869709220b5493f829f01b602446078359181a17b40fa868486b330749788f571e961c0c1d08c0901e22e9403d84290846305460b83b120e90b5634b8491098e30442ce927284a3400c5d240b78d2e124408280b70bae3a1c2f685eb174a303460b8061098a131c1288c1d0b3a307c60492f503a2039c2fd8c1508ca306416a808b180a4a2c0358fe484a3108c8448c1508ca306424083ad08063f743c98f550e1a303c03c835125cd02de248810505ca0dbc60683ff0d2e0944263859d183e30240e88359174a0b54602806b016d0dbe1358f3286b31d5413a8e3e85ab039c3b18fe505a640c4607425184a20a7e034806b02f5094634b83ff016f02dc0fad2510c19079628292ac83ab01843b38683181e302c04482d500763cba063c715183502f67c4864705da031c607861d017a305c2f98fa118163444608826b04ba00a42bf87ef1835031e24286470866031c608826b1c121c8c77240c78402022c02292f1018e1d9c1a092bd180a1f6c0e98c07024317a46e240c78f12175c2f985e70be2305c1d684090a063d4460287f9183d02f6176837f075a019c3cc87830f123e24242808b1016187405e92f11a221f6c6058def04ce3cac2eb83410cc6102460281d31af902f62428783075a187421d8799182202f42eb863d0cb902f613582ed1f1237bc12f930318160d041508c0500060c3a05cc1a3180d02de0828f8a808b02e460b9087183e02f460681e505da011460281db0172305c28780c7180e048408f80b7021200b481c87370f2607540aa8089011600346078c1908120db42eb909d04c2189c1a186b683ab00b497881d503ea30420f2c0bd181a00b40f292f118220b840ea81f58bae17f20f2cc130172305c0848045180a40e439b87931ebe02f460681db0a1e031c603811f00c602dc016815525920034607840905ce175c0fa826118420d3462d86cb0db222f20a7c5d71ff102f60a78c110172305c0f28c210bb202f40228c0503b6143c05b810903aa3fb40aa40bd8172305c0228c0502120b7c60780bd207107960a78c11008a30140ed80b9182e143c05b810905ca07940aa81f5818e301c017802d0112022c60781f51831053e0228c0503b602e460b850f016e0424978814f174a03c4604829f1842055401680890116303c60c825105b318946aa429fa5e2011460281db0172305c28780b70237176408d4251818e301c1b692a4829f4bc40a741f5892a189414f819908a9053e0228c05016e04be0ed876282371db48ff8408818f046c0978c21018e)) (q (ReplayFast.packedGroup 6 0x30c60b8adb018e02649788007181a0b3460f86d903ba0ee424780b5174a018479784e910721efc7eb40bd8186305c1dc848f018e01bc05a8ba50132001c60692f11ab2303c75983f10bae02f47aa8fcd182a3d2c01e870323b610a460e851f025d031e97a8c1e8187011406380c301da0464281833d02bd031e0038c0d018e306c07e80b5174a0264166811b25e215ac2118c1d251a30240b4812fa53e301208dc007181a031c60d80fd01320b3405a8ba525e21e1207ec5d901f9046684380c7183602640038c0d059a4bc408d80fd816e3082076c099000e303405a8250818f0fcc04c8007181a0b3405a8ba525e24a0c076842108f6308407e8c0f01220bac06d806b180a046440d80c68233076460982f103a607346038c09011e40cc06d40c780c2031a07ec007181a07e407e40c78fb6031a07ec0b5174a108404c8007181a0b349789052800f001c1768c1301cf0e6c04c40bd83ea32d47c8400780da001c60d8f651832039c05e8c1681cf001c60d806d091e036c01585f3058102f660f80071836026405a8ba5017a108c05b8c1d1842039c0e881db181205a460240e785a20eb4240808b25e202d45d28061008a3df47bb80e70ff210246029263254d039e16892f1016a2e94030876b0e06175c6f78fc5181502f6240808b000e306c04c92f1016a2e9405b8c2105a202f437a80770bae1a2a05ec0b5174a077460980bd018f1c0c03d400781320bd405a8ba5018e305c07385d70bda30847f782d10d2203f497880b5174a04bc01a8007007a00ec3f58c1518161e442e981fd0eea08d415082fe81fb1a4423d80b5174a108497887030e1a1e243d5857081cf031c60b809905ea02d45d28def181600ec097870b0eea4aac073825d06ae3cca073c0c7182e026417a8def181602d45d2803b025e1c2c3ba92ab18424bc4377868d01fa039c60740fd859603f2073c06d01320bd405a8ba519b649d49548c08818f026497880b5174a01842f98fa11816307c01d847d018e30842bf82d104c20dbc1f88c1901163cba063c5f3092e046204cc0b5174a304406380e71836026460682e10be60b9a04cc0e718363044063806f0132068c60582a3181e3d543ae8f7f0556084460c809301b60b941718c21182611fc6e542118346302c1518c0f182202647aa875d1efe0aac10880e71836031c037843308f2372c60982e301b620cc2f285eb0c62308430e8834855707e41088c11018e03642498497183230847df81c6854708440738c1b1822031c03780b5174a1e34156905b09261a3460a8c19007a109c7d141a381ce306c60880c700de02640d1421181ce306c60880c700de0264138826b181630340d1c1a30e063d2c7a18fbd181e308424b878c834702d45d292ef1f89039e60880c700de026405a8ba5016e1a742478d9518421e342638c0f05ae039c60681f9034609c41238c0b0eba3d2c01d8f7f0e0641b4604859d183a01e42148c1508ca306415581c68347031c24780e7181a01bc3c68c0f03f21a7405b8c2101320c5c18882e30542304c7aa875d0ec23dfc3df81c718322b6c28183f11842179469c85550e36307a073c26b05c217cc79940c783461a740638c0d04d64812063c1a30d3a031c60b80b5174a039c60c81f5182a107460b80c703461a740738c1903ea30541d380b7054630820fac4650989039e60b81a3016e308434e80c7016a2e941d681f501ce302410882a389123dc48f381f918160d446074211816a2e9421184c70b3a30720fac08b034602dc61082db182e122434e80c7013202d45d2856b0846131c60e859d183e30240e88f5a8347031c60b80b5174a306c977842103ea303c0488fe3181a068c10841f584f20a8c60c8c17016a2e9460d8421018e0acc606826b203e07d47f1863120a23082159c099016a2e947e987911e6e3d52151cc17183611ec05a8ba508424bbc063809901263f8c60682a304220c3c6074211813202d45d282df062a0acc1088c0a861f0b4c2b542ad85be0c4a151c0c701263f8c6068c1b182e068e34c8c2105b602d45d292ef2501031e04c8c17018e3edc04c80c701b202d45d288470e2a308460d82b50546303a063c0b5174a09c41358c0b181a00ec0638c211f7a1d947a587930e0641b4604812f1836123460f8c190ff24abc6f4412f88424a52063c0b5174a02dc60d92ef0842084204cc0b5174a031c606809904e2302c01d812f182e176461080b7055a306c1508421252a1c1437c873a825f175c0978c1b1b2a3b1c1f88472825f02d45d2809904e2302c01d80c7181a175c977830f08ee124c24b8c1f1832308416d8359182a0ec4209827b034610ac60e851f025e30120d1c08b25de02d45d28045252a01dc38181db03ae07743c48c05180e304c2928523162e147c0d1836b09f63ebc35b84570b9a0f9a1acc49b084e11647d183a9252a1924381878308750c3e05a8ba5013209c4605803b018e30342eb8ec5182a109c94a87031e96127460982e3023102660638c0d0bae211c61085d9182e0fc404c8c1b1b2a3b1c239409981320b7c15a830e81334bbc4238c21018e30342ec8c170bae0fc460c848501160b6c05a8ba5181e07e430e8359182a0ec476284131f6e307c150862d038e02647dd8c1d1ede4bea1acc61d0936121401e842708b20ea43c391f70b86183a121c7590e15) (q (ReplayFast.packedGroup 6 0x482002c003180a004c94f80048017000c0974005801630440018c05000e037406780b5174a01843ed8f7d1e5e408c3818f85000a140c03d824707f6175c97540138006301400380dd016a2e9405d87628017000c602800701ba02d45d28101181207343b14001800e037405a8ba50006301460981d900023ffc6064001801602d45d280010076302c0fe8007019a0192000c003180a304c0ec80b5174a018400380dd1e5e304c0018c0500020024840800701ba02d40398ba48017000c6028c1303b2001c06e80cb016a2e94022800b181a004c044808b0012303c60c8201006a30548b98c0b029a3d047e24035802600240008003180a076400380dd016a2e9401a8c11020a306c2138e0700e900d60098009000630140ec8007006a35bc9384035800630147ef80b5174a1c0c05b4013800630140ec80b5174a00d47b68c10801b07f4696400b800608f41a440038006056c0054003801a000c606400d800e0034080800b016a00f40098789000e00340808c09020a306c005850301ba02d45d2842108f6379414d8407184230642eb9223181e0b4c94687168007003405a8ba504c6302c01d8007016a2e9400680030bae041460d81010016140c6b4803d82fe147c60b40138e06001c00681051836002c06e80b5174a416460e851f182e108403d400d8016003460b851f183a02d45d2803d0856004c60d403d8016003460b8c1f0a3e307405a8ba51822001c06e83990f52004c60d847d0b1a12ac25883891b0a1a4497940139822001c0819272801b304401e8c0d059a002c28180770e061e247a5800d013203f4123801308090266005850300ee1c0c3c4800d182200f460682cd1e96306c23d8401002608fa006c0770e06304401e8c0d059a002c28180b5174a108460d80fd001a307a03bc0b5174a001c06e807b08420a7a01ec00b000e03340ad803d182e148c2928f190be6098201ec00b02b6001c06e80cd016a2e9401e87031f8a302c0fe806584ce096a01ec00b02b630442818c1f007a0b441658c21210a303a01ecc111f12001c066803d182600342eb8def0ece098421f8c0a801b121c3c4800701ba02d45d28061080e1024210800d1ade142c3ed403d890e1e2400380dd019a02d45d2806103ba1f6c0a781d4801701140af80651822002c9318c0c8017002c60b804502be001c06e80b5174a01dc07e803c80ef019460882cd016a2e940058c17008a057c19e800701ba17ec2b582450f0a30542108f4b017635bc38192cb181101960058c17008a057c00380dd016a2e94082803d9836108403d83af0e0500d69838006801701140af833d000e033c05a8ba5001605a483c8035020e1fb49614035808a057c00380dd019e032c05a8ba5020a3f6c6088eb319663f9416785b90d9e063c606400b800e02d40058d6f02fd002e00380b5001600d4608400b8016308405a8ba5183a10ac022815f067a001c06e807b0e1a1eac20b8389182a17ac90192b48017307401e800b182100f605a8007006b04040bf400b816a2e942158417030d001e05a8ba50132030c60b80351836002c0038497183e30840e881db181230140b48c1d085616340c34007807a00d460d80c70186305c0378099000e303416680b5174a01943818f4b1eae08fc1228c0f000a175c04892030c9e036c60c8c1505d60d646104065807a00d460d80c3182e02d45d280b724f500f601a8c1b0186305c03780b5174a02640038c0d25e2039c6098d59181e00f42eb8f551e961c0c032851f20b23072032c12f001500f6005812f006a306c06380c3182e026497880b5174a147c60e8c1f085616341f8839918321ea425583891b09002e01a8c1b018e02640038c0d059a02d45d292f100ca305401e8427016e01dc381800b209d019605c8c0f012200d460d80c70186305c0378099000e303416680b5174a4bc403083b100ca3df40458c190926356406d8c1305d602f46f98ada817b030c60b808b1832124c76240658172303c04880351836030c60b806f013201942088d5901b6103c60982eb1be501967c280c3182e124c60c808b00ca104c2eb80e880cb02d45d2806101324bc40638007181a0b340618c170926306404587191e9202e460780e7182602f436b8bc706aa0db411f8c07001e01940c940bd8a0602640038c0d059a4bc405a8ba500c2031c0618c170926306404587210efe1f3c01a8c1b092e308434887710542307c06c80b9181e372432f8c1d0c2e146428e92328173031c04c8007181a4bc414240b7807a109c94a4035816e030c60b80b5174a026497880b90bae3b1c60a803d006a3f643ce40358186305c24780b90bae10441d280351832308403780ed017a35646078045101a155460f81d103ae302460381bb033902e601a8c191842030c60b848f00de03b405e8d59181e18740038c0d03f2031c04c82cd008a3d543ae87651efe1e6c3bf82870cba0d5434684c508ae10f42aa8189017103b601a8c19011603a404c8007181a0b3497880351832022c05a8ba500c2031c0618c170bae3b1c60a803d1e5d03a60638099000e303416680b5174a4bc403080e9048102f660981dd183d00d60618c1707e2175c00380c3182e01bc7b2809905ea308405e82f318260ee4049848f018e303416692f1008a2b6c770850325ba30142918dfb0dd600cc01a80bd1826) (ReplayFast.packedGroup 6 0x2fb2045c08b06de10a42128bf286df39f42158be88117022c73f43558d561acc10842fd8286353a17ac13115360dbc542853d05ea2ac42b7843085eb28b449c86cb0dce04c454d836f150a14f435f86d5100e1e0417e8aaf06fe10ec52a88030fbe0d544408885074628b417a86cb07222ffc25e860b0d3e2a8c323866d21be2aa221dc35502622a6c1b78a850a7a1afc36a88050fb2299c5a48a5486df0d540988a9b08762ac421e8a550a8e28b449c845914ce2d243eb86410ffe0dbc551445985fa2abc44288810d920f2488b839101b604c454d8547097a1a7c305866d15462aa47688dfd1e2a2a4453b843f8ffa133c820443d88760634558443b82622a6c21d84310ada2a4451682fd155e24e43048ed0887704c454d854314ee37f4516443186aa04c484c8a9a85bf0b5c16f435588622a8c0988a9b03ce23c41bd835488630bf4557860b1271105e2ca8f1f0ab10e260ab817486df0bf45578f150c0a2aa217ec2fd0d1a425a17ec38902622a6c17e8a770a863c5452a84a50c7e269440287d90b36079c1b742fd85fa2a142a684310d1a019484b42fd82622a6c29e86bf0daa20143ec841705fa23c220bc131153614f40f38416886318f45334417a18e166a202c55316a90ede2658513016d0db63c9825e86b3095c10542fd86f618fc4d242f99caa1b5213dc5af17f504c617e8a6702622a142a7859f096609ec8c18a2c84f728b4891815b1d6a24e2098c27b156204c41b687fb1d5e2abc31f89a505f204c4557827b156236ec1ac436f86f623c21b6c27b15621b0c8768a5485fb04c431e8aae85f30dcc1c28a4084f709ec17c854f15090be613d82f90936168c35f849b02622abc299855114aa29dc25186d514ce1ff43d790ad1dd62a8c1e284751ee6175480086070b522aa4347824485f309ec2998131155e21fc4418881110a28b436586e70dc60bc4323854f150a1afc2a88a5514ee1b5426687fd10061fec3d787970dfe1ee4889836d0d2a299c61c842d0862144417e82f922ce076c1e98f2f0b4611dc0f7902686db04c452a83fb06b32aa41b7909684f709ec44288811876167c39c835884f70db4373413184f604c42cf869706b30db4371427b8a6604c47988aa904f6299c52a854f0aa22a1453b90a7222504c613d8a67076e14cc1ac8130876f29542d081ed026214fc2a28a85076e29da13dc27b11022214200d121097207bc46586e30dd21a7c36582e308020e4a201c055205d100689084b906e60394910847100aa03d47c3427ba242446429981ed026309ec0988a6684f7115c88588f115620dcc520838504f629dc1d78a91030a35f454283d58a960ede71684d30b3e168476484f8875f41fc6688e6884f70edc1b9845714aa0ebc5489113150a336413d83f921ea0f2e2a7852e876f42ac55843af94aa0f3c55890ab209904c625c9121073204c441e847108da015407a8373015104c655884b9148204c41be8309127104c634f864702610e662a8911887132aa41b7c60712710db63658a2c86b302844824357830a0e1414f43558c8626921a8c5ab0bb5022e0458e8c868730ec262859e867b1ad41938329033646d2189c4a51d490c3e22283db08e50bfe042806101be3fea134c48f01fe01a4134920124da03c489b80190d9a36c405b852a85f7036c33c85630abe083c35686b121b21bac678863085cf19cc39142e18c5e18a4175868885bf02247a242db80b213da169c295041507961a6834f05da07920fcc1f90de106e618f81b8859f056c7918057231646a207ec37f01f90b3601e86b117f90ace1c28f8c855b04ec31740358b6200f416a8eb703fe014c15d803485571b1c33e86e285471b1435085de853f3c4440987790f8a457c1ae429d985e34c214dc071081d0a665288a4707aa2922147c0591c3d0a1e02a8e1e850b0bec373426385da0e4a128c48d089d091e2d2848f0a5d091629f83fb22623c52120c14309f61ad426b84d922b60ce205fc54d1d06134c05f9158847f3344802419d80a24402089c113033902ae07a805101550846038841283ab138c2708eba83a3094c78b815b0d6a14aa0ddc6670795068e322864113fd064e2b68df90ab5063e0188297053a0bac8324189889238020c3c5bf0079053e016801b046904be54686431339048633386e482370f8427f4119863e04fc19c40fd84f20d6a076c31f01d22fda02bc057009a05ea074c371072d039e18f9158818f0b1c1b990cf08e1030e049806d05de442205ec569170102ee5b3856f170902e65c38b69171902de35686b5069902d61fd85e08133300460186d917c9022e5f7842717e901ee2db85b10c1901de5f583b70c5101d61e4923f01b50036036800c80cb134c9174045851e18ba01ec4490c5d00d605480cd01f23bbc14c401380663aac8b0400b88da11cc003c0f90151001635986ab0695000e3408689092a18ba000c003180a02d49848001000e040460882cf18260b2c60782d118420b3460680c1000630140028c1700161c0c94b92cc8017001c6b780b5174a04046088005182e108406e807a800b00041678c130596303c1688c21059a3034060800701ba033c06480b5174a01142ff8ead06760d0c63d850325764b343814001818e002c0008005181a004c0018c05000e037405a8ba500c23daa009c0450112021c6078c070402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b443738fd50722356431785eb0d0909fe017801f029109a635986b102ba048a0eecbf722b20bb41cb858d1fa9075e33b872281e7061414f40158a9e00542cf40e3816e0bb41b7408984e60b1a030cfab0a3d00de068918b0b9900561b9803906f6067c1bb83d5002a00dc2a788c300c2410c0c68d7914620e1450d406182b635ec29791f31dae46e42479159230e36c413488b4806f00541b9803906f6067c2a7858b0a0635cc01b815b19e60e6c1d08d791aba07bc6bd8d890a5e47cc76b81db22b20ee40a982ed1b0e1cdc1cb84830f9e4ada01bc54f002a0dcc01c837b033e35cc1cd90431af100562a7803906f60ddc61d85a11af60054044818d006e056c0b380e300c2397471c8e5317b607742338f65144a28c463682c905fd038e2a7803702b6005401c837700c217a472e40618a9e00dc0ad88411af630ec0308c8922ce12dc1bb80df943e18f4517406186ee164201bc089002a153c6bd8c3b07aa162c01c850306f60ddc150852f1dae123c1dc8037056a0b0c15f80e305920c0418180df00c23c84239834281bf17d4739406183021d3c2fb85f903ee03cc7ba8d4918622eec06f806081e71cbc39b8f7f0f9e09fc2f88e7a81c7153c297848f1af6036c00c80270292490c38a4089802a153c6bd8c3b0b1600e4281837301c6410c2978ed72246123c1dc8d590c5e00dc7d582e31faa0ffc34d8eb5218900de72e8e530b06348200ac54f1af6168461d81810b1600e42818373006e038c8f9852f1dae022424783b91d36350c6ac81d71eea38a439a87371e6e1f3c82183c101e60e5c17682f11c0a00548348e9d1eaa194c2c340f3a0ea3f52071c15b10823f3c7ea8394811335ec01c850306ee47cc297848f1ab217dc0718d4903ae155c24185f10f921efc7a48089177605b464b85ef1f36456461882ed0ed1038e2818d7b0a5e123c6ac85f705963b5c219862f00720dec1bb82a103a63dd439787371dba3dfc37c87cf0be203cc1418ba90112038c6008c8f02da0b146748f3d0bf10a0e24284371d460a0c24e8185104903ce07984851d4621bc24e40f39eea1cbc3cd8edd03a60b2c5d4808901c6300464780f3087a115c74483a9087117de7178d130b07075c2fb40378a9e16842c580390a060dec01b8467057a0e6c2c145f99bea34242fbc557090640ac7ba45f59c5237c46a181f724ce3dd22c1ce7b1ce6386c0eb85570906160c3e587bf1ebe02247ba8be502ce34aa01bc54f1af6168461d81810b1600e428182a1073639ec0eb80371a5614bc76b8f7507721cdc73987cf0be3155c2418582806f31d40b08167164a00dc5f245ef9a9217a62ab8a248bcb085c110803285ff15f417f43b99eca0ee477182890c5619dc1604061810e155c2419153175201845dd45e39dce47622e6c6d11e6a338a2cac473143d164618089248b1b167c24e85a08aff1ebc70c4571830a1eb43da8777100a148e869835c8a3f2f1c163451398be3be40cd40b38c7629a201cc0390da20dec1b98cd907f202cc62f834c892718d449c423f952e079c47641558c660bd2059c03906f60dcc66c83f900e61b441cb82ed18be0d3a039c4db1faa3364291857f0abe12541fc85f518e500e61b9856b05420dcc1bb837b0926144c2b88a1b072a147c2818a211462237c50f8855070a0d042a78a2703ce08fc0aa8129016605cc2c8807324921cbc76e87110e1207c406e80a3007202745d5407385422edc03987050e221f9461382bd058a343c79e8d0480e701cc83080df0b19164615087530eae1be439687130e0a49245db87e520c2163661382c31a2d02ce1bd837711be28840948cf90b1a02cc924458d86ee2874510892502ea01fc2c685c307a20fb46d2458d854228a410a82231b1508fe1bb837b0926287c1b9823f0892162617a8573924a18d43198589145105561b9837b0a3e0ddc6548c93124a136c281837b06e633645f08cd503e2066c2b9857501ba0c1c84d810902aa330c1658cba8b13182c517458597c20bd22b8c57106f60dcc1a0852989b614a42af457f89b6336436483f90a5515c61bb8493143d159e25284c88a27159c289456b8d920a122b3c37b06e60d042b3455584d64274163451386e60dec289837b06e615541ee85678a9a353c294823e8aab153465f452989b633641fc85288a931d9c13082ef10e5149624c81f08a47136c66c8c5f21d5124e24983770c7a148c492893b0c0a3b42291c3770c0e182c7688a2e8a33066c66c44938926153c24985330a3218f4320863706f60ddc1b98a3d05ea2a942858a510c822a9c4768a9714e6079c25083cf0b361f543bc87af19b213ac0c086a72341147e1fc8cd88a3b2aec570449389b60dec1b98cd90abe0fe4297852b0772124c770451988ae0dec1b985138a9a32540d9823e8a1b06042b0450b8cce3f5208fc11f034113de26885790a2113a635f84d10ad21b548aa8510894704d40a080328397055c89f40e18396038224ec1030e71125e29b8cd28917121c970401181de0042240c6c322690d0622292548113022491542638682098a23ec04d24f111e62dd921288ef153474141c3892a1a1a055c1c3015511ae36483c888b3134c913443d81f211aa21dc32b232910c623f915683831aec0e0442b86524412070c0e124b507d624681f486df1ab47d9408b81162fbc211841f0836) (ReplayFast.packedGroup 6 0x1ff43d78dfd1c3228da07ec37306ee181c51e863b0c12290a044c0f3002a00e41bb805b011228940c281272186288407e8e18824f03cc1bb8039011228940c28015144e016c6a781350a9a0504093909f143a28ac7318746824f134c27c837300720dec0d08377124a005451382a10bae1b346f086070662080c6fd8a1d1452151c31a8d630fc235aa044cdfd01e6005401c837700b6430c0448a8b14de29340f3893103262a3c78a87fd100a1d143d787d9036a42d42cd8b49012a0f1424d847514bd022600a8377218603cc01c805b030a03f470c8a7103ba2924664909f093612943a38a790ffe022478a8a7481fb1eb43db87b50eee1d2440281af073a148a079c01506ee0dec47580f30a8e238a079c37706f623241bd837711be00e41bd837711d20054475837311c203f447180f3024d03f61bd837701fa049e6fe88e681fb0dec1bb8015007223a41b988e100b638643d687b50eee201478a88ef0c0e094c11f91590c6a0c6c5e682f501fa23d202dc01500720dec1bb8373024a09e41a983a92186016c47388eb104223a440f84cf02b6067c46488e301e6077c0ba807f024e23bc78a87fd0f5e413488683c511da088c134412786ee0dec00a83530752430c02d88c904f200e447388eb11d2238c0798607047e182431d88f281e7049c1bd8377179a03cc47a4127899e0dec1bb87fd100a1ebc3ec910d0b3623b4252860b11e503ce1bb837b1e2a1b5447786a303621824479405b86a6005401c837706f609e428182a100b6069c0f381e303c20e74538893310ea2a2c4388129024e293c07982330ffa3c5436a8a990d46181c1ae823f0ef60f443d84233899e1de43d787c506ba41343b7855b063a0f1c24182330ded03ce079857d179a3c9c3fe87790f8a46841af876f063a186c16f41b186ee12942cd86330faa0bd43bc80fc811319b4728846b0d3e0e44185405b87520d4c00a803906ee09e402d8185151629bc4988a4d03262a3c35e8f150ffa200c40287af0fbe1f642cd849b094a2a4c184860b0d3e2a34323910d06a2132c1f98c7880b70d4c00a803906ee02245458931149a064c5478f150ffa20143a287d903622d242cd809514be126c252847108ea2a4c1d983090c161a7c1f6805b018d064e1bb8607151a18ec3048a9282a345143e9910e81130ea41a9801500720ddc1bd827906e60a840ad819f02a207c41d4837706f6005413c803906a61b440ad81931daa0dcc0cf8089019e0c1c040810301ea0a641b08a5b08ea11c41d9845507020fb402d8277018e094c34f860c8703088c1f185b104ee461c125803286c31904539860b0c7a29e214cc35306ee0d841c0904d078a11d414c8a47044618dc16a82f487031eb43db87c30e921dbc0d8843308be11c45234361824e00541bb82790a060d841dc904d1e0215c41cd838307022efc6768d5f1ae10ee61e283cf08ea29821b0c4cf06ee0dcc1b0904d221a0f141e7847514c6088c13b82d50aa90d863d687af0ae21f0c3ea839b07060e043b7859b177e357c6764193926624b42678193127a07c408180f512520d8482691e90ae10d861e283cf08ea24aa0fbc0fb20f90546092850319d605d408581510e5e1cd438886f91e6e0ee4499892d125201242678129186a07dc6a5907d15b203746ad84a1013907de79d8215063a07dc8868bf106c10ee613a826d04e635446a692b11a9502261d48125002a0dec1bb8091011a209c0ad882b02ea09d4044426984d217520eeca7b070a077407943a986ee28741bb8039144a00541bd88df144e09e40c2835314420ea4514837b06ee237c0f38543124a181c5158f150ffa20143a287af0f8a1f643f3904d0ede2d2404a83c5086616521d4c1e7030a150c26781931462443431a857105ea18ec1bf81bb145d0d4e0928d4e8583006490a426984d22f0207ec6731f2e03f491e4279824a353c13c837306ee0dec01c801514361b4451d88e1147228dc0f384cf05820f1427587b70f6a1ebc3c088050faa166c6518a450dce0dfc1d1869314863cc478a8a3e85830ddc1b982c114860d4c51e860b124d0d4e1b983770582290c51b80391472133c00a8a3b04f228cc88687b5100a3c545e68a3f1e622912160c37706e60b0431d8a3c85830ddc1b98a1b06ee0dcc42d88590c6618f417a8a350b62461c2ea90a5043a2ee465b428389d60f1416a427986e60ddc00a81250a66313451b854314750776538856d14dd00561bb81dd06e60dec01c8015143615ac51885330b42077c13c81251c5a28842a28a1c84f30e1451288df030a3c4c35d87431d5e1f0c3bb86dd06ba0d7c32386190d4e09e4098855d086618b20eec37305060b047989191002a14cc891828307520d4c00a8533058212fc1b9815b1d6a077400c808302f5077635a81dc86a70ee414182c11e620ea425f84b9096e1b441bd8377033a056c1ea86b509be0524620801900c2036c12c835287ab0054299912287730a0c16083a909721b4400a853308b21bb40ad925d0c0a4052160c15b05810ea600a83438a66167a181c2e306910b0600a8533058214ba17fc08d058d0b8e1cb82e321e10b2617883968583005429986d10b3e14ac26e82c0857f123c2cf406186e6018214fc6330c6e29a2141c3730072056c00a85330b3e30ec6bd852f23e63b5c24783b9050607740688fca8507)) (q (ReplayFast.packedGroup 6 0x334950806903fa096c2f386cf1da607dc024831f0962043c0258d6701c235fc15281c6829b099476981f7029a054c0b88e4b074236fa0a9c1ad029a054c0268265009207f47698083019a4a8406080ff01ba07dc11b860503b6312c6418c67000207349048691021620dc7ac41db835a05340a980c104ca013404180dd03ee02141688cad1b86042c23f8f5903b63702168c1ad029a054c031804d04ca0124769808325a2030406e81cd0596338466b8cc708fe1184021875b05420a941188cbc85970734042810b0e523d6423f852a835b05340a98265009a020c07f8ed303ee01247248c7f1d1a36f40b88cdd0e4a0a8415282311c410536132804d010601240fb8ed301fe4b440a681ad18d60e8462741ad84ca013404181f71da6037407f80c125a2054c0a681ad010a0b2c6588dd1021612247ac81db1b9d0b2e0428265009a020c07f80dd1da607341d08e5b1996122493441ad82e239641d08dcc829b054c060804d04ca020c06692a103fa175c06e8ed303ee01240d682cb05a2106412f848b0f1e1e4476e87cd029a05c41d08c50829b175c000810b0fee053462a81d9101e148a168c2cb03fa0994024804d03ee3b4c04180dd019a4a842eb80c102a606b41d08c48859707f41328049009a07dc769808301ba033495085d70182054c0d6847b010a0a741658171074232ac0858f5903b636da165c3a11b690a7612f82d10f16170c3888eb9054209ba0d6c04d035a05c472f8d9f18da390c0e68085083213820d6c2370b8606b40008c4518ca0db43fb41ad88f602141688d99198a07349344153809a099404180cd254207f42eb80ff1da607dc02482cb02a60a7467b8c251a3e34840b882371922174c0d68d191f3e1cfc12f429d809a099404180cd254207f416581530bae03fc02482370b86174c14e8d47186634dc168c461008610641d3825f0ebe0f5a14ec04d04ca020c0a980ff03ee0a741d08d00853b0b2c2448265009a020c06692a103fa096c16882370ba618140a981f70d220a742588a57083233ec1ce8d24853b01a402682650106033495080c903fa096c11b85d30c0a0304165815300ce179c36780ff01ba033c024833b1f2a117c1e084cb1d56154c2c58475015a0a7457d8b2f167222c42578b350d7e1064826857b1cad0b460a9826503ee0e8468142cb9da60b2c68d816b1c950b2e13281f702a60e8467e415384ca3b4c0fb921b02d62d52060ced30182143c15c8230818b14cc35b83c10759012e0fe804d04ca096c04180cd25421b3c0fb921b0676012c0bc40c18aae11f4060823110e603140a942319e520dc475441539da6054c22a816b05950306034804d03fa099404180cd2542032412d85e70d9e155c794831f08be0de423e85d301fe3b4c0fb8049029612c47ca81b91d5638dc1188873018a030416b82d11aca317470a8d931c1e06a480e8f9e818303040248555059605c42a9858b05ee31bc72d8da31c8a3334230874c8597397c1658e308463099402681fd0461155e15c855686db0db439b4557854209940268083019a4a8476981f7009248f4062855502a611540b58dd50742397a2aac55505ae0b446c98c5d1c2e1c940b88cb88aab15541658e3118c6365c0b887251981155672f8c6f1b4605c43928ccc88ab3b4c0a98454818b09940268083019a4a842f381fd04b61b3c2eb80ff019e03247698069018a054c20484559a2a0b2c69144098a6609940268083019a4a842f381fd04b61b3c07f80c903ee01a419f815b0d6e0eb675585a515f9054e76982dd05ae0b44686921b1c19031606280c10a12054c39b87930812101c1d283ad083e462c22f84551d320b5c713450f8a1e393c16b8e108a1f0b2c1688e248917076c28792e50915012e04986b7077e012a295ce8108c2320a089cdb908c23152087c08f08be044a043c47f00c6021c0e9810f04063d640778d9a8a4711fc16886910cc1147e368852d201a1ad41e045039d5613fa270c3a709c10f061e091bc87ab0f546d144e180ce12247bc44b18d9e120a24ec4a309f9123e0cf812289070c7c1a6445f8d6e10e627184e1006500fe01f9006886f0efc8d1429d985e0a7461684611a810fce0e6814c81c3392c6cd8d6d18ce164c07043d58022393a1e3c3c70a120e7c72443c79a52142473543b988fe1a4425843a98b62075c17043838b1a1b9a1c0cc4123b217521b5c6070b624372083c08103de041a1b0c4bf0d3d0d7e83586e886a72e445bb856f17410d462df828d0c550cc6754823b06950c76271812281e309b468385f3006203c4066825c86170dac62f42df953e15e453f429990762e4a13cc0e5176909a62a2854313a1096e04180cd04b5012e034804b247508ce26d852a840711fc85c41e3820a131a0f0c47120aa11b20eec5371dd6166421641b5851a16fc8d841b1810209da0d7c28d0415069e14d8602834348bc3588bfa83270cac7fb41278c8e120207ec28d0b7e082a079c6c10ada1b7a044c63b145d016e15e82c50baa32bc31740398afe1ff2010c4d31a9e153423b84a3076213e200ac0f3002a00e41bb837b00b60dcc0108089011e00640138877104e216c43781e7030a215c64c8dfd0291008600b802100d201ac76a817502fa15340a4408986ee0dcc0448927143628cc1b9801506ee28ec01c8a3900b6151c07e8a3f1e2a) (ReplayFast.packedGroup 6 0x7a63218c4283b72eb4371414d95ee19140a641cf8cce1b8c0628fa70d5a1b2c3ca8cf10ac1054e107856282a30c7c14d4129824a30fa089c6af0d660c8c087c1211db61e52085c10b1602043c32189ca821f044c085c13102a6042c0878129039e05445898643139d05460ed8643038e234c4e88667030a05442b486e30d9227320edc9d3163223e40c281510ad22c3436486e30cce076631c8b1c8253043c09441cf84d2190c2a18b18825304a41bc81818c862652094c37914a1043e085815306ee0dec526810f002a2bf2087c01511c6061452781510ad2292a085c1530262042c0878181025207360e38a50825306041bc8129038f190c31a89d4830312e433381810d3d06b62db91c68303199c7d386e30d961c9a094c4b91626274c47c81850686133c22b8639163a199c7ea8b0d0d7e1b543fe87af0f8a3864826855b0aba04a42bb8786821f042c0988377021e06040c5c63505e9060625c86670d3e0c2430885b724b1054e57481530c8626f20a9c3771465053608789d2826304c431d864313ae0ddc52b4131963e043c905410b821604c457b814d0c6a2be20a6cabf02771b2c41441318c82042c0988637163904c633386e30d962b12095c02d1d09044e1bb8a48821f0ddc528410b82162bec31d8af6821718f43208b1e8213027c23840f186ce1592070c449007a483c2b140d586c621ca065c0170872477c01940c58d621aac2af86210dc5030635b809b802e04ea043c01719360e0c371408583de168a037c1f1022101b622582fa80d70e3c33d86e480d319cc78e405f8a7a2f42026c3d909f1009620e8dbc80471a143714017802e017c0118889105a01b444983d100de223200bc05f00460134299882d00da224c012806f111a0de4320888b002e049427887b50c76201444d8f150c12225a00bc0cb00d601a400b817506ee07c4054859d08e901be02680230aa21534042402580be008c026882d00da032c0358069004a005c16d83ed02ea15441bc81f080db0354065806d00d2089c13b860b010d017e8ea8022809b008c8ea802300d601a40bd81431af604940268889111e223429f902904f9008e037806d00d62174429836f00be026c0118ce70a59026e034806b02fa077c0bd881900da0d241bf806f013621a429f80c12322221c897887b207e3c545fa8d3d1e4e203c403865b0cb216043c08f6d07450306434853f0d7e07b440f81df024a01ac036836f1fd206dc42c856110da3c4c5e7874680bf01ac036885306920dfc8eb885d00be46448978327069e1b446738533110e21ec4348f151e4e203c3fe85510c8e194c2bc87af10ca04c443691131766218202fc85d00de01b4035836f01823fa442c881900da01ac365834f06360d241bf836f0a66017c04d855110d2219435f84cd0daa1ff43bc87af0fea0d741ad81fb018a06048ee40c5899a13ac13e83ab07a606140c5812a818331e4011409b80d601b41b7806f18f1021e1bb8314810b032c035806906f207c48e9817c80cf2ecc3588be080c714e4774404d8d7e223a025c6290c5e0bac9084043a43e10cc7534011811e036a007ca9505be2a2a004c0f1009a099404180cd254217b40fe804d04ca096c04180cd2542175c07f80dd1da607dc024806901824b440a684090012019c007841f0022010c0258d1919f630a434880851d9634d2025c41f04be0a747bb8c2518461ea42c983b8808730cc14e8d36802311ec20f80110a12122c2038f770f52012c25580430225012e2998c53053a371a021c3b9095636642308c44801f175c0078d011b66106c2458dce801f0324299851f01ba010c29985a5001e14142438b0b1172106c67a8d328087163c007cd451d4232342848489010a33d2004c04d04ca020c0a680ff03ee00246de800f0b1e3a3a007c265009a020c07f80091d2207dc6de8ed31c920334950814d0a66179c00784851d16012c1cf8e6a801f01a402682650106033495081fd04b6053420480ff001234ec0fb8dbd039a012463f808500c603042f386cf01ba3b4c67a87db1eb21f043a5810b1b0207a466e81a5078e0cec0874009809a0994041814d0812012476992d1018203fc06e81f7001e30ac6258c8318ce31dc03181cd0b26482421283b90f521e947af87db00120fca007c04d04ca020c0a684091da64b4406080ff03ee003c697842508c233f469f8043010a164c043869104061a7c45540879a3638f40b184610e9a331a021c00f009a09940fe8ed30106033495082370c0a021c0e780430d22346c90d8e34810f0534132804d010603349508069019207f412d85e70d9e03fc0fb8cfd067e0312021c00f029a0134132804901064b4407f81cf008634bc90d8e6080871094230847515f5003e042814d0a66013413281fd04b63b4c04180cd25421b3c03485e725a2030406e81f700c6052c0078dc31b3636bc23f8691084a118402184ad1fa2021c3d381d91aae1c446d3809b067606940878178801f05341328ed3018207dc00783a107a9003e1328049009a020c06e80c11da64b44165814d0b2607340a58063010a11fc7ac87c10fb61c7c084800f0e1e1d2c3d28fbb20c606940708cd7198e10941dc40e1809a099476992d101c208c4150826f074238f2070c14d0a66013413281fd010601a406492d101c247b462040e184ca0534299804d0106))) (q (q (ReplayFast.packedGroup 6 0x11541688085810a036a387c907030a2e22386caf515d22bb48588aee8e17349c1dc833e8dc31afc370458980da29621c3c3870e1616241bb894d136e182c31f8ae48e170e1c56e870b0c8626da385c3770b1115ce6508bc917f604d40a0832e870f15cc1c383770c722e74305890a870f15cc1bb83868e0b1c148e746319942050c31847098a86166a382c22d002d1c0e2a791188de7153c37946fb8a9e0e0a37cc26f0d3d196e2d7865a8def1bdc2a2853f14d91bde525853914911bd65a8853f160d1bce0f68bf88c3f18e44d3450d8a1a427a281c61f0a051bc61e3869e8ddf3284927850f245d1bb61ef922f2256143a370c5ad048918c61ef85f70d2218c427f46dd87ba0b5a36cc9b11c3226ca36bcacf15a62b540798acc8d832e641fd8b1c8d530fec61c45f797f632842fb8bc88d4f0fec27443838d920e0a27bc6c309ed13a629e84e88d4714f4776430b8d5e0c2a350c4b908e91a6e01d906c8d2b1b246bb469380da2c82348c4d722c10cf6195833c8d1f0c7c8cf41a78d5a069a345c6bb15ce18ec5704687891e1a0e2a2853f1595198e1bb866286171ad418585608cc7181c331467f8d6e0ed427a91ca8cc7182450644d98d6a136426b82a50671198628e86431355197e06880e885930b2430141378d6a4584191813702360b5a145c24d0515197670c8b648cb71b1c2044659805e1142145c28b041506360c688091fa90a6687082988c931af432440bb817615b45b74657a09a3ba45b54387870e26d431a89b6870f18e43218adc84730e1c46d405780ae08e2328c9ef13d618e45ad464f8c7225b2324c6bf15ad18c626c81cc83b307644e4863713a9076631c864515f1071e0e381d886170c2c3734627931e248a312cfc90db9187e29f8545169518760fe825c8c3718e447e460f8bfe1b2c2a880748b1b17442c64601823a0d3214fc29f05e90f2e0ad83ca8b27137c2c945ff872219c47cb45ef87ba17ba2fec229043600ca2fdc1890bd117e60b7859e8bef16cc2da81368beb12b40e645f192e2248a2f7c5af07ca147a2f4c3d72391165e2cb84ea8bcf12fc25b8c888bcb16c48c345cd9c1206f431545b98cd23e722d2c92b0b3318dc49c4597899e133453e4595822a05ea2c9c6d1237d16460f38b488b1f18dc17a458d89e61ada2c5c04f02f5161e09981cc8b0705ec0fb81788aff15dc23a457d8ade443a2bdc54d00c915de25e84b501b515c606781f08acb274c3228af68abb31a48d780e68ab70e742cb45578062007c11a429985322e0a2aac2090c5914b60ba914309fd14ae26a92348a47135435b451f83120cfa28dc169069d0e2e5a38bbc828f0e2c06d4137828e04da289c4fb09f20f641eb450f89ae06241eb83e10a0114262dd86b10b720f5c27d4505927e036a143c46d050e11c2281cb0d0a722c0226ec5ff0a5d116622c84dc89c33bf42d344dd87d61bb21abc57906ad12c62bc8bb0895f07bc1ae4137826e00ca256c32b23750c760ca831c8957055c01944a3844a04621d6c4dd075909062a88240891f2b1450e83770c8626b222fc54b0dd90bce226862884cb15e440741a58cea19dc06d414d956a2b1a098c24f05e501b6036837106e606040a6806d80da04c40d28643132a190431a8a1d12521b2c42f82f5148e0c24090866707221a7c25e8342834b2944036c06d028609940d2813108be0ddc32181e9038e210c4d6890f0226083c3658c3f044a0864245c189002e0db40ab848e88bf01b40a18265034a229c562848b0d960c7c61f895f044a086400b836d02ae481c1a7845f001205d2132c37904c912761b6833884cb23e43218264890b121461f448b914e29445628143187e257c242c2250432062427d438387061b8a23fc143187d11f608d803288f70c0418380da88bf05a40b78c3f063e0d3c7b981fd08be040c23a847109e60f8400682370246094c0cf84490a25118606681f088bf15440f84317862e0b1a22ac3910cfd004e0a28012834f1ac435a81a6815f03dc0574017802e140a008c017002110e600b851e8813005c22f4407802e10e21c1c01707050f0600b83c08803005c24e4021802e00821f9c0170bc90f5e00b84a2806f005c01b41cb802e072a167c017059d0cf600b833c87ab005c20043c7802e445a156c0170559090600b824083ab005c0ea43b9802e41da1d6c01722c90eae00b8da080eb005c03a43a7802e465a1cfc0171ec90db600b8d2c86c7005c8b9435d802e409a009c01700250d6e00b8ce28687005c5ff433f802e37fa197c01717810c6e00b90c085f7005c92042f7802e3d8a16fc01711950b6e00b8c588373005c0dc42d7802e146a168c01722cd0b2e00b918a854b005c8ad429d802e0cba138c0171ab109be00b8ab884d3005c3b441cd802e3aea06dc01701b500ce00b80328313005c755406d80da06240e6864306e62652132c37906ee234a12fc2710d3d096e2de914a84630c9c1c68bf6839b0dc4036418980da05361b88a5082171584587856280db042c098814d039a01b411881c706ee062a036c0170cce311c224818900da083c1448ab91e0a0bea118c10b026205345288377041e07660ec89d2839b042c0a6813106f60de40e6820f8cce11240c48bb304121aac101c2e9024107ee3658086829b05340fd8641148d07ee1bb81e880db005c06c80cf00d9) (ReplayFast.packedGroup 6 0x1d8a126c06f0c1901ee037807b0c1a497c0ebc3e507ba0b5c0d4c1430671027e1c3806f0f361832037c06f070d01e626c84fe80df01541b883771b3a16dc303848f03ae01e410c8225066601bc0d48adb0eb2063c1f6824d04e60dc41bc83770c0e19841ca83370f223984112800717ba108c04f424d80f209cc1b8839500aa181c24781d700f20ccc10c8d9d044a06a41bb806f15b60de433085b7066e1d640c783ed0f22001c0a6809f80de1124330819f013d0536214841b17bd027e1ca814d0002167459240798c0e0dc402a848f0b6e36741ca837706f2093419c86b50d5e012c3cf83210886112403f8661013e3afc2d181ef034a036c03c81ac88433aa43b8440b834a18aa126c60703ae0dc402a85b71b3a0ddc1bc879f031e1cac099813f006611e4126874104ee1bf4168847483af01546ce824080df16dc0eb8d8d0c5d01561bb8055044e01bc50643bd87f2158208fc3ed0d56063a037c05500de047c175c2270c19047e1998225044e08641b8839506ee1d342db82eb08920ef457e85530cc2047c73d43bd95b60dc4113848f15fe089410c8337072a0ddc00b84650cc2047c0f1c2730841047e05c863b0c7e0a6422f406f80de015203ec77d09fd01be1bb82270eb101561c3806f06720c8c359840b15fe0ddc1bc8371064201f402a87750ec618ac8a6876a80ab0de41bb840b15fe01bc19c832100fa0dc435786b50d66012c224811f06460c943c1805480fb1bf4027807d23d50156247866115fe0e5404f805503c6118414b8ecf0e7618aa0f1c895029b23dc080c63b0c86237204fc4490886017404f84670356036c03cd14d0e8501be1c3842500f20dc41ca806f02da05c413a8afd16a901be205806f06ee01e4212813f0266040457f809b04ee45340af8ecf0aa605f203cc387084a01bc092840b15fe0dc41ca851d0b860b541e283e307b60534099803303e6078c36682071bce01e45f2816d04ea2d5203cc03b00f1078e2058aff084a0dc41bb806f077a147416a83e307b60de409283c5029a04cc01985b10202170c22b83950d9a081c0f98de703c61bf413a8c75205a38e20f1c7690f46078c13b46cd881601bc212837106ee147416a83e3024a0f140a6813315fe0f6c01985b10a6605c43d182e108921b32080c76702011b3657186d50ffa1fec3d78eaf09e21b5a28ec06f0c191096037840b0bee1832080c74b0e5a0bbc397406f88160dc41bb8379084a050c1c383950c0e123c092851d0b6e01bc37e808123d6063c395406f8aa62bf403781110202040c3a18768884b0cd4205837706f210941c386cd0c0e0a3c09f874d08f209343a082770dfa020423a839f08e51d068468315020a11d2212c3350e820e1a20fd0f3084a399420f8e60884b106c2128e6a8c47026c31180910e59102e1c3840b06720c9419186b30d5e1ad41b883770f061d623d2c15f02e91e0e30382d50a921e0c3b1804f0ebb453413b440b870e0dc41bb879f028618342d882d500b20fa489c83b30eb90ef61f88411077a102c17047a381b2033c3978315040209da3cfc3770c0e1d623cec07101ae31ea3bac68105ca1dd417782768e431ad4390479b844e0b523ccc5bd031f063c3ad475d85c203643b14681819a033c34446238d02026c31180d10eb91e4e2de877a85cb0b9418a479184e606aa3c7c27301151d4e04081ef02f902ee05d87528f1715142b247899c3209f40d18b308acb1e3c320864313b107a60f48564878711341e1406f8aa601ba0a6c789029a1e2c571868ba0221b52210cbe71cde108473c451d8a3a1e243c583d109e21ed4402868b0da91e3e4f5864516551e363218641135d1e2e2a2878995aa0e1455b4785915a213442242eb8c5e0bac314478385aa0b6c025477f96be18fc4f6477d8d62497c0c447699cee2f942108e6c8a5706cc295441988322f92190c32105ae063c3b444118822141c1f880d90aa91dee8c9862880ef0b6c8c980768ef300bc3b0477797ca10747364775862a49123b8c5ed0c551db6315876b9d5209da0c8c6c903211da6359875b05ad1d961a08c9b00651d8e14b872e8ec31134929475fa4be0f023aec5bd0e5a035c344475b888e18ba3acc7590c7e18f431d89dc8eb31d64507864516791d66320864313c102ee05d8b8b0ad22dfa3a9c0bb1729117e50c863b142111662a5845f076211623a7c9770ada25d23a6cd9d03511d2e57f809a81eb12f407a846e8e8717cc13b44199cee109c73343ad92ae25844ad8eff12b906ae0d58419083a109c73541ab9cca2f742108e60835316dc1d64001987a2e9c20e81ab00021d0c0d48c9e875b31841d680328e933e741704747884e108471e47439956107465647418b6e22da39fc66503591cf62da85d488332f7c20c8be28e7717b413b473995b636a45f5473785aa0b6c8384735996a1cce43986108e5f000c31545eb95b617ac5f542eb85d60a5a396c62b0c5a024c04d472b80b20fb204bc8a9114222744218823012e228a394cda907851c9677489fa848713c45b1407980f2084e12182128e4701c406b829a817b2f4c20c8bd4817302f405c47218d660f0a38fc7d10f5902e65b88b970af202e205ecb69017a02e238dc2e50d091c661e781dc84671b442a7815b04651c5e19782cb1e051c5636590fb0dc6054c24a8451021600bc0cd47118556)) (q (ReplayFast.packedGroup 6 0x4cc3968edb1f4d043e35786b3021d01ce0d9831f03c601cc0d9860d04a60c7c8ac85030c760bda18ac31f069630fc1b88fab04c10c2e1a085c11de90bde37a85390a8a2c42175c6cb07223e4a172c219080e1d8415242af85e20ba431542758812092c8c4820a84c30d3c126c16304ed092604d80331eba18a4317867b052d01ce0d9831f00e6078e30686cf0cc616dc35b81431b3a13620a8cd5309aa1de40198be1240d04a626c80170d6e3bdc24e41018d96122a039c37906e206cc18f807302021b3c12990d10cc6456432f84990b6e06941cb860301b20542080c0730366128c0948a0d03c609240e086d502021ff2094c073036615740e086d50ffa1ebc094407383660c7c365807304a6198c3399159030b16dc92640738366128c03981e302021ff412641018eb21ebc3e28101030a18fc5ae8b890e1e09820c2c9eb13fe23648268185078a1dbc219800a82031f143d7863b0c8604044f88a0104c31dbc8268433078a002a126cf15049a2e6c31f8a0a849b18ec3218a12841312943c34073836601cc09487b5100a3c5436a86bf13ee18fc5be41298eb228340d98209049a18fc5ae8b77117e04a2126c1b3109227ac09489f4841318ec32189f113f6213c094c27d041204a2124c4a3063e039c0cf824b0ebe188c35881331fed0406080863b0c8606145004241a1f204b41c8877302a5082610c84a3040f101c5f040878616168404383390d5a06dc2b041e383c618ec32189c683c7270431f8af2836706cc0f141ad95b606b2070c0c517c2038489941e3936a18fc56f41b38c76190c4dc41a3836648da091ca0906c1032e59f8645142102ee2b286430c8241344ed407b8aca413403bc1a3166d00965e19017084e0092033c64700cd012e1f890470c51000e001860b000602ec03b837706f2012c37e807f010201ec057c4b908ea32940f0407b80ee0f9c025827504e60ddc1bc86fd0176048c1b88661072a02bc19c8325033601ec103848f0d060e5459281e280f71bf41ca8173112a01ea057c17102da1682025c077000602ec12481230da60dc41ca848f06ee198405784b9070e0ddc1b8820d0356032c0258225066601ba065c335051d02be1c3837906e20e541bb800300ee02ec330848f04920f9c057820d013e06ac2ce84b70d2e1a74065833702ea0fe4000807b80f6078e841878d0c8a23ea065c2770ece18ac31686b30b7a08140498339089e04cc09f80ca82470dc41ca8377000602ec38180770cc209242a7812304e60e1c10681e306721ad43578526840f31c46f18e331aea333c157900a83c7153c0b1852e82b30e9c3784123891e0f9c04f820d070d02ee1c3837106f20ddc00180770176182c330848f03c60e54304820d00960864112833300de47143c8800708e6111c0198273013e154c0ac84df1bd6048c23082f680970ce435a86af0d660c8c192818f24be012c019844300fe0f1c13b876720f6098205dc07706e202ec0b8816d072a09d41038b548177000c305824906e20ddc0018077066e082409f8133066a078c1ca848f070e0834037809f238a02ec2a942098c1619820f1c00306ee182c59d81e3000609041398339064a0924040807f06e20ddc3058077091e19841f38395041209040b580770aa60dc41bb80030492083435a86af0a6109061b8837906ee000c0f1860b00ee123c33083e7072a2104304824102fe05ec04f857108c23c346eb820d13e509061bc837706e20e54001807703c6182c1f3848f0c12198405788410aa62cec10681ab1e1a1a5c34e81751bd60904112833301361482120c05d04ee1d9c39641e380ee000c1b8839506ee04cc09f860b07ce123c0f18171010218243308b3b0413083420f84c301a60364246866904120ab20f1c24906ee01dc0018371072a0f9c247866103c6027c59d820d87e21044018879283c70dc41bb80770492198424783e7027e04cc19b833500060e542998553167602ec0488093049a18b205dc09b137606ac34b869d0ed901de0018077017604de6538240817701dc0a180bb026e09cc19c41378d6604dc92f838681770dc400181430c16123c03b80790d22353c1ca837706f209248b586d31082136409b84fb06721adc29982190b5217043308be105ca02ec201912503e102ee0ba83f9041a0f1405d849b087a225471d87fd10061f743cb85cb085a24041fd89028177097c0f1864701762b8c793824516f2190c4fe42e588ca188412f4079a38a01e203bc0030286182c6a7837706f20dc417282c120ba481c26c824116761824369849d0d6601dc02582eb009e1e92175c571033641fc7ce42e58286210403c42bf84e605d2058c3c704ed02be0578e1301621a7c0d5801f0a0d093634c824d04ee0bbc1028260849b1a5c0d58419137636a2124c609000508060818c888387453418a414d9d9e09da08fc2bf0829027e04f814d0eed01be70f811f07cd000e001806f05d5027e7308bdd0846399a03dcda5074238ca001c09f00060e1a02ac3e50db9000e1bb8371049a16c400183390d6a1abc19183250f05000e12685b100de01541bb837100062fac83882e10d020b947548491038609da001c059066a093403d806f00aa0ddc1b883b307d2119400181c382da168a001c5b10642000c3158201052209dc76785a28007070c001824904150c862d885490eba) (q (ReplayFast.packedGroup 6 0x1e76d8ef10dd5000e1bb806f0c0e01bc1138003063e30fc1b883790076010402880730baa1ac435585b3000e0c541278397077a0d32039c05100de089c02085f70076000c1b88c3f00b20f6c054860b00e502a60ad803701d101ce0548125078a070403940a9960a18cc17b40738daa1ff43d7824280a301bc11380410076000c1bc8371187e01cc30585d50b660904003d0e500a2001c054846d019e436a039c06f0c1601bc1138003187e00ec0208371063e04cc1ed80590bee0de403980af11320cba057c6cb0d6e09042724073844e30fc09980e70496035c0c6404180de00ec30589de807701bc1138003187e0c7c1bc83710b8649443cd85b10c16016403985f707b602bc35c86cb0da204cc13a824b041600ec0b18bc7069100ee148824b03e6012c1e281250f4609dc34481c3056e3b3c7d58105033603741a485a302ca2bf407586d50ffa200c3d7879709e200ec6fb8dd91bda17643bf403b808200ec5d740af80b21adc08a827504964564130820b09ca070c15b81051e1d01ce1138c3f0f3601641b88143026644e40f1873680070dc41bc80030ad60e1c037879b00e60f8c92883db05ae31f40998275024a089c2fb85b10c16000c05781130c5618a43b382910886043c0b081630221043e087808101b5044e324838707c6494413a83c50b62044c23284690892433c105826b0b3e2bf436a82a90ffa1ebc3e284f113ca26fc46b89e723c227a2089c6790cf6182c92890710ece036c040815f021f05340be40af870e01bc3cd807307c649441ed82d718fa089c2fb85b10006154c0b780af0c5211942d1403b8d3600ec10940af8cf6027616885a280e70dc4039404180820ac410a87570e26027431e8463142627ec75289d680f30ed481e407380de089c1c3879b24a2075c0378227070e1e6c00191391dce01cc19c80590e6e0b6c14b867b17d501ce00186af050901be039860906e201e417e837900dd021600c832080df01e408780e7049e03a4087831f00de044c03c80e704960c2c25186d100e611ac7b08e1f0642093c2bb846c80f301cc089810f010a01e409b853306f20c7c0a18c3f09f61214356882702fe00241a5865f00da14fc2a388ba80f3044c0428079073201ca03cc10f010a044c037807300f2070436a87fb1d5e02bc6a981511096084446082990db502be0a18c3f0d220de41528157024612f4057412384be2824057c1f1057d01e60a1869100de043c61f82190b8201e42518379063e1b2c09486b7011e023441384f3164608e2042c0730226043c042853315fa2fe40f681ef094602a4057408580e6044c037810f06f2128c0c18085031e02bc1868122831f02a407b8122810b329c25c86cb0bfe0f24042418380de154c0e3865103061ff440187fb0f5e1f7c75787b9031e07a40e082110c721c345028a11056627d2108cb9f16ea2e3c1598af083d301bc0e3818f021e0c7c3658331042207a431c89f514161b841fd86191c4507a618f86cb17322dd435e827d0d82133428a8125029630fc133834e831f18d432190ad13f1060e36a8f150d7e2dec31a8b7282a318d43218a07142e27e415989c4822701bc59d40e9872e31a205dc54f230501ee24c80a880df01bc1128219022601cc087837900f602ec1b8814300f2054413380e90cd6463413a80cb24bd03a612f8ebf0ef618b476d8004817701ec089810f00de01cc1b882250432099c19b80ba8197197c00240bb864209d40ab84ad236e0d243558c37063201f61d3862a80f7043c08980bb00de089410c807300f60dc40a1807d07d6481c16d8792817731a4073824f01d101ee037833700f5026620383c280f7044c087806f044a0864039837100f6026405d820d04e6191c34b81e9011614cc2a980cb1e4e0dfc2d18169069102ee73883ef06c61e4a04cc26700dd01ee087806f044a099c03d872d0c561aac256407b80e6043c037822506e2083413383790226445410c80911b1e3b6c1a4827302ae0fe4172807b01321e2c0f4409987ce032c04c81e9013e0e6c273407b8a6605a40658bcd0ffa1ebc1f3856503d200040c180bb00f5060e1e783d111f503ae6df8d5d1b222f2c6e68dab1ba6121c07581828197278c06540b184d61a7a037c10f187e0c7c1bc8371022601cc2518143026602c4128824d0642026c13a818f0496082c148857700de433c1f6846c80df1a7c846806f08e90c8601583ed238909d604d818f00650946251831f18d2039c32f824b01360f02126c11306e201cc087831f187e0de42518143026602c40e08275006216fc1268251190909d6089837100e6043c18f8c3f06f2128c0a1813303c61cb40588274849b0494179824c84eb1a5c092827505e717e42d142758382093657e86d50aca1c043c441e39d523b6c833824d069102c6276809b04ea1ab491a844d089600cc125820b05220e5c1a48163016106ce019844d055906c6396809101360bcc019411380e604ec087c07300060e1c0d9810f06e2050c08981b1067106ce03980030a160e1a087c1b30d0e043a0d9c073070e0dc400181b18432199c41486ab0f2a3b6c374410f80e6000c1c3866706e2043c00e802d064616fc39683390c523aa414881250362192436a87fd0f5e06cc568827d0cb906ce32186d88363311c22583c70362036a087c3710006199c0878339027e) (ReplayFast.packedGroup 6 0xf14087815f187e06a40ec8545165906a60928003179a1ff43d784f1122618e44bd415f8006001c313410f878a02f400181010b62184c0af83710b620f1408080bd021e06a461f90bf037a03a600382f301d22bf20dec125000e000c5e687fd0ff61ebc75784f112a649bc5d88f270c8e0bcc5d9874e8353119434b8bea82bf0c7c003800312fa25844c685451e2a1ff43d7904d1dd2260c77a8980821f02f42d8810122721dec5018c3e82072fac064869f1f6e3e72080c47f0179032634b8ebf17d502f61b8804100760e1c16a83c50f32043c2fb8007000625444a2894106721aec2a281250d15025e2a2904c808349441c3403b8076010204ac6410c862442020c00303c500ee04a803b0006025c1c38fc9128a25042a28f270c8e0b5414080411dce146204bc2fd00750256003800312a101e68338e4080e3246c3228968807700ec001807080eb2b6c39f407192960156321890a807700ec02a800700060e1c16a83c5128e25444a289410a7e018e855806280ab01541c3403b835200ec19c404190e62fac14b80d91f3900ee09280070006251c4a891f51289001e1bc837100e23cc401d800700e211ac0ad80e705fa17fc18f86cb00061a3c8d38e091e6607940148205187e136c1bb87951ec21bec0208075097a0a1a03ac003007601c400382fd01ce11ac34791a70bfe0c7c799815b0d96079461f802906ee382410287950df62cec020c4db024a132c140873d097a0f14229809500ea18e44c3897b0082233a03ac9191226231c020c1e709dd001e0388f3106ee060c01d80710bfe1b2c00180070c3a12b4020803b063e1b2c117821f04be024c0a94041808200ec18f8071000e087c11786cb000617fc30e84ad04921e741a786e3229e01d404b8079066e066c1178003017a1bf40b384730dfa2bf40418b2301fe2cb40ec845b043102f60bf8f7303e211cc081824c812f087c1178003028613ec0c480c9104e41f40bf407580761b2c038831f079208bc256821f04920d3c0b2851b02d6154c18f821f045e1b2c0018631020216340649199012e130c0124041800e0cdc01d831f00e2001c36585ff017a010403a81fb004e173c35b414da242042a020c03b000601c42ff80070c3a0102095c6bf05f10106365831f0a36010205ec007010f15442e98500800f01c401d85ff0d96000c61f8143010e001c704825d025600a414083c9038615dc2a98afd029a1bf43aa80bc829b00ec61f814315fa154c365800300e238240a6826302c21b9434c8b54829b00ec61f814315fa154c03885ff000605f47968efd017b0aa434f8647123a247c48a86e1121d001e01d8c3f0266050c08c86cb063e000c1a78165000e070c19880bd065e082c204400780761b2c18f800302220cbc2da8007017b02348cc881d04a1021e01d8c3f028601c42ff8003017a09740958087050102f601d831f187e1b2c1a7816502c21682038c03b02a202f403841379faa153c26e40bd81ce17b47ea407186ee000c30a803b02a204dc038831f1a3a087c11781d509c6053444c407186ee01c401d81510bda04b2038c071066e04da038c13702a200ec18f800302be01c40148019004e347411b4071800618540a8803b063e44b4365834b095a057c05e81370722000c0e6822f00f210dc03890d70cfa06f42a981d708e6277a0dec4af0b460b444ef415f80760c7c0018311026e0544365815f0052006406480d31b3a08dc2e986310536025c0418501098a146c012415f800600ec09b815f0d9617d430a413780760ddc18f8151023230fc0a1813303e61b2c2d781110baa01a41fb813706622bfc1ac865a825730fc0a186cb00060a9413186e5037a04ac78c42a5863e000c24181e502564672148c0d104aa084a130c205065e034412e425f865e10220e4c1c9105d01e62e8807884934944124425185524282126c08b03b1090e048808d0192034418b402b81460d0a013c0270056139211dc9110c6e247a11cd2510375089e16883910dcd0896333835e8433186c46a421589221ba201dc371007506c633381b0842704cc09f8032842321cc14980da837719ec33c80da815f02bc597864513e102be31f863d13b100ee1c381c700761b2405781bb04220ba465a4211838e00ec3648003015e06ec33382e90e65080e001894e838f0ddc0e341ad93721914564403b86ee00ea0c6c63f0c76246a01dc387031a1b1c0d6803b196906b60c686730d8e06b40f9c0030c2906b60d68bea83d3000c4a54055a4a2015416a41e3929619044a141c3841e070a0b1c163124219144b7418d83060e1c2d8818d02a1075e024902f02fd071e001894f0c7e242a0e1c6670b6221cc5f581c30896033426190be838736341408296831b1e546778fa68307000c308416f889232da0b1c63f0c7a24420afcddd0aad05460018612829b19cc0d84137993604b438886730e2902f62db867320e643541dd84e4804b00941d08ac30e8e02f2094c2d108e1048e2e48df48227199c62385770de1044603c85d4810f04cc09f8087193605bc19785a30baa11940a9410f8d660b5c075c3e30ba900ee01d8203015d037635582af072d035e125824f0ec502be1c9812081571b2c1e483c701b612fc0834099813200ca039c62f0c5219ec6c6406f8cb2066a028c0ab033a169a020d0ef0b4500ee38e823b0dc9))))) (q (q (q (ReplayFast.packedGroup 6 0x3b417680e68567116423b42b18d9619cc1298184855f0dcc13042a98a8a291a01dc2a9124a0dc41bb803a8553000c152c641143d017e2b7805e852b163c53142918a8e01b2146c0b304bd0a2e2a8852b1cd10a1e31d8ab285030f440bb42618c8619044cb425f954a18f4531424581fe1312076c00701d9074e2dd81d28487000c34742258c160daa108c5bd0eb5013626b804c840f023c28241fb994e0f5202dc5b100b5074e196828a835f074c3e0417f81b20ea2090c6bf048902ce32080b281bf151c7a94071812a01c2025c0a901be012c2d7860501e2181c2ea8243024202a402580f10c0e24a42d785d5078a24b40bb8015125d05de2a2914682430a7c2d790a307ba04840f285ee824f354c26a8cbf085617ba090cd5309aa0cfa078c04b0c0a05da025c04b06f602a488580df009605dc09d80a081af0e44127917e817b1b8c1fe85a280a3191c8f2404b8152014414f80510152012c06f925105aa16c430983e507ba0b2c05e86cb0d6e06240d78204817b014407880a901be012c13082d507ba0f941e286130b62494405e810302021b5440287d90ff63abc401879703f6081c143828d01ae14ec09040d782fe2a1a05ec2cb017a035c35683d70066438c7fb874901b20d9c39740f180a202a414f804b24a20b541ee83e50bf6037c16580510c2602a42d881af01ae0df2028c0a9009e03c4054804b01be37f402881010206494416a860b07ca0f7449782cb0daa1fec75781270422040449986d50ff63abc497893d001e3e341ce8bd0824f24cc2d884d50a461b2c06e893d0902191c4398e09052103c607880a9009d03c606f832700a202a40258dfd0206494416a860b07ca0f7449789330a7a1b543fd8eaf01e20a0414a877d07ae00cc1b38ff681e324cc1f2925121c6097c07886cb052a24f4093887280a3012c0548225009e01441be42258152012c152837307ca0f74112910a84bf0c9c12f42a7915e22ca12fc4d521c6148c784825f0b660f9414e4261a4a20b542f28260854b1754358855109f10a761eb8c868537134c2a68400851b295c519917514a506be12581ae81af092c169405185aa0f741f292510bf6154414680d7050201447344291877a0d22140c5b10c5e16e44394225a4a217ec2a8829510e61a5c0f185a6809702a4025829f0152012c027c60b0b49012e05482810dee02a4140810301be012c1b9804f04220b541e28291044a1b52148c0a90502040c06f804b06e6013c10882d5078a1b543fe87af1dd22a1c31e8a5c850f2aac31e8a64809f02a4025837305aa0f14027828102061bdc36a8287044b200c3cb86f7044a292453c8a5b1b5a29d2143c1030daa1ff43fd8eaf0f5e3ba4543817f15110a0600a804a809f0b541e2804b06e616c492880df01520a04305804f04c717348bf849904772f1c03e422596a218f459442118bfe08920bfc63d166645d4575412194c215f447240d790e61a64163404b8096035a081c6bf0d7a2a0a06bc0a9221502be0ad854f02f5013e37b80628097037c05480d700960e341be404b81ae013c16a83c50b62037c054804b2272040c30580af02b604840ad86d122b23bd4135826d0e9215c411d41038b621734081815b22b2048635a8c7281af035c06f86cb024205de054820481af013c2d882d501be02a40bb83c50c26035c1938bf7015f2bf40574177809e0b541e285b10152182c14085cd020645fc06f410395fa018a027c0a906fa05fc16a80a90bc60f1406f838d009e182c1438b4f0a9e09b4912404f81be0c9c16a91390152178c309804f0dee037c16a80a90bc644e41938613009e05fc1c68262809f16c4928815b1dea0f042a78103009e078c0bb417f815205fc1be40d781ae45fc143417f85aa02a42f183c50b62037c1938211229a0a9c148860b04d63b3c5fb908b02fe1b2c29980ae85230b5410885b101be0c9c89c80a9078a0c442e68699206a3e5c0ec853300c5084606f832705aa02a41e282110c162fdc87c82878dee02be0e086d50ffa1ebc057421181be184c10886671f2d084630985b123c6084406f832705aa44e42e6903504c614cc2d0426385aa0f140548062842349440f181ef0421018e496892f00c624f2087c10f133109861f283dd0e2d09461ee84f8849b04541c0424982fe49940ba423b82ea09dc19d867e846f056c2a78ed6843309b40bd420794b22ab45448a6b0a762a7a0d6c2070359081610289a70c8a29a2105c9570a7e25ca103c63f0c7a26ba102c63d0c7e265a0fdca9d0c7a298208cc23b0c8a193a05ec29d017904068b18547223d02be05781191dd20402022c449008a054a0f9c03d051a081a0f2c28d06a241c433a844e81bf02a449280a90c16037a0f1c1ef074d076634e914d09c1070e489864512c503c60d982db080e03c20ded14301f605e2080c101166906a631f899482bf11245d982e10d0212440f041198c7e043e774899a820302bc3228724817b1adc291877d0e920a5406c872e81530ddc1bc8007017a0c7c05486cf0b5e181461f83710baa34741da80e9113e084a074c25706b2032e5e3917c815302f400380a90baa16d42d98003187e0464099821304c2032a054c37102a2043c1e280bd000e04040af8c3f035214cc0de83db01522bf425c8bf901d205841488302815304640544037806e0e5a0dec0bd0202) (ReplayFast.packedGroup 6 0x124c2db835120ca147c1eb811a81a3170c0028610818f00142e1861481831b3c164834a812319044954005802a001202ec6d10a9e0742002c37b000901362f385a6800b000c2e18005009a1b3c129805d012202140c580b3830a19dc33a80a481630aac22a80a585a2036c23d80a3020d024600182b280bb013402e8609036101760268609000602cc57f82530d9e061433a805d012211ec13b40918102069202ec04d0006001430480b304a61b3c0c286750cee2bfc256827318820fcc1248447219609a4238404d800a170c306804d010a017415780910006062a04bc4b906120dcc171834902ae025c13b816b02ce2fe204bc3f3058a1d44238409183c6448202ec003000a170c306804d0122099c136818b00061bdc184805d0aa6170c1b980970d5a0d1c0be817b036e09fc3958bfd001e048c744409786e6093c001830900ba0aec1b9824b049e170c0428577012e11243b280a508e1025e127857704960c2400180970066029406380b0812f09fc83282490cd209a4063409186e603043568003000a1bdc2e1860d0612013402e818b02061b543fd8eaf0ffa1ebc042809102ae0d241bf8be1001e1b7c04b8588818312b41b980030206001437b85c30c1a0c24026805d0daa1fec75787fd0f5e02140c580918612024413b808100fe0e9c1a89065006502460018217044209cc62083f30eca0924832844703e2191c07a83c50b2e0e2c53d405d8b8602142ff82c0809b000c159800580060174367860904a6030415682870aa201340e980910126034406983731bbe0e5c20780050c05074e2a8804d04a61b3c256850907e60b4c17e8397064e074c28786b685fb036417890a885a7094c5a1917d065217a2143c5c306e6425c57f81010d9e12b40c2823b0c8e003c7928286855b000c1589094847713541a0842b07ae11f20d8c0032129030600180b280bb170c30681b1073206c42e1860d0006040c08086d50ffa1f1416980c10476099c136824f049601740c540c186e6030211dc00306120ab413b808100fe08ec0c542ad800609cc31a82f505220dcc15642d380061b543fe87c5061217fc1b980c1058307140c540c19aa621ac410887710b64784437405d80ba0dcc060405d814a05041f0805c8183062406086ab057e00cc1eb819317c2067a15fc3d920ca111c39440c181820aee1958157238103060c4803301820f6483284471b521c8211dc37304760ca407e423b8312144c0b58349112208ea156c21707e60f5c0ab81750a4a0d22148c21107b2111c15d8472838b15dc64e41b18b86183418480030076085c1108267036215441b981a3031615443be82b9239213e409a8ac105820ab20d8c5c3038a1b2c03684ad0c8218d45308a5d05ea29941fd81b109d2297a0e2c641057d02de1cb80b6832b024417f4159838a11c4049844302b102ee64e846b188e0f1a04dc6b1013606545fe4089888e00ca038c48d219501562e1805505f2001c0448a27052201c4169805505f2022417e8373000e289c1c380bb14461afc36a88050fb20ba45118a2523f2079c46f42d380aa0be40038a2105fa015417c80070b860054247828114450226044837305f9022602a82f9000e01c41c382d301110bf602a82f9000e0b5a17cc951000628c2172c1bb2495015602a828d8006190c1bb890a80ab170c02a82e5144e28942b6828d0d760bde5e8839d101d0b961728533124a01c41c3863b0c8628bc4c884b9194e0c245fc82f383c61a7a172cbcd0ffa1ebc02a8a2500e20e1c2e1863b0c8628bc4c884b9194e0a5424782af00be078c51085510b4d0a362a3848e80ab0154146837112490a36001805506e60b5a101c203145d015602a828d000618ec4a7428d8112015602a828d06ee2492146c38700e2000c02a828d144e0a841728a21070e0ba62248bb485cb150c5e68805100e1f643c088df221e286c42a885103ce15d41c2859b1e4e10c41d1405586fa000c02a42db8892487c30842d78c862642033c0671e4d0b4e25c8fa70e4e3272157c4b921cd0a5625c8665216632d2146cca70972112423880a305860e9c34f428b9332017c4ce410f932a26641e8810e83d318ec32189a6812f29ec8568a8880a348a40288e7480e3190415280031285017e1e880968077012c01d805f00e2000c4b44071809600ec531805f80e20a2c0f482af0076012c14686bb15022a5c11f805e8517191401d804b05160dcc4d0428b83d200ec025828b051b0a3414a813b154d0a2e157803b00962a0451e838514a214fc5e6880f0ffa15e43d78a8d22260a2c53941e9809600ec0f48a28855f01c401d804b0c8a00544d042a98496456205dc01506f900ee01d807186ee000c025807080770abc32080bb0076012c08082a9057e1b2c03688e514c229740f386bf17a21b542b487fd100a297c3a287d909aa2ed4286859b024a129427f8a6907660f240e78450857f04044728a6b14c229740f39128855f005413040bb8c820afc01d804b0176218c307828c8177190415f85510176012c5358a4714ba1aec29f86d5055e1fec0d18a351d5e12c452f42bf81760ace32082a994b6291c1408a5c817700ec02582b30c8202ec1548a5a8177190401d854f02b608cc49582bf0796117434a8eb501750afe52d8a6b14be291c21f8bcc807300e45e642b78d9606ec37140ed98d2)) (q (ReplayFast.packedGroup 6 0x4472009c019127a01dc00c80130a8e2f343fe87af01aa24e431c890881ab001449a86d10b6203541938b4f1e9a2fdc35b82ed125a132c3028def050503562d8815b0c0a098c00e8031006d01de0de80198032182c0d28ab3002600640d2854700ee0c9c5fb837f1e4e191c06a80b880ef004c00c860700ee069405cc61f05e901de04a815b0b621d8c0bf80e307e231e200cc013034a0014552860900323b4400286091542151c5538bcd100a1f643fd8eaf03fa447403b80b9064e2fdc1bf80f3151902e604a815b02ba02e203bca6300ee15b406f40b984ea01fc09c817503be07ac384849b02b100660098005034a2a9c55286090a8e3b445e688050fb208fc6518a8c8027151c0098019017218140e086d510061fec3ef8eaf0f7224f449789371f1a0fec2b7837f02fa0a8a05cc005126a0066009860b0031010e3ec80ca8033004c3048547000a070436a880500322a9c5398497150100662a381c10daa20143ec8005154e006453180df0ade19144fa401980320ba488e40198a8e07040028aa705320bda009c1bd034a006430382530d9e151c8b786d5100a1f643fd8eaf000a2e845bb83531f1a125c09780df06fe2d7426584d1167a441c8bb834b00862e2411d8329002500662a381a522de1b544028a87003229e424b8ab2803302e40d2820b028203c4114821b053e2ed422682cb00660f5c871801906f902e60d28a870416151c8b786d5100a1f643fd87b90172085c06f8221046a29e47fa8226846b005c31c82f4844f2df45af8497174508865a08b35168a461459c4217940227ec50991851431082e0028aa483d3014c89e414189aa0f7c8958c8722360a740a081e8836f181c2bd8016834b069431f899e802f16c41ef8573225608a40c48017057e0f5a0d2c1a5036d07f60028dfd14e507a6222800a834b1a34002820b0c7e18cc4d082f5034a17940fe8204834b18cc17a8547094a0ac408186d5100a1f642cd85470daa200c37f80050c7e2684252863f0d1a06941d08205246207a2105c0050c7e268430384a50a8e18fc4d48bcd100a1f642cd87fb1d5e1a340cf839d1b7507f6118809503e31e6401985fd07c60b520f4c5b117d62ecc2198bd71339079e2b784971fea205c3dd87d7019507460fe85cc82bb006c017815d006f00dc1ad41cb8b6e1082000c95f000223320dac3db07c60b2a0d8c6cf05f9062e25c8557217611d402982e303090606890844e82db0c7c8a4416b84b20e5a0b3c1e30b45044e40a839d0a6903e61bf816a81db036c1d390b70aa90176194805c819f11040a94081819e110c25981e0804b03e4134808106c20f9c6d48024819715bc2ad8f8c817712dc8a0408582da09142d3404384a647c48be8165008613e202ec2170369010e0a083d909ea0b2c0e5805c8053092c0658fc68033055c18e40058086006401480050b8602ec11a882b06f211fc042803a8177000c02180050c8620fa02ec2532259010e02180ed000a06040c580050086017438181e880bb01742e18005008637f40c580bb01ae07a488e846b022502ee86186350c8623444cf89a903ce1aec5e8856d133a136c2c2405d8086062c2e180051bfa0174861864303d2265432185c3000a37f488e816701ae15dc05d416793522f343fe87af05160dd403383851325017602e86f30c19025619482a88087010c1bc8095000a170c31a863b0c86001c0018923122a2484463891f06e20b6c4868357122d04f6105853912b1043e38583b901d1010e02181670086074400286f702061b543fe87af0dee190c087412f9f1a15bc1bf915d0255046e53c863f1331010e04a81b1073207c449789290a7e025400285c31266010c49b83fb09d204bc26a86350b09010e0f88933125e1afc36a87fd0f8a06c4002813d012a046c31a86431272010c4ce411b8236438c1be41f1836202541cc81d1000a190c4ca81f1133a268c4cf86a7133507c631a809509aa16120e8c6090361046e26a823b023643dc21583d68237135411d811b064e1c2a09ec005027a060203ac075243d06063218908827b02540d880050c1246b408081030daa1ff43ee813d0302190c4cd8995133e268c2d583fb0b9613a41e28c87133906068d6810102061b5440287d90ff61ee440187df0f2e1ff40c086430b8a266c4ca899f13463a941fd8121094e177c1e6842e830346b4080813d078a171c88d8c8709961ab40c087c503e2074420b86430ad2266a0e8ca7f03a22a620f8ca7d151e074678581210e0e003a0dec93b036f18fc48441b1800a07a20d2ca870c7e266a0cfc9a30c7e2aaa0c9c64b05e90256002818b000602520c5c00504c103d6003800301e9061636782cb06960d3412b84aa82fb145c0b5c23d22b90126024907d01fe11d2091c1bd02f5041e162847481a31b2c11340c78976028c1838106817f0b9406d4091833e064a002c377017e001406880c70c6a24e414a8090817f0ddc05f40f58d761afc4c040bf800a031c41585c301ea02fc091861102d624a449690c3127a2f3431a87fd12721ebc2db86651766017c498416b8bfe11ac33685770df102fe0ad854d08ee184405f840d06520b2c14d83d70b1503d600280f502cf24a449782811259048e002809081eb0014063882b01a20244798892f1266040449e86bf0daa15bc79287fb101e191c3dc837f076e) (ReplayFast.packedGroup 6 0xf6c0da83e3008901fe0ba852d001212641a4407380720934009802500e608b4025407380660fa40ab8583200101766748d891d1238bc7058047021a07e2022c03302ae12b48ce834c808716d410e85d4807b1ac48518188807300940028934804b004c00a80248053038c05b40258052182c009802900720c240028a8114a200f40218aa70d9617fc1e4860f00e6182401283428087298c528853f179a1ff43fd87af0f72444c5398551235a0dcc0d18a8d230a1824550403d800a00a454080130072294429f86bf0c12031c1578aa10c8e0b7c1fd8aa7179a200c3ef85e1047a025a01cc0290c16004c0028a81152e00e4531803d00860dec4764043800a2a0435f853d0daa20143ec85910d2500f635f853d0daa20143ec856f1ea6294201cc00500522a0454b8013061200e455386cb0bfe18240e28aa114a20bd438386e080731afc29e86d5100a1f643fd8eaf019500a6021805d002600a411186070072012c2b98043008a055452b8a79156600f41e28176807b1b2c30382230baa1acc01e40458dee011402ec2f50c662a1a022cbcd0ffa1ebc0aa8a5714f23ba41e285d50b52064c0908aaa8087004c0148223009615cc01c86f7018e181c081805d0b62089415b90a5078a0f6c01986d502ae0dec3fe88030ff601143d787df0f720214021807f150d021632b8a7a80ff1bdc081804315064334326837f069208f42ee86a509d629b2021cee914ea29248c28a6e807b0dec17582d106e611b4120914f0dc500e601e8a87007a00e42a98afd002600a404281550446012c303822500fe0f145a981c10daa1ff402187af209a2daa042c03d00722bf4009802902aa2f343fd8eaf0ffa1ebc111804b00ba16c411290a5078a0f6c019808509d613c4265812517c20dcc1bd8090810b088c0258607169a1934021838a80ff1b2c02e85b1044a42940da83db03e61adc0198ed9023a08641b7404380ba16c45f090a5080d00f600980290446012c35f803d0072154c57e80130052181c111800500860f1411285d50b520d5453c8a570daa0f4c40187df15560bd409083fb0caa37b482b85de808729e40bb8a56807b00e457e86bf0daa200c3cb87fd0f5e00f42a9801300520554303805d0b62089485283c507b600cc774815700862d64584831316c1015e2d890a503e5010e3658115043212b201ec03915fa00f435d86d5100a1fec7578043153900f601e80290c0e1aec01c8afd0daa201402b8a7514a6125c54c40578daa1fec75790c914e213340788633163500f60098029044a0f1430386bb00722bf401e86d50ffa1ebc7748b57160615bc2b3403d802600e457e864d06e6433450a91808073004c01482230ae6012a014c029000a097a014c0130052031c01c803d212e004c3678253016500f60028aa5007a0adc0aa403d800a2a9c5528aa1150229440028a73099a03c201cc0130052183405881d2805300145288a9715022a943068029154e0ac40aa40298d8615bc78d40218c021ada009c005002600a42a7815b004224d416782370096035c0d085930c260e0c2ea80a101a90086014815b002608cc2a780050ea600f417d8593004207b4050817903fa29445468aa7024a151401c4021812a056c2a787030076008402b403d802600a40ad854f007a01fc01e80130052056c2a7803b012a021402b4021846e008201ec0130052153c2c980f3046e0342014c029234a004c01e84b9235600a401e8013097202bc890403d837a00a6014860b000a2684528803d0c8a298a039c5ff015500f60028a81002600a425c911d073229cc0bb83c50d42488489091192356110c0b981e904d2093c1824029840a004c01e807301e600f408d802901730bd431980b88237004c079803d235a1bdc85787fb0f72181c097811b0c7e2a1c52b8a93230a2aaa08dc995133a266c8c289a2807b00f410240718aa217ec0c48250807b03cc009860701f200f408d8071025f26a431f8ab280e31bdc85787fb0f7204bc54380b9155601c4549918514ad04be85787fd0f8a18fc31982f50b62020403882e1133a10cc26785590af2266a07cc5510dd903ce0028aa50c7e2682078c6bf0a7e1b543fd87b910061f7c1fd90cd0c9a145407c85e081af18140ad900107c606d48ac82570be610e206ad1d9024502be0f780d51f6e404c7f180ae81ab07bc0f0869f216e0d7406180af869205a42cf4085846e164c010407f83da47ec0bc824701090086010815b0a9e0e04057807f006610e41d8807681a30254010854f01a248948fd81ed0701034603f803307b601de13985d480cb152c032407383da01ca01ed0fb06f900a62d88449007a2f840bf908f052e3634014407381a2168a038c5b102bd00663dc8514802f16c416a844900e5004e00b80131251005e00b860b002606a452b4017802600145284013802624cc00981a5000a2a5c3058a9c8027069400980171276242409d9126802f006430580190026069400b86070172025411880d7052e1794838819107e207c49168c78802f069405c80130d9601c41c68327069a052c0d292390a8e2a1c35f86d50ff61ee400c801714f230e41fd819e80e3069405c8547034a2a1c35f86d50ffa1ebc00c8013056216c439c80170aa629e40bb827d078a049416a827300e61e3c0388248802f005c1024019800a069455280130276))) (q (q (ReplayFast.packedGroup 6 0x2b6406c81b116da069c1dc836d00a613fc000846103162cea006c009000600640058377063e0ce40a786cf06e201d412c9291001a014c2bf8b3a80170024003801900120c7c0098d1d001616bc18f821f06e203a2005c00900321b3c005831f04260ed419b80032001002e004800700120c7c0098339045e087c1b880190b5e1b3c005843b0e460302005c0190d9e004c004831f067216bc1b8837702d600840e68437196e277c18f8339045e0dc41bc85af06ee1b3c2e981cb004a10dc0054025863e0ce435b81d5045e0dc41bc8377039a439403d8020803300241bc802500120cdc00480a900310096004801906ee0c7c19c8025005a00dc10f822f00e2000c2c1814b027a03d400186d503861ff43fd87af0f7200ac322895512d61aa44b2403780064464309402d80120c7c00c83390b9e002418f8019000e009401680370672087c117807100060ddc1b8853301ea1b542f887fd0ff61ebc3dc81c30056191431c895512d625944b683fb230a074461c89670296102406e8348805700ac4884037863e0ce4117837106ee174c91086a1031e07a40b780810f320602016c151001100ae487891322262452012c02b001200640038025063e0ce4117821f06ee0dc40018afd03ae160c0ab83f9065e00b435683450ac2184c2e9803702323e9403c820d23c610cc5aa81f71f32022c1d64037809215fc2308248805b002418f83390006160c0ab81cd045e0ddc0eb8007043e0dc424e8f5d08e6184c016834b02da126439882e2805b1fc430e91fd08c22d52015c0090032001c2a98025863e0ce4117821f06e2000c0c48ddd09f600f40ab81cc803f00144bf89851316044c4bc401983060022009c00906ee00240028003123618fc4c4400980260dec0048019003e153c0ad8025026e47cc8ac40258032001401289350c0a0094004801f0026001449a801901a2056c2a785af0d9e019485280d7043a160c13f831b006d007e0028025126a006430280250012006449d801f08aa0aac06d81ef013a02da00fc01306e6009449d8019003e18f4495802b000a24d42d78013214a00b400480250032004c49d863d1256400416282b908ea12ec0028025126a16bc319840b127100b62d785d307b606d40c2833f093203a42038ed901060e24019402b804a00240f78005126a00642d78013214a020c49e8929125e007c49685370d9e175c01580cb0702066c0bd802d0086400401982c5010a0ae41d2830f077e24c482f857900b900b62d786cf0ba606d408780d4805705a42ce80291a3a06d40839000803f00140048025126a16bc0098551024e428c3778071125600c40f28598803300140048025126a00642a7815b046e37f42c983810246025a00cc0ab004a002400c892d126e24bc362892907f6004c00f86cb079204ec2ff826f01b624e40f783610b5a4484323892b0bb61c7c889401f815600240128929125e0064496893707f6004c1b9801f224224ac1e7919b03b9007e00481ef004a24f449b86c507f6007c49583cf222607743d9849b0fbe0b8c2cf90b102d224e48d983491c1201f200fc0090a6e44640048013004a12e417181ef127a24dc362816923660d24704807d127242c43f187bd230a24c40a980cf01861be200cc009004a004c309860f06e6184c2a88937023e24f4494892f07f60ebc4988019072e2f1c17887351d2a194c49c4019927a24bc4988579017609bc726839b1cdd003e32684cd07f61b147748efb03ba1ecc3d6858109521e5c3ef8eaf0f7210bc05a8dbb1ffe1452004c01306f6004c00a80390012181401c8009001e154c0128101125224bc4998013054224dc1fd804f0d9617fc1b98019003a00b401885b5043a0ca402191390292104c08885771d1a337c0cd9151094e360c031803f190100660048025007224bc4948101001e24dc02786cb0d8a0fec49685531266004c00c801f1256128438c401f8bfe1b2c0154019899a0f140228ee9003e1eb40a58018809f24b449981e71279003e01c80090c0a00940048013001e17fc3658039009e24ac09d8598809f0f7c015400f8072004c007821d249e012a015c02b0afd00f604a807e801f004c1b98039004a00244998929126e004c039804b0ba6173c116892b094200f4048804f127a040449987390132003c2644091805e04d414e809080e724f4080857307be08b4382813507ae0a4449c8073001e09e43b240738ca63c92004c01300720024194821d004a02ac12b80fd016224ea031c329043a028c15e80db04aa444200fc5e3024500260098015007202ac2d786cf004a004c05980c7126624a40808063001224ac2608073003e1504496401f803e1304367892b126624ec49484a507ee0ecc1738e97127210d419e893080131b3c2d790a501aa40043678009095a0524024824908c215c413490cb08de2b6c04540098d9e09642f980090116032c0a48583015e092206ac3db0066055c08a812280c7009403180d1925618f449d4063804a00e405580c70166018a065c1570b29018e499893b125212940808063078a400405883c50bd600d40078e931d3e107456c8c00818f154c059c0ab004a24ec05980b78c7a24aa059c039002600f4012827b07be13fc1eb8291016318cc49c40af8ae20802055c0250c25025e2c185d4812b11840b4825d22e102161628472808b) (ReplayFast.packedGroup 6 0x4e00885a300a61244003805900a6004c00885a3005e03840ce81cf022e16842a88ce502923104082801d02a60b640134059805e0dc40098011039e03142d081170aa20e043064053805e031409686e30dd21ab42b08cf10c5500be00980110b4600bc89084b300461ab42b080530dd20d9466840538022168c01784b3000e16840098171022e0ffc02982ef0aa2310413b80368047016c011402f802600442d1802f0dc6124402c810a805f168c2d086ad0abe001c01790fc80b3004402d86e3040e1a12017c55104fd004e00986ad037e1582009c013032e000414240138dce0dd40178001002500be2b186e30022016c2d18491005e02f42248ce4805f073c0a64027858e0df2008c001004e004402c8011005e009a02cc007039e1b8c356855f0ac203941c980d901ca07ec0f6806e805f326c33784ae8023009c37386e90d5a19bc338856103de0042013c60d004e158c2af86ad0dce0d94142402780b21b8c37486ad0ac233c4439802706ca0d7a013c1ed000e03641c7819b005e1144013837c80b3002424a80590d0a07bc11c40598cf60e1a029c0e122421a12027cbfb009500c625f82de801300240124027801e00da00dc001143d002692880090972006c1798027003600242d884b9217e182c77e40278b620ad4715401ba2420026004801b045208bc01b401b80ca494400d869f03c6168c00dc5b10baa032434b8873097e002402c80650c16009c00d91e304e23e9c0508071033647bc19c837c8013002430580831d8603ec2d140098012182c02740278c160ddc01b4009a4a2002434b81668013182c032860500a616c48f1887317d61a7c1b082711f4e0024064844f015a175415c8f230666009c35b40098b6201948f1887306c209c47d386050c163824029841524a22f6400485d303fe0ae47da8099080e00c42b091790da5002600485b117b2154488140098b6201948f19251001230ec138835d10e5002661d859f0d2e2fac1cf80650c0a182c2cf869710e63e9c2d080530b62478c20a829300e60324004809e80e73ac4439829317b23b041f485b124a217547da802700610026000800880cb0194039801d06e20ddc03c407386e21a64439800300e616c46c785d507660fa41bb855103b101ce34c8bea80a7014c032c60b006d014e02980030a9e019456c81f70b4d0196285800306e21814029822b0b6249440dc820d072a174c2a78009013e2502029c54f0b6217541b8837900a61a5c0648bd90a51014e2d8837124a242fc00183770b4e07640f780ec806b00d4029806500e1014e22484ed059a061c31680530cd60e9c2bb810880cb00d4032838721f618241b9837500e612d425e869d0d2e326c0a381310aed01ce23881e101ee463a01ac03508920192038c371006d01961b880e4806b0d9c2b14017802e00d2005c4cf0015018e0008a2e80c3026c5d9405d8c7601241bb863f0c762684001818c80b71b8c17886e6803f000451080031289003e00785b10049003e1118bfb003e088c00782c70002017402d8195070e0a24052405d8002088c5fd85d5001e00542a98afd058e016c303916b0c161d9c13b805d01fe131a02ec003145e28ac01f8045144e0fec2528e8c80b7016c01284431ffa2faa02dc22317f6007e02d8024801f088c2ea82c30602017400f80d300c2018c1e28bfb0c16181c001801508e22bf410a800e803f088c5fd860708f60054001801e801f00045178a2b007e2884518800f0089018e1b980010e4d0186161812880bb0c1c13583010c16181c04982b500ba1cbc0dd862a80bb182c303805d092a1c6a02ec01506e6181c02e802706020d7a02ec2230dc6175423480610baa024c02e81b5070d01761a5838680a706640d940518002252a027c001128101360008a208093000451440458002288a01fc03f0087000450e403f8002000c4a0403d845602a201cc093089a0a7201bc001124900c60ea83aa805b182c015c001000e2492014c0010c120de4492402780021b4a012c001070d00860008a2a803314f4874401786ea11240538016802703341c9400b8ffa1fec3e28eaf00a100267e48950800b0334398400180020024002800b18d10016000800900060014418831f0126023c00c80131a3a158c01340138012000400983770042054200cc009000600040028013106211fc0a1808680270024003800100120de4002800306ee466432f882700262074202401380060ddc1b8814303910026004801300320002009c001000a21e4928801501710026000882b00260022010cca70f090026000882b000a21e430380010012007e049808d0dee040c42f886b10ce1b543fe88030f5e1e5c88988631c3a11cc24d83c51d4a21f200cc82b0002004e002860b10f10026000801324a232840048000802700040028878801b1afc876400b800e197a004c8af054e18dc4624001800200240058c6901ce0dc4003816a8017000436880090486039c0ad83711e32001c014400180320004302800a8003002c00c80090006001c367831f0002049409f81330286007c1dc828f001a00c412b912d069605940b081b10099003600480030032002c0a1800706f2049400f8213086e488401d83770aad00060058019001200140018379000e1b3c18f837106720ddc03a814f0aae0034896834b07f20b8c1cb8eb30d2e)) (q (ReplayFast.packedGroup 5 0x3c543fe863d0f5e006c00b8211063500560068011002a192457e86d50ffa1ebc00bc02d001a001c011804d00c6010c02284a522263bac351801b078a005c0134015a4a216c400c8011005a184c009831b0032096c1b486e6802708a401440118026003400a8046801b0034007c37b0022003c01a4011800218fc0038990801f00640008829070d003602e800f002200640038001006e0134013838700aa133c72380490df616c4022837d00861bdc12686bf00d6003403087fb02ee1ee41e280770c0e05d4010814b22d1017600380010036015402f8048801f000400740198d9600641bd800f80aa001c024800f006d006600c800700ba019c004820480cf001c02e86cb054a28a202fc0090c7a018a02ec01900be391c355800700ce017433386291f1e110c1e3803680bb0174031406780321b2c003800900c600dc00780658c7e2642030c1ef017d017e3658386806b001c0314019803e00d400c863d000e006a01ac015000e00d4023c0070091006600a8007009200640038035805a018a00cc06f0d960e1c02f84570c2e005401a80070d921ae436a87fd0f5e1f14022827d1dd2011c00c86a31d4e127c104405f8d5a2f8201ac6c915f900c683e91430ba900a6075804a8033001c0134015802a001c01180710002170c036800700aa00640268f07008a0e1c014837b004219041fd801b09d200c401340198b8601b42a38007006e00041c3864107a20a0400d80451916009c82687b5100a3c54010860900e1005600c8061009a010c14080450002018402183870056006402680230a8618ec03186430c822f3400d87fd0f5e017c0138067002a00d44d5406180020a3200cc00100aa0de400080551e0e00ac1c386170046011429e856f142a2f3432388050fb2019450e80df0036051400c80271936018200cc53d179a20143ec856f01be1fec3dc8a15101e0b7435d84f70032461478d83f50f41019629e8bcd100a1f643fd87b90ffa1f1450a856f101e0b7435d84cb09aa04ac288802709123eb43518065194501c631d806280df001c011401d800e0072034c0930111019607781ae80b7001c05040198d7e006202ccca101f1014e0008942806300d4107402f8002251a015c00105f1009e0008a24801f088c007804a80470004513401da4ae096a009c6070055004600880690049004601380110b46326c0188c9b0022168c37d80130046007435686cb0abe158467f860d02ea2b6407f81f50ba9007664d80110b461bec009801d0dce016c06d80ff00020e4c87f87a4804700442d1801d0d56031401140278dd21b8c3568561025a33c4355862b070d0076246849103b5) (q (ReplayFast.packedGroup 4 0x1940314009a4a2015c0078225078a413400f4007800600fc00385470045001e00280110012001c02540098012004400682030b62000c01f80230056007c2528bcd00161324007856f006900260089251000a06dc00280110b62013c003c2230359001601b8003802200fc0018007007a009405480410b6208bc10f802b0d76005400f85450daa1fec75781c700b6181400485d306e20e547e486251f4a083432388731b1a03342308031013e06ac2a9800520ca01a42c38dea802b001c0158003002202a410f822f008200f40c483710c623f240b1800302860dc4003802b0152087c012803d1f4a174c01c84fd178a003c2998265005d0046008828d002201541bd82d68027006c0018052802301240018050801f009c00080031291003600380370b62004c00a800d005a003c0038019049a49440088023009a018c01085431e2a1ff440287af0fb200a401d83c500ee010c00b84a5003a166c01981df1bd500ee3fe87af0a8600b40038063209a18f47748027003600d664580448053001c0068023009a150c00880211e2a1ff43d7800f043644ac01d83c5002e41346458026802b00440068019000e005478484cb006e008c02680212256150c78a83c52049005600a800d005a49442d880110032001c01b8023009a018c01080130a86) (ReplayFast.packedGroup 1 0x80050022182c1c38003000e018c31e8012800f001c002801100b20044006802b00220014001803f0012151400f40098d761b543fe87af0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31962 : (runProg 6 (evenMask 217) (s31962,get4 s31962 0) p31962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h60 h64 h76 h79 h94 h96 h100 h111 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s31962 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z5289,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z6878 u111 111),Z1787,Z1787⟩,⟨Z2659,Z7612,Z2659,Z2659⟩⟩,⟨⟨(R u76 Z184 76),(R Z4298 u26 26),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1046,(R Z5384 u26 26),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z7018,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2872,Z7802,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z368 71),Z5023,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1209,(R Z5666 u100 100),Z1209,Z1209⟩,⟨(R (R Z2188 u110 110) u122 122),Z7197,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3337⟩,⟨⟨Z599,(R Z5164 u20 20),Z599,Z599⟩,⟨(R u32 Z1555 32),Z5815,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2420,Z7378,Z2420,Z2420⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4060 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,(R (R Z5317 u26 26) u27 27),Z902,Z902⟩,⟨Z1825,Z6900,Z1825,Z1825⟩,⟨Z2757,Z7668,Z2757,Z2757⟩⟩,⟨⟨Z288,(R Z4472 u100 100),Z288,Z288⟩,⟨Z1076,(R Z5403 u26 26),Z1076,Z1076⟩,⟨Z2041,Z7061,Z2041,Z2041⟩,⟨(R u57 Z2939 57),(R Z7847 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5070 u20 20),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z5697 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,Z7244,Z2225,Z2225⟩,Z3390⟩,⟨⟨Z650,(R Z5202 u26 26),Z650,Z650⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5861,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z7441 u111 111),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4196 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z5336 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,Z6928,Z1899,Z1899⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7707,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4692,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R (R Z5444 u27 27) u100 100),Z1114,Z1114⟩,⟨(R Z2077 u100 100),Z7117,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5090 u20 20) u27 27) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1384,Z5744,Z1384,Z1384⟩,⟨Z2253,Z7278,Z2253,Z2253⟩,Z3449⟩,⟨⟨(R u94 Z686 94),Z5229,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u65 Z1704 65),Z6773,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,(R Z7471 u111 111),Z2556,Z2556⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4270 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z5366 u26 26),Z969,Z969⟩,⟨Z1937,Z6978,Z1937,Z1937⟩,⟨Z2850,Z7769,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z336 7),(R Z4938 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z5498 u27 27),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z7157,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3255⟩,⟨⟨(R u76 Z573 76),(R (R Z5137 u20 20) u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5782,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7326,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3503⟩,⟨⟨(R u32 Z761 32),Z5265,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1756,Z6850,Z1756,Z1756⟩,⟨(R Z2638 u52 52),Z7518,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5297,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z6886,Z1791,Z1791⟩,⟨(R u116 Z2699 116),Z7622,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4322 u27 27) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R Z5389 u26 26),Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R Z7024 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2876,(R Z7812 u111 111),Z2876,Z2876⟩⟩,⟨⟨Z387,(R (R Z5057 u20 20) u26 26),Z387,Z387⟩,⟨Z1221,(R Z5671 u100 100),Z1221,Z1221⟩,⟨Z2198,Z7211,Z2198,Z2198⟩,Z3355⟩,⟨⟨Z615,(R Z5180 u20 20),Z615,Z615⟩,⟨(R Z1579 u27 27),Z5825,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2427,(R Z7392 u111 111),Z2427,Z2427⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4126 u20 20) u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,(R (R Z5321 u26 26) u27 27),Z906,Z906⟩,⟨Z1833,Z6909,Z1833,Z1833⟩,⟨(R (R Z2766 u118 118) u125 125),Z7674,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z294,(R Z4500 u100 100),Z294,Z294⟩,⟨Z1082,(R Z5408 u26 26),Z1082,Z1082⟩,⟨Z2049,Z7073,Z2049,Z2049⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z458,(R (R (R Z5076 u20 20) u26 26) u100 100),Z458,Z458⟩,⟨(R u121 Z1276 121),Z5708,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2237 u111 111),Z7260,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3417⟩,⟨⟨Z654,(R Z5207 u26 26),Z654,Z654⟩,⟨(R u1 Z1666 1),Z6716,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z7455,Z2507,Z2507⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z944,(R (R Z5353 u26 26) u100 100),Z944,Z944⟩,⟨Z1905,Z6938,Z1905,Z1905⟩,⟨Z2826,Z7713,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4905 u20 20) u26 26),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R Z5461 u27 27),Z1129,Z1129⟩,⟨(R Z2082 u100 100),Z7122,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z3056 121)⟩,⟨⟨Z491,(R (R Z5094 u20 20) u27 27),Z491,Z491⟩,⟨(R Z1388 u92 92),Z5754,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2264 u12 12),(R Z7287 u111 111),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3458⟩,⟨⟨(R Z700 u110 110),(R Z5247 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1715,Z6788,Z1715,Z1715⟩,⟨(R u54 Z2579 54),(R Z7476 u111 111),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4278 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,(R Z5370 u26 26),Z1002,Z1002⟩,⟨Z1957,Z6986,Z1957,Z1957⟩,⟨Z2854,Z7776,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z340 7),(R Z4944 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5526 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,(R Z7167 u111 111),Z2151,Z2151⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u76 Z579 76),(R Z5142 u20 20),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1484,Z5793,Z1484,Z1484⟩,⟨Z2402,Z7337,Z2402,Z2402⟩,Z3519⟩,⟨⟨(R Z780 u12 12),Z5270,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1760 u100 100),Z6856,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2644 116),Z7540,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),Z5302,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1814 u100 100),Z6890,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u116 (R Z2716 u100 100) 116) u124 124),Z7636,(R (R u116 (R Z2716 u100 100) 116) u124 124),(R (R u116 (R Z2716 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4342 u27 27),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1062,(R Z5393 u26 26),Z1062,Z1062⟩,⟨(R u71 Z2013 71),Z7042,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z7826,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z415 65),(R Z5062 u20 20),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u96 96),(R Z5677 u100 100),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2210,Z7232,Z2210,Z2210⟩,Z3373⟩,⟨⟨Z623,(R (R Z5193 u26 26) u27 27),Z623,Z623⟩,⟨Z1597,Z5840,Z1597,Z1597⟩,⟨Z2463,Z7419,Z2463,Z2463⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4168 u20 20),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,(R (R Z5326 u26 26) u27 27),Z911,Z911⟩,⟨(R Z1843 u52 52),Z6913,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2771 u125 125),Z7684,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z298,Z4543,Z298,Z298⟩,⟨(R u54 Z1095 54),(R Z5414 u26 26),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2055,Z7077,Z2055,Z2055⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z467 76),(R (R Z5080 u20 20) u26 26),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1282,Z5717,Z1282,Z1282⟩,⟨(R Z2241 u111 111),Z7266,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3425⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5212 u27 27),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6732,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z7462,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4253 u26 26) u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,(R (R Z5357 u26 26) u100 100),Z950,Z950⟩,⟨Z1920,Z6942,Z1920,Z1920⟩,⟨Z2834,Z7718,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z325 71),(R Z4921 u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5467 u27 27),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z7139,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z5101 u20 20) u27 27),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1392 u92 92),Z5758,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u76 Z2281 76),Z7296,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3472⟩,⟨⟨(R u7 Z714 7),(R Z5251 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z6823,Z1726,Z1726⟩,⟨Z2596,Z7482,Z2596,Z2596⟩,Z3757⟩⟩,⟨⟨⟨Z141,(R Z4285 u26 26),Z141,Z141⟩,⟨(R u116 Z1009 116),(R Z5375 u26 26),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7001,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2860,Z7782,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z344 7),(R Z4948 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),Z5573,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7182,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R u76 Z587 76),(R Z5147 u20 20),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5799,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2408,Z7348,Z2408,Z2408⟩,Z3545⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5274,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1764 u100 100),Z6863,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2648 116),Z7553,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3911 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z892,Z5311,Z892,Z892⟩,⟨Z1819,Z6895,Z1819,Z1819⟩,⟨(R u54 Z2723 54),Z7654,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z268,(R Z4356 u27 27),Z268,Z268⟩,⟨Z1072,(R Z5398 u26 26),Z1072,Z1072⟩,⟨(R Z2024 u111 111),Z7053,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u116 Z2911 116),Z7836,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5066 u20 20),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1234 u96 96),(R Z5687 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2217,Z7240,Z2217,Z2217⟩,Z3384⟩,⟨⟨Z644,(R Z5198 u26 26),Z644,Z644⟩,⟨(R (R Z1604 u79 79) u96 96),Z5853,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2479 u64 64),Z7436,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4187 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,(R Z5332 u26 26),Z915,Z915⟩,⟨Z1893,Z6923,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7701,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4595,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u94 Z1107 94),(R Z5423 u27 27),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2070,Z7107,Z2070,Z2070⟩,Z3018⟩,⟨⟨(R u76 Z477 76),(R (R Z5084 u20 20) u26 26),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5729,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u60 Z2245 60),Z7272,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3441⟩,⟨⟨Z680,(R Z5219 u27 27),Z680,Z680⟩,⟨(R u65 Z1698 65),Z6758,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z7467,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4258 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R (R Z5362 u26 26) u100 100),Z961,Z961⟩,⟨Z1925,Z6955,Z1925,Z1925⟩,⟨Z2842,Z7723,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z332 71),Z4931,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R Z5484 u27 27),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z7146,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3231⟩,⟨⟨(R u76 Z523 76),(R (R Z5129 u20 20) u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1461,Z5773,Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z7301,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3495⟩,⟨⟨(R u7 Z722 7),Z5258,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z6834,Z1743,Z1743⟩,⟨Z2632,Z7497,Z2632,Z2632⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4292 u26 26),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1023,(R Z5379 u26 26),Z1023,Z1023⟩,⟨(R u7 Z1981 7),Z7010,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2865,(R Z7788 u111 111),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z364 71),(R Z4996 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1191 32),(R Z5659 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7193,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3325⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5151 u20 20),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5806,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2413,Z7366,Z2413,Z2413⟩,Z3591⟩,⟨⟨(R u1 Z823 1),Z5281,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1771,Z6870,Z1771,Z1771⟩,⟨Z2655,Z7572,Z2655,Z2655⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z5291,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z6880,Z1788,Z1788⟩,⟨Z2665,Z7618,Z2665,Z2665⟩⟩,⟨⟨(R Z190 u100 100),(R Z4299 u26 26),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1047,(R Z5385 u26 26),Z1047,Z1047⟩,⟨(R u7 Z1992 7),Z7021,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2873,Z7803,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z369 71),Z5042,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,(R Z5667 u100 100),Z1212,Z1212⟩,⟨Z2189,Z7198,Z2189,Z2189⟩,Z3351⟩,⟨⟨Z602,(R Z5171 u20 20),Z602,Z602⟩,⟨(R u32 Z1556 32),Z5817,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2423,Z7379,Z2423,Z2423⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4076 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,(R (R Z5318 u26 26) u27 27),Z903,Z903⟩,⟨Z1827,Z6902,Z1827,Z1827⟩,⟨Z2758,Z7669,Z2758,Z2758⟩⟩,⟨⟨Z289,(R Z4484 u100 100),Z289,Z289⟩,⟨Z1077,(R Z5404 u26 26),Z1077,Z1077⟩,⟨Z2042,Z7062,Z2042,Z2042⟩,⟨(R u57 Z2941 57),(R Z7850 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,(R Z5072 u20 20),Z436,Z436⟩,⟨(R u121 Z1270 121),(R Z5698 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z7247,Z2230,Z2230⟩,Z3412⟩,⟨⟨(R Z651 u79 79),(R Z5203 u26 26),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5867,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z7443,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4208 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5337 u26 26),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1900,Z6934,Z1900,Z1900⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7708,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4696,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1116 94),(R (R Z5447 u27 27) u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2078 u100 100),Z7119,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u76 Z482 76),(R (R Z5091 u20 20) u27 27),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1385,Z5747,Z1385,Z1385⟩,⟨(R u60 Z2254 60),Z7279,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3451⟩,⟨⟨Z689,Z5230,Z689,Z689⟩,⟨Z1706,Z6785,Z1706,Z1706⟩,⟨Z2560,Z7473,Z2560,Z2560⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4272 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z997,(R Z5367 u26 26),Z997,Z997⟩,⟨(R u54 Z1940 54),Z6981,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2851,Z7770,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4940 u26 26) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z5502 u27 27),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),Z7158,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u76 Z574 76),(R Z5138 u20 20),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u94 Z1475 94),Z5783,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7328,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3505⟩,⟨⟨(R u32 Z772 32),Z5267,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1757,Z6851,Z1757,Z1757⟩,⟨(R u116 Z2640 116),Z7531,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,Z5298,Z859,Z859⟩,⟨Z1802,Z6887,Z1802,Z1802⟩,⟨(R u116 Z2705 116),(R Z7627 u111 111),(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4326 u27 27),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R Z5390 u26 26),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z7026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2877,Z7818,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5058 u20 20) u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R Z5673 u100 100),Z1224,Z1224⟩,⟨Z2200,Z7221,Z2200,Z2200⟩,Z3357⟩,⟨⟨Z618,(R Z5182 u20 20),Z618,Z618⟩,⟨Z1590,Z5831,Z1590,Z1590⟩,⟨Z2454,Z7402,Z2454,Z2454⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4128 u20 20) u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R (R Z5322 u26 26) u27 27),Z908,Z908⟩,⟨Z1836,Z6910,Z1836,Z1836⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7675 u111 111),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z295,(R Z4501 u100 100),Z295,Z295⟩,⟨(R u54 Z1083 54),(R Z5409 u26 26),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2052,Z7074,Z2052,Z2052⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5077 u20 20) u26 26),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 Z1277 121),Z5711,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u111 111),Z7261,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3418⟩,⟨⟨Z657,(R Z5208 u27 27),Z657,Z657⟩,⟨(R u1 Z1669 1),Z6722,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2509 57),Z7457,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4236,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z945,(R (R Z5354 u26 26) u100 100),Z945,Z945⟩,⟨Z1911,Z6939,Z1911,Z1911⟩,⟨Z2827,Z7714,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4906 u20 20) u27 27),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R Z5464 u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z7123,Z2083,Z2083⟩,(R u121 Z3057 121)⟩,⟨⟨Z493,(R (R Z5096 u20 20) u27 27),Z493,Z493⟩,⟨(R Z1389 u92 92),Z5755,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2269,Z7293,Z2269,Z2269⟩,Z3469⟩,⟨⟨(R u7 Z707 7),(R Z5248 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1717,Z6789,Z1717,Z1717⟩,⟨(R (R Z2584 u52 52) u58 58),Z7478,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4280 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 Z1003 116),(R Z5372 u26 26),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1963,Z6987,Z1963,Z1963⟩,⟨Z2855,Z7777,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z341 7),(R Z4945 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z5533,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7173,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u76 Z581 76),(R Z5143 u20 20),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1485,Z5795,Z1485,Z1485⟩,⟨Z2403,Z7339,Z2403,Z2403⟩,Z3521⟩,⟨⟨(R u76 Z795 76),Z5271,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1761 u100 100),Z6857,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2645 116),Z7546,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5304,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1815 u100 100),Z6892,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R u116 (R Z2717 u100 100) 116) u124 124),Z7637,(R (R u116 (R Z2717 u100 100) 116) u124 124),(R (R u116 (R Z2717 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4346 u27 27),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,(R Z5394 u26 26),Z1064,Z1064⟩,⟨(R u71 Z2016 71),Z7044,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u54 Z2894 54),(R Z7827 u111 111),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5063 u20 20),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1231,(R Z5681 u100 100),Z1231,Z1231⟩,⟨Z2212,Z7234,Z2212,Z2212⟩,Z3375⟩,⟨⟨Z625,(R Z5194 u26 26),Z625,Z625⟩,⟨(R (R Z1600 u79 79) u96 96),Z5842,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2472,Z7423,Z2472,Z2472⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4172 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z912,(R (R Z5328 u26 26) u100 100),Z912,Z912⟩,⟨Z1871,Z6916,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7697,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4544,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,(R Z5416 u26 26),Z1103,Z1103⟩,⟨Z2058,Z7078,Z2058,Z2058⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z469 76),(R (R Z5081 u20 20) u26 26),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u94 Z1319 94),Z5720,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2242,Z7267,Z2242,Z2242⟩,Z3427⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5214 u27 27),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6733,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z7463,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4254 u26 26) u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z952,(R (R Z5358 u26 26) u100 100),Z952,Z952⟩,⟨Z1921,(R Z6943 u111 111),Z1921,Z1921⟩,⟨Z2836,Z7719,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z326 71),(R Z4925 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5468 u27 27),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),Z7141,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3069 u124 124)⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5105 u20 20),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1393,Z5760,Z1393,Z1393⟩,⟨(R (R Z2289 u100 100) u124 124),Z7298,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3488⟩,⟨⟨(R u7 Z716 7),(R Z5252 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1727,Z6831,Z1727,Z1727⟩,⟨(R u116 Z2602 116),(R Z7483 u111 111),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4286 u26 26),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 Z1012 116),(R Z5376 u26 26),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7003,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2862,Z7783,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z361 71),(R Z4949 u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,Z5574,Z1177,Z1177⟩,⟨Z2164,Z7184,Z2164,Z2164⟩,Z3321⟩,⟨⟨(R u76 Z590 76),(R Z5148 u20 20),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5802,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2409,Z7349,Z2409,Z2409⟩,Z3546⟩,⟨⟨Z811,Z5277,Z811,Z811⟩,⟨Z1765,Z6864,Z1765,Z1765⟩,⟨(R u116 Z2649 116),(R Z7554 u111 111),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3927 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,(R (R Z5313 u26 26) u27 27),Z894,Z894⟩,⟨Z1820,Z6896,Z1820,Z1820⟩,⟨(R u54 Z2729 54),Z7656,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z269,(R Z4358 u27 27),Z269,Z269⟩,⟨Z1073,(R Z5399 u26 26),Z1073,Z1073⟩,⟨Z2030,Z7056,Z2030,Z2030⟩,⟨Z2914,(R Z7837 u111 111),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z427 65),(R Z5067 u20 20),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5689 u100 100),Z1235,Z1235⟩,⟨Z2219,Z7241,Z2219,Z2219⟩,Z3385⟩,⟨⟨(R Z646 u79 79),(R Z5199 u26 26),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5854,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7437,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4189 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z916,(R Z5333 u26 26),Z916,Z916⟩,⟨Z1894,Z6924,Z1894,Z1894⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7702 u111 111),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4596,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,(R Z5425 u27 27),Z1108,Z1108⟩,⟨Z2071,Z7109,Z2071,Z2071⟩,(R u60 (R u57 Z3019 57) 60)⟩,⟨⟨(R u76 Z478 76),(R (R Z5085 u20 20) u26 26),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1378,Z5739,Z1378,Z1378⟩,⟨Z2247,Z7273,Z2247,Z2247⟩,Z3443⟩,⟨⟨(R u94 Z681 94),(R Z5221 u27 27),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u65 Z1700 65),Z6760,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z7468,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4260 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z964,(R Z5363 u26 26),Z964,Z964⟩,⟨Z1928,Z6965,Z1928,Z1928⟩,⟨Z2843,Z7726,Z2843,Z2843⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4933,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1148 7),(R Z5487 u27 27),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),Z7152,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z529 76),(R (R Z5130 u20 20) u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5775,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7302,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R u7 Z723 7),Z5260,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z6835,Z1744,Z1744⟩,⟨(R Z2634 u52 52),Z7506,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4294 u26 26),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1025,(R Z5381 u26 26),Z1025,Z1025⟩,⟨(R u7 Z1984 7),Z7012,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2866,(R Z7791 u111 111),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z365 71),Z5006,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1197 32),(R Z5660 u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7194,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3326⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5153 u20 20),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5807,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2414,(R Z7367 u111 111),Z2414,Z2414⟩,Z3593⟩,⟨⟨(R u1 Z830 1),Z5282,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1773,(R Z6871 u111 111),Z1773,Z1773⟩,⟨Z2656,Z7582,Z2656,Z2656⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z5292,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,Z6884,Z1789,Z1789⟩,⟨(R u116 Z2693 116),Z7619,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4300 u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1048,(R Z5386 u26 26),Z1048,Z1048⟩,⟨(R u7 Z1993 7),Z7022,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2874,Z7804,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z370 71),Z5043,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1215,(R Z5668 u100 100),Z1215,Z1215⟩,⟨Z2194,Z7206,Z2194,Z2194⟩,Z3352⟩,⟨⟨Z609,(R Z5172 u20 20),Z609,Z609⟩,⟨(R u32 Z1557 32),Z5818,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2425,Z7383,Z2425,Z2425⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4108,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R (R Z5319 u26 26) u27 27),Z904,Z904⟩,⟨Z1829,Z6906,Z1829,Z1829⟩,⟨Z2761,Z7672,Z2761,Z2761⟩⟩,⟨⟨Z292,(R Z4487 u100 100),Z292,Z292⟩,⟨Z1079,(R Z5405 u26 26),Z1079,Z1079⟩,⟨Z2047,Z7064,Z2047,Z2047⟩,(R u57 Z2945 57)⟩,⟨⟨Z440,(R (R (R Z5073 u20 20) u26 26) u27 27),Z440,Z440⟩,⟨(R u121 Z1271 121),(R Z5701 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z7257,Z2235,Z2235⟩,Z3413⟩,⟨⟨Z652,(R Z5204 u26 26),Z652,Z652⟩,⟨Z1659,Z6713,Z1659,Z1659⟩,⟨(R (R Z2505 u111 111) u128 128),Z7453,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4212,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5339 u26 26),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1902,Z6935,Z1902,Z1902⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7711,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4712,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1119 94),(R (R Z5448 u27 27) u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2079 u100 100),Z7120,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z3032 57)⟩,⟨⟨Z484,(R (R Z5092 u20 20) u27 27),Z484,Z484⟩,⟨Z1386,Z5751,Z1386,Z1386⟩,⟨(R u60 Z2256 60),(R Z7284 u111 111),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3452⟩,⟨⟨(R u94 Z692 94),Z5231,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1712,Z6786,Z1712,Z1712⟩,⟨(R u54 Z2567 54),Z7474,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4274 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,(R Z5368 u26 26),Z999,Z999⟩,⟨Z1951,Z6984,Z1951,Z1951⟩,⟨Z2852,Z7771,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z338 7),(R Z4941 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z5503 u27 27),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2131,Z7159,Z2131,Z2131⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u76 Z576 76),(R Z5139 u20 20),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u94 Z1476 94),Z5790,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7332,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3506⟩,⟨⟨Z773,Z5268,Z773,Z773⟩,⟨Z1758,Z6852,Z1758,Z1758⟩,⟨(R u116 Z2642 116),Z7533,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z5299,Z864,Z864⟩,⟨Z1805,Z6888,Z1805,Z1805⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),Z7634,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4330 u27 27),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,(R Z5391 u26 26),Z1056,Z1056⟩,⟨(R u71 Z2007 71),(R Z7028 u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,Z7823,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R Z5059 u20 20),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1227,(R Z5674 u100 100),Z1227,Z1227⟩,⟨Z2206,Z7227,Z2206,Z2206⟩,Z3359⟩,⟨⟨Z620,(R Z5186 u20 20),Z620,Z620⟩,⟨Z1592,Z5836,Z1592,Z1592⟩,⟨Z2459,Z7405,Z2459,Z2459⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4130 u20 20) u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R (R Z5323 u26 26) u27 27),Z909,Z909⟩,⟨(R Z1839 u52 52),Z6911,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7677,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4532,Z296,Z296⟩,⟨(R u54 Z1086 54),(R Z5411 u26 26),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2053,Z7075,Z2053,Z2053⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z462 u12 12),(R (R Z5078 u20 20) u26 26),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),Z5713,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,(R Z7262 u111 111),Z2239,Z2239⟩,Z3422⟩,⟨⟨Z663,(R (R Z5210 u27 27) u100 100),Z663,Z663⟩,⟨(R u1 Z1672 1),Z6725,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z7458 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4240,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z947,(R (R Z5355 u26 26) u100 100),Z947,Z947⟩,⟨Z1914,Z6940,Z1914,Z1914⟩,⟨Z2830,(R Z7715 u111 111),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z321 71),(R Z4915 u20 20),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5465 u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z7127,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5098 u20 20) u27 27),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1390 u92 92),Z5756,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2272 76),Z7294,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3470⟩,⟨⟨(R u7 Z710 7),(R Z5249 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,Z6800,Z1720,Z1720⟩,⟨(R u116 Z2589 116),Z7479,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4282 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 Z1006 116),(R Z5373 u26 26),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6988,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2856,Z7778,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z342 7),(R Z4946 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),Z5553,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7177,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3317⟩,⟨⟨(R u76 Z583 76),(R Z5144 u20 20),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1487,Z5796,Z1487,Z1487⟩,⟨Z2404,Z7346,Z2404,Z2404⟩,Z3522⟩,⟨⟨(R u76 Z797 76),Z5272,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1762 u100 100),Z6858,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2646 116),Z7548,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z890 u20 20) u26 26),Z5307,(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨(R Z1816 u100 100),Z6893,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R u116 (R Z2718 u100 100) 116) u124 124),Z7638,(R (R u116 (R Z2718 u100 100) 116) u124 124),(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩⟩,⟨⟨Z247,(R Z4348 u27 27),Z247,Z247⟩,⟨Z1067,(R Z5396 u26 26),Z1067,Z1067⟩,⟨(R u71 Z2019 71),Z7047,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7831 u111 111),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5064 u20 20),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),(R Z5682 u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2213,Z7237,Z2213,Z2213⟩,Z3378⟩,⟨⟨Z632,(R (R Z5196 u26 26) u100 100),Z632,Z632⟩,⟨(R (R Z1602 u79 79) u96 96),Z5846,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7428,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3653⟩⟩,⟨⟨⟨Z35,(R Z4176 u20 20),Z35,Z35⟩,⟨Z913,(R Z5329 u26 26),Z913,Z913⟩,⟨Z1879,Z6917,Z1879,Z1879⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7698,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4556,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u94 Z1104 94),(R (R Z5419 u27 27) u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2059,Z7089,Z2059,Z2059⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z470 76),(R (R Z5082 u20 20) u26 26),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u94 Z1320 94),Z5722,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2243,(R Z7269 u111 111),Z2243,Z2243⟩,Z3428⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5216 u27 27),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z6742,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z7464,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4255 u26 26) u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,(R (R Z5359 u26 26) u100 100),Z954,Z954⟩,⟨Z1923,Z6945,Z1923,Z1923⟩,⟨Z2838,(R Z7720 u111 111),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z328 71),Z4926,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5472 u27 27),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),(R Z7142 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u60 (R (R Z3092 u52 52) u58 58) 60) u64 64)⟩,⟨⟨(R Z519 u27 27),(R (R Z5127 u20 20) u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1447,Z5761,Z1447,Z1447⟩,⟨Z2295,Z7299,Z2295,Z2295⟩,Z3489⟩,⟨⟨(R u7 Z719 7),(R Z5254 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z6832,Z1729,Z1729⟩,⟨(R (R Z2611 u118 118) u122 122),Z7485,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3759⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4287 u26 26),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 Z1015 116),(R Z5377 u26 26),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7005,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2863,(R Z7784 u111 111),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z362 71),(R Z4951 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5576,Z1182,Z1182⟩,⟨Z2171,(R Z7185 u111 111),Z2171,Z2171⟩,Z3322⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5149 u20 20),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5803,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2411,Z7362,Z2411,Z2411⟩,Z3550⟩,⟨⟨(R u1 Z814 1),Z5279,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,Z6865,Z1767,Z1767⟩,⟨Z2651,(R Z7561 u111 111),Z2651,Z2651⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R (R (R Z5315 u26 26) u27 27) u100 100),Z897,Z897⟩,⟨Z1822,Z6897,Z1822,Z1822⟩,⟨Z2735,Z7661,Z2735,Z2735⟩⟩,⟨⟨Z270,(R Z4376 u100 100),Z270,Z270⟩,⟨Z1074,(R Z5400 u26 26),Z1074,Z1074⟩,⟨Z2032,Z7059,Z2032,Z2032⟩,⟨(R u116 Z2923 116),Z7839,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5068 u20 20),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R Z5694 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2223,Z7242,Z2223,Z2223⟩,Z3386⟩,⟨⟨(R Z647 u79 79),(R Z5200 u26 26),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5857,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2498,Z7438,Z2498,Z2498⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4190 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z5334 u26 26),Z917,Z917⟩,⟨Z1895,Z6925,Z1895,Z1895⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7705,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4619,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u94 Z1110 94),(R Z5427 u27 27),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2072,Z7111,Z2072,Z2072⟩,(R u60 (R u57 Z3020 57) 60)⟩,⟨⟨(R u76 Z479 76),(R (R Z5087 u20 20) u26 26),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1379,Z5740,Z1379,Z1379⟩,⟨(R u60 Z2248 60),Z7274,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3445⟩,⟨⟨Z683,(R Z5223 u100 100),Z683,Z683⟩,⟨(R u65 Z1701 65),Z6764,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z7469,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3722⟩⟩,⟨⟨⟨Z87,(R (R Z4266 u26 26) u100 100),Z87,Z87⟩,⟨Z966,(R Z5364 u26 26),Z966,Z966⟩,⟨Z1931,Z6971,Z1931,Z1931⟩,⟨Z2848,(R Z7727 u111 111),Z2848,Z2848⟩⟩,⟨⟨Z334,Z4934,Z334,Z334⟩,⟨(R u7 Z1149 7),(R Z5495 u27 27),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),Z7153,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z535,(R (R Z5131 u20 20) u100 100),Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),Z5776,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7303,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R u7 Z725 7),Z5262,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z6848,Z1746,Z1746⟩,⟨(R Z2635 u52 52),Z7508,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3776⟩⟩,⟨⟨⟨Z179,(R Z4296 u26 26),Z179,Z179⟩,⟨Z1032,(R Z5382 u26 26),Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z7016,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2868,Z7798,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z366 71),Z5008,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1202 32),(R Z5663 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2186 u122 122),Z7195,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3328⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5156 u20 20),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5808,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2415,Z7371,Z2415,Z2415⟩,Z3610⟩,⟨⟨(R u65 Z840 65),Z5284,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,Z6873,Z1777,Z1777⟩,⟨Z2657,Z7599,Z2657,Z2657⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z5294,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z6885,Z1790,Z1790⟩,⟨(R u116 Z2696 116),(R Z7620 u111 111),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4310 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z5387 u26 26),Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z7023,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2875,Z7808,Z2875,Z2875⟩⟩,⟨⟨Z386,Z5044,Z386,Z386⟩,⟨Z1220,(R Z5669 u100 100),Z1220,Z1220⟩,⟨Z2196,Z7209,Z2196,Z2196⟩,Z3353⟩,⟨⟨Z611,(R Z5174 u20 20),Z611,Z611⟩,⟨(R u32 Z1562 32),Z5820,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2426,Z7384,Z2426,Z2426⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4124 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z905,(R (R Z5320 u26 26) u27 27),Z905,Z905⟩,⟨Z1831,Z6908,Z1831,Z1831⟩,⟨Z2764,Z7673,Z2764,Z2764⟩⟩,⟨⟨Z293,(R Z4492 u100 100),Z293,Z293⟩,⟨(R u54 Z1080 54),(R Z5407 u26 26),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2048,Z7070,Z2048,Z2048⟩,(R u57 Z2947 57)⟩,⟨⟨Z447,(R (R Z5074 u20 20) u26 26),Z447,Z447⟩,⟨(R u121 Z1274 121),(R Z5704 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2236 u111 111),Z7259,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3415⟩,⟨⟨Z653,(R Z5205 u26 26),Z653,Z653⟩,⟨(R u1 Z1663 1),Z6715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7454,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4220,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z943 u27 27),(R (R Z5352 u26 26) u100 100),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1903,Z6937,Z1903,Z1903⟩,⟨Z2825,Z7712,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4904 u20 20),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R (R Z5453 u27 27) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2081 u100 100),Z7121,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3055 121)⟩,⟨⟨Z486,(R (R Z5093 u20 20) u27 27),Z486,Z486⟩,⟨Z1387,Z5753,Z1387,Z1387⟩,⟨(R u60 Z2259 60),Z7286,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3454⟩,⟨⟨(R u94 Z695 94),Z5232,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1714,Z6787,Z1714,Z1714⟩,⟨Z2570,Z7475,Z2570,Z2570⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4276 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 Z1000 116),(R Z5369 u26 26),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1954,Z6985,Z1954,Z1954⟩,⟨Z2853,Z7772,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z339 7),(R Z4942 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5507 u27 27),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z7162,Z2136,Z2136⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u76 Z577 76),(R Z5140 u20 20),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u94 Z1481 94),Z5791,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7336,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3517⟩,⟨⟨(R u32 Z774 32),Z5269,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1759 u100 100),(R Z6853 u111 111),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2643 116),Z7535,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z5300,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1813 u100 100),Z6889,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7635,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4334 u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,(R Z5392 u26 26),Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R Z7031 u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u54 Z2881 54),(R Z7824 u111 111),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5061 u20 20) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u96 96),(R Z5676 u100 100),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2207,Z7229,Z2207,Z2207⟩,Z3372⟩,⟨⟨Z621,(R Z5189 u20 20),Z621,Z621⟩,⟨Z1594,Z5839,Z1594,Z1594⟩,⟨Z2461,Z7417,Z2461,Z2461⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4136 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,(R (R Z5324 u26 26) u27 27),Z910,Z910⟩,⟨(R Z1842 u52 52),Z6912,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7682 u111 111),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z297,Z4540,Z297,Z297⟩,⟨Z1088,(R Z5412 u26 26),Z1088,Z1088⟩,⟨Z2054,Z7076,Z2054,Z2054⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z5079 u20 20) u26 26),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u121 Z1280 121),Z5714,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u111 111),Z7265,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3424⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5211 u27 27),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),Z6727,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z7461,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4244,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z948,(R (R Z5356 u26 26) u100 100),Z948,Z948⟩,⟨Z1919,Z6941,Z1919,Z1919⟩,⟨Z2831,Z7717,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z322 71),(R Z4917 u20 20),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z5466 u27 27),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z7137,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z515 u12 12),(R (R Z5099 u20 20) u27 27),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1391 u92 92),Z5757,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u76 Z2275 76),Z7295,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3471⟩,⟨⟨(R u7 Z713 7),(R Z5250 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z6812,Z1723,Z1723⟩,⟨(R u116 Z2590 116),(R Z7480 u111 111),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4284 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1008,(R Z5374 u26 26),Z1008,Z1008⟩,⟨(R Z1973 u118 118),Z6991,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2859,(R Z7779 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z343 7),(R Z4947 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z5572,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7179,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3318⟩,⟨⟨(R u76 Z585 76),(R Z5145 u20 20),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1499 u125 125),Z5797,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2407,Z7347,Z2407,Z2407⟩,Z3524⟩,⟨⟨(R u76 Z802 76),Z5273,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1763,Z6859,Z1763,Z1763⟩,⟨(R u116 Z2647 116),Z7552,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z891,Z5309,Z891,Z891⟩,⟨Z1817,Z6894,Z1817,Z1817⟩,⟨Z2719,Z7639,Z2719,Z2719⟩⟩,⟨⟨Z267,(R Z4350 u27 27),Z267,Z267⟩,⟨Z1070,(R Z5397 u26 26),Z1070,Z1070⟩,⟨(R u71 Z2022 71),Z7049,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2910 116),Z7833,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5065 u20 20),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1233 u96 96),(R Z5683 u100 100),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2214,Z7239,Z2214,Z2214⟩,Z3382⟩,⟨⟨Z635,(R Z5197 u26 26),Z635,Z635⟩,⟨(R (R Z1603 u79 79) u96 96),Z5851,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7433,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4179 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z914,(R Z5330 u26 26),Z914,Z914⟩,⟨Z1885,Z6920,Z1885,Z1885⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7699,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4564,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R Z5421 u27 27),Z1105,Z1105⟩,⟨Z2064,Z7101,Z2064,Z2064⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z476,(R (R Z5083 u20 20) u26 26),Z476,Z476⟩,⟨(R u94 Z1331 94),Z5726,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2244,Z7271,Z2244,Z2244⟩,Z3430⟩,⟨⟨Z679,(R Z5218 u27 27),Z679,Z679⟩,⟨(R u65 Z1695 65),Z6755,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R Z7465 u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4256 u26 26) u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R (R Z5360 u26 26) u100 100),Z958,Z958⟩,⟨Z1924,Z6953,Z1924,Z1924⟩,⟨Z2839,Z7722,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z329 71),Z4927,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5476 u27 27),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z7145,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3211⟩,⟨⟨(R u76 Z522 76),(R (R Z5128 u20 20) u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1458,Z5769,Z1458,Z1458⟩,⟨Z2310,Z7300,Z2310,Z2310⟩,Z3491⟩,⟨⟨(R u7 Z720 7),(R Z5255 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z6833,Z1735,Z1735⟩,⟨Z2613,Z7495,Z2613,Z2613⟩,Z3760⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4288 u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1017 u92 92),(R Z5378 u26 26),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1977,Z7009,Z1977,Z1977⟩,⟨Z2864,Z7787,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z363 71),(R Z4960 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1184 32),(R Z5657 u100 100),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2177,Z7191,Z2177,Z2177⟩,Z3323⟩,⟨⟨(R u76 Z594 76),(R Z5150 u20 20),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5804,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2412,Z7364,Z2412,Z2412⟩,Z3589⟩,⟨⟨(R u1 Z817 1),Z5280,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1768,Z6869,Z1768,Z1768⟩,⟨Z2652,Z7563,Z2652,Z2652⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4058 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,(R (R Z5316 u26 26) u27 27),Z899,Z899⟩,⟨Z1823,(R Z6898 u111 111),Z1823,Z1823⟩,⟨Z2738,Z7667,Z2738,Z2738⟩⟩,⟨⟨Z286,Z4408,Z286,Z286⟩,⟨Z1075,(R Z5402 u26 26),Z1075,Z1075⟩,⟨Z2038,Z7060,Z2038,Z2038⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7843 u111 111),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5069 u20 20),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z5695 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z7243,Z2224,Z2224⟩,Z3388⟩,⟨⟨(R Z649 u79 79),(R Z5201 u26 26),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u32 Z1614 32),Z5859,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z7440,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4192 u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5335 u26 26),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1897,Z6926,Z1897,Z1897⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7706,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z312 7),Z4684,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u94 Z1113 94),(R (R Z5443 u27 27) u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2076,Z7112,Z2076,Z2076⟩,(R u60 (R u57 Z3021 57) 60)⟩,⟨⟨(R u76 Z480 76),(R (R Z5088 u20 20) u27 27),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1381,Z5742,Z1381,Z1381⟩,⟨(R u60 Z2250 60),Z7277,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3446⟩,⟨⟨(R u94 Z684 94),Z5225,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u65 Z1703 65),Z6768,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z7470,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3729⟩⟩,⟨⟨⟨Z88,(R (R Z4268 u26 26) u100 100),Z88,Z88⟩,⟨Z968,(R Z5365 u26 26),Z968,Z968⟩,⟨(R u54 Z1934 54),Z6976,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2849,Z7729,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4937 u26 26) u27 27),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5496 u27 27),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),Z7154,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z545 u79 79),(R (R Z5132 u20 20) u100 100),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5780,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7314,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3501⟩,⟨⟨Z758,Z5264,Z758,Z758⟩,⟨Z1755,Z6849,Z1755,Z1755⟩,⟨(R Z2637 u52 52),Z7516,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3784⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4297 u26 26),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1044,(R Z5383 u26 26),Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z7017,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2869,Z7799,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z367 71),Z5022,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),(R Z5665 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7196,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3335⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5159 u20 20),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1553,Z5810,Z1553,Z1553⟩,⟨Z2417,Z7377,Z2417,Z2417⟩,Z3613⟩,⟨⟨(R u65 Z843 65),Z5286,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z6874,Z1782,Z1782⟩,⟨Z2658,Z7606,Z2658,Z2658⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31962 ok31962)
