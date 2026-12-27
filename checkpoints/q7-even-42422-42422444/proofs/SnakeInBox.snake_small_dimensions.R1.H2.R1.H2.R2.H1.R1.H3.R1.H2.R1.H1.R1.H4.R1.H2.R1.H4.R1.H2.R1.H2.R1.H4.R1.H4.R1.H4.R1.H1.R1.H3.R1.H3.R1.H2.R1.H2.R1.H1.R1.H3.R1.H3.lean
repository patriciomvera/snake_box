import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s41254 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1053928084040663068) (lf 882790193923620890) (lf 286725)) (node (lf 1342130966025822242) (lf 1008923970718318632) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 121509793849485) (lf 8412679180088710447180) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 6124949611188743929864) (lf 16175177901) (lf 16175177901))) (node (node (lf 112709673787525) (lf 131950455947336) (lf 7969741127546529169444) (lf 112709673787525)) (node (lf 1466419) (lf 8855392013067104190508) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 8855473103149164445786) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 8781397851398063046664) (lf 16712130775) (lf 16712130775))) (node (node (lf 1252047979033059346) (lf 774704900767809564) (lf 8191246182614638837816) (lf 1252047979033059346)) (node (lf 1405189058262892584) (lf 9150611980239078457396) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 122610245001371) (lf 1130496974353940492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 7969687071156861091852) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 9150638988642703196188) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 7896161328929044070458) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 1103478676735262756) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408215) (lf 882786895388737556) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335443) (lf 126453166161960) (lf 7010528444612839030810) (lf 1335443)) (node (lf 1417261) (lf 1080989262411497512) (lf 1417261) (lf 1417261)) (node (lf 1071978770998051014) (lf 9150666036628746534988) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 131407411994799) (lf 7969660047360073564168) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695889) (lf 1026937272333533268) (lf 7453367401470543560740) (lf 1695889)) (node (lf 31339638579221) (lf 9150638997438796218412) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976631495) (lf 9150639028225121796196) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056413) (lf 8781478916191355863048) (lf 2056413) (lf 2056413))) (node (node (lf 101165137297544) (lf 6715425576528734748700) (lf 101165137297544) (lf 101165137297544)) (node (lf 1414162721943142426) (lf 1116992771199664182) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832738461) (lf 1103503964429336596) (lf 14832738461) (lf 14832738461)) (node (lf 3522869) (lf 6789140486433576091660) (lf 3522869) (lf 3522869))) (node (node (lf 55528357437477) (lf 981883680853491752) (lf 55528357437477) (lf 55528357437477)) (node (lf 1468229559387742274) (lf 8855473085556978401338) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 13208400242012121219110) (lf 1103489671985922086) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424613) (lf 7305739396888977145876) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074084997) (lf 981883684142137396) (lf 765703198936973344) (lf 11074084997)) (node (lf 130304007577765) (lf 8412526040109193527340) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 123159530176596) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 6272586614173472079880) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1008926172358901850) (lf 7453313359374526644262) (lf 1812127763)) (node (lf 31339772698647) (lf 7896044232040197341236) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 1130485978969063432) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 5682263784414951669772) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 102265050841116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015844192430) (lf 8412679167994082541622) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510338137) (lf 134700509429786) (lf 6510338137) (lf 6510338137)) (node (lf 3178821) (lf 7453313345080875483148) (lf 3178821) (lf 3178821))) (node (node (lf 1026919682161262724) (lf 954865381221548072) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286981) (lf 1026937269984591944) (lf 5973286981) (lf 5973286981)) (node (lf 16712081639) (lf 1103490772168654896) (lf 16712081639) (lf 16712081639)) (node (lf 3309935) (lf 6789140491931134230550) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1188989886728839172) (lf 1116992772475125814) (lf 891817184522125344) (lf 1188989886728839172)) (node (lf 16040452263) (lf 954857684640268332) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 8412724221582542372950) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 6493992579054663139336) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046450943836164) (lf 1035953267681312868) (lf 7453340383171314171946) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 8412670159695316156468) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 1130511267736879112) (lf 16711885013) (lf 16711885013)) (node (lf 3522845) (lf 6051207673089068548108) (lf 3522845) (lf 3522845))) (node (node (lf 120956816408716) (lf 8855401011470265925660) (lf 120956816408716) (lf 120956816408716)) (node (lf 14161600707) (lf 128655075131446) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 134701180551200) (lf 7181475939) (lf 7181475939)) (node (lf 3440973) (lf 7305586274501646270484) (lf 3440973) (lf 3440973))) (node (node (lf 26940786663461) (lf 954875276826345512) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509461699) (lf 15033172040) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630361895557480490) (lf 1103500669115629636) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539321) (lf 7305766419586253045782) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1161964990027153412) (lf 10470088732) (lf 6125057707475405668378) (lf 1161964990027153412)) (node (lf 129204361732267) (lf 1117010363385823272) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062970472097464516) (lf 9150566957436944203852) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855504637150434525356) (lf 7305541231908302716936) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049477) (lf 981896878281670732) (lf 7010528450110397169700) (lf 95118293049477)) (node (lf 3959873587) (lf 8855401020266358947884) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 131956025983066) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 7231889363602151653384) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 918820090991149084) (lf 8781560007372927746104) (lf 118209782145171)) (node (lf 1515703) (lf 9150639001836842729524) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029609626) (lf 1103500665357533196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457325) (lf 765688905285763084) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 819749693805658152) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 116560715481146) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789637) (lf 1130511269615927332) (lf 15369789637) (lf 15369789637)) (node (lf 3178841) (lf 6272631656766815633428) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1089541) (lf 136348770959400) (lf 7305739400187512029210) (lf 1089541)) (node (lf 26941055082509) (lf 1117019159478976552) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096329) (lf 8412679184486756958292) (lf 7584096329) (lf 7584096329)) (node (lf 1080995317645164718) (lf 6124994647185017716744) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 7969885242734605287460) (lf 1695879)) (node (lf 1387139475112869908) (lf 136350985551916) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976533143) (lf 8855491124144743727206) (lf 122609976533143) (lf 122609976533143)) (node (lf 137455329968348) (lf 7453367386077380771848) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 118759605059720) (lf 8633886960198017777692) (lf 118759605059720) (lf 118759605059720)) (node (lf 102816351084699) (lf 8855355989767643299894) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338135) (lf 1130493676490096662) (lf 6510338135) (lf 6510338135)) (node (lf 3178809) (lf 7969732107153134878732) (lf 3178809) (lf 3178809))) (node (node (lf 88255274378863047984037892) (lf 1116991671687872552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 9150666026733141884986) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007367) (lf 1103500667102363686) (lf 15504007367) (lf 15504007367)) (node (lf 3359079) (lf 8191327227616722354196) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221601413) (lf 1116991672963498036) (lf 909818389160312864) (lf 13221601413)) (node (lf 1062946280693907620) (lf 819749695013699628) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134467) (lf 125358553464916) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 738665108095631368) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 1117012563684425818) (lf 7305793449980110340134) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 918833285130944564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769429) (lf 1103472077786349576) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 6272559594774731063308) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 1116978477548503068) (lf 18143888236557) (lf 18143888236557)) (node (lf 1556656) (lf 117659958689846) (lf 1556656) (lf 1556656)) (node (lf 794713) (lf 1130494776270176282) (lf 794713) (lf 794713)) (node (lf 3162439) (lf 7453367388276404027404) (lf 3162439) (lf 3162439))) (node (node (lf 56628540153895) (lf 1053944574500093992) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101460469257547055112) (lf 14227767368) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16108011748) (lf 1103503966308384816) (lf 16108011748) (lf 16108011748)) (node (lf 3391859) (lf 6789149499130388987926) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79174032212100) (lf 1116994971229945914) (lf 999906875724562464) (lf 79174032212100)) (node (lf 167129056116776) (lf 1035922479140896812) (lf 167129056116776) (lf 167129056116776)) (node (lf 119311307530389) (lf 9150611998930776129622) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040053) (lf 7453223270889304653832) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 1117018060974129252) (lf 7231952435987167510576) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 8412679166894570913844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 1103500665089097736) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195173) (lf 7305586270103599759372) (lf 3195173) (lf 3195173))) (node (node (lf 270359) (lf 119857237147676) (lf 270359) (lf 270359)) (node (lf 8338874188302428700867) (lf 918836583665827898) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 138001460477984) (lf 15772459235) (lf 15772459235)) (node (lf 3178833) (lf 6125012668180596998164) (lf 3178833) (lf 3178833))) (node (node (lf 26940786663433) (lf 1080976068271767592) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 15435874376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411765419) (lf 1130514570432561222) (lf 131407411765419) (lf 131407411765419)) (node (lf 3383707) (lf 7969876227838769135638) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 112159514787880) (lf 8191093043734633545754) (lf 1335429)) (node (lf 102816082649251) (lf 1117012562409111592) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 123158993305676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 201218144985190) (lf 666607513789169672) (lf 201218144985190) (lf 201218144985190))) (node (node (lf 6346382602072256233604) (lf 1080976069815566412) (lf 7305703376888051138596) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 119858310889516) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 125359358771296) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264353848) (lf 6789194527430081380360) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14563860629) (lf 1116978477548240924) (lf 7305793463174249873470) (lf 14563860629)) (node (lf 16711622837) (lf 837769591081353270) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 1103472078591655956) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 882782497342226444) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 1053936877918584872) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 9150566947541339553850) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 1130525563267301412) (lf 15369543845) (lf 15369543845)) (node (lf 3440987) (lf 7305649324896429572116) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 94567328710700) (lf 8191327230915257237530) (lf 4630585349)) (node (lf 1351104630041640972) (lf 16107044904) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 184725470445640) (lf 117661971955796) (lf 184725470445640) (lf 184725470445640)) (node (lf 16175194349) (lf 7231799291609604079624) (lf 16175194349) (lf 16175194349))) (node (node (lf 11879456909) (lf 1008923973335646294) (lf 7453250308979743342630) (lf 11879456909)) (node (lf 99517816152213) (lf 7896026217641687826484) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 9150666053121420951658) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 7453376393276635529224) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 8486322014807327686684) (lf 6107389979) (lf 6107389979)) (node (lf 1126002723126591642) (lf 8265096208204882935862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245099727) (lf 1130504671606538262) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359035) (lf 7305658327697637818380) (lf 3359035) (lf 3359035))) (node (node (lf 125906229436579) (lf 963870381587218472) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575865442438) (lf 963882476215304264) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911015) (lf 1130507971483648042) (lf 16040911015) (lf 16040911015)) (node (lf 3391851) (lf 7305604289999667413014) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7231862348606289805445) (lf 918834388870463542) (lf 972870983906312224) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 9150404810258172526636) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 126458065109076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 882780298318970888) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 1026943869671735392) (lf 7453376409769309945894) (lf 12013756563)) (node (lf 105015777091751) (lf 1116991671688036404) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900407449987498056) (lf 1103475376321282056) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244301) (lf 7231790286609372577804) (lf 3244301) (lf 3244301))) (node (node (lf 1279038238836817932) (lf 8633995046589074866204) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 8486511180285328752694) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 1130507970409906202) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293511) (lf 8191246158425383026700) (lf 3293511) (lf 3293511))) (node (node (lf 1324114369164148775) (lf 112155286896680) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1486246156249423938) (lf 1117010363385823304) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 1925227) (lf 1130514569493037112) (lf 1925227) (lf 1925227)) (node (lf 3539315) (lf 7453250300183650320406) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1663115) (lf 116557292929096) (lf 1071965570347876384) (lf 1663115)) (node (lf 11879702701) (lf 7896125292435443646508) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237781) (lf 128657222615126) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 6272640657369000624136) (lf 2023543) (lf 2023543))) (node (node (lf 14295474325) (lf 1117021359777448042) (lf 8191327243009885143088) (lf 14295474325)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 1558297154224209946) (lf 1130534357481406472) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211559) (lf 6051225687487578062860) (lf 3211559) (lf 3211559))) (node (node (lf 516123) (lf 123155772080156) (lf 516123) (lf 516123)) (node (lf 55530505183301) (lf 1053944574500208698) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 138001997414432) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 7231817312605183361044) (lf 3342673) (lf 3342673))) (node (node (lf 31338833158153) (lf 981901273039798312) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 1117024657037197384) (lf 1679437) (lf 1679437)) (node (lf 9224435015574619766954) (lf 1130534361642156102) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 85771235688476) (lf 8191246163922941165590) (lf 85771235688476) (lf 85771235688476))))) (node (node (node (node (lf 1597575) (lf 123154362794024) (lf 7453232287984164061210) (lf 1597575)) (node (lf 8633859947400709554314) (lf 1080987063388209192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 125358016593996) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090799) (lf 6493920521460625080328) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7527046286980775231620) (lf 963886877550231636) (lf 7453313358275015016484) (lf 7527046286980775231620)) (node (lf 12550824099) (lf 123156845821996) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 128657893703776) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056427) (lf 7305739390291907379208) (lf 2056427) (lf 2056427))) (node (node (lf 12416360585) (lf 8412490002516081475612) (lf 7969903274725300846660) (lf 12416360585)) (node (lf 34638576115755) (lf 1008906378532159542) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 1130507970007253012) (lf 15101305037) (lf 15101305037)) (node (lf 3391797) (lf 1071933684510359564) (lf 3391797) (lf 3391797))) (node (node (lf 1351717) (lf 98960878764072) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 8855464078357723643962) (lf 56630687899719) (lf 56630687899719)) (node (lf 56631493189671) (lf 1130500274633703462) (lf 56631493189671) (lf 56631493189671)) (node (lf 3514795) (lf 7231889370199221420052) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 1116987274916986924) (lf 828752495148040224) (lf 2483200005)) (node (lf 130304007577771) (lf 7527082324569524437036) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704933395) (lf 8486511196778003169364) (lf 5704933395) (lf 5704933395)) (node (lf 132507124990128) (lf 8191029983444245594120) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1543675923) (lf 1080981567373705302) (lf 7969786164642314584102) (lf 1543675923)) (node (lf 1098977826827436180) (lf 8633895980591412068404) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 1130480481410842632) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 8191327221019652587528) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 837755297430192156) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325111) (lf 8855392018564662329398) (lf 12819325111) (lf 12819325111)) (node (lf 123160269340878) (lf 1130514567211335702) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506491) (lf 7453250294686092181516) (lf 3506491) (lf 3506491))) (node (node (lf 125906229436549) (lf 1116992771199516712) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 1117004865827602504) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 1103500667370799146) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539307) (lf 891795194289324054) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1630343) (lf 1008906381418037302) (lf 882806686598234144) (lf 1630343)) (node (lf 11745452199) (lf 8412553061706957799468) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 131955623329876) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 999873890375434248) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122323) (lf 1080987065200279648) (lf 8191327237512327004198) (lf 46732801122323)) (node (lf 135802102669479) (lf 9150503893848021368884) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 1103483072902791176) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227925) (lf 8191020978444014092300) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230797) (lf 116558702215196) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 125356540198966) (lf 13624713411) (lf 13624713411)) (node (lf 15101313240) (lf 1130514567479771162) (lf 15101313240) (lf 15101313240)) (node (lf 3195211) (lf 8781650055176219508748) (lf 3195211) (lf 3195211))) (node (node (lf 1035923583015338118) (lf 125351037042728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509478091) (lf 14630469704) (lf 129206509478091) (lf 129206509478091)) (node (lf 58830516477995) (lf 1130512370872401982) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424633) (lf 7231952421693516349462) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1207006483456303108) (lf 125353386082376) (lf 6789149506826970382372) (lf 1207006483456303108)) (node (lf 16174686381) (lf 112161729380396) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 123159932829786) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 7305658325498614562824) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670533) (lf 16107233392) (lf 8191237175415384080440) (lf 117108525670533)) (node (lf 66524279119913) (lf 9150593965840568942644) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439179) (lf 1130488178260787212) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408169) (lf 6789095450437302304780) (lf 3408169) (lf 3408169))) (node (node (lf 778303) (lf 8634112140179386712092) (lf 778303) (lf 778303)) (node (lf 97926090784102505085681668) (lf 7822338323837052616762) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8634112179769926238370) (lf 138004682096672) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473749) (lf 747678904554356756) (lf 3473749) (lf 3473749))) (node (node (lf 10920724715757726105608) (lf 1053958868151468072) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1495237412451287052) (lf 8486457149184428113996) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726093) (lf 5534653800828964536328) (lf 15906726093) (lf 15906726093)) (node (lf 963856091493089308) (lf 747682203089240090) (lf 963856091493089308) (lf 963856091493089308)))))) (node (node (node (node (node (lf 548869) (lf 1080949681804935196) (lf 891797393312579610) (lf 548869)) (node (lf 1342130966965346338) (lf 1026938369496236072) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 130305886871693) (lf 8855401037858544992332) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 6272523563778688778248) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293082253) (lf 1105992) (lf 8191102056431446442020) (lf 95118293082253)) (node (lf 3691421747) (lf 9150539918246993887276) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 126458467762266) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 6494019600652427411464) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 810733698323644444) (lf 8781541992974418231352) (lf 12282159251)) (node (lf 12416639157) (lf 125356405981236) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 1130507969470382092) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375405) (lf 8781343810401557757964) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 128653330300956) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 8265096210403906191418) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 1103483074781839396) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424599) (lf 891794094777696276) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 128652189450280) (lf 7453250302382673575962) (lf 1597587)) (node (lf 26941055131685) (lf 1117018059967332392) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510190665) (lf 131955086458956) (lf 6510190665) (lf 6510190665)) (node (lf 1080995317913796814) (lf 5682272789415183171592) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1433739) (lf 1035944471588290644) (lf 7969876235535350530084) (lf 1433739)) (node (lf 29140480991253) (lf 128654404042796) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631447) (lf 128658162139236) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007277) (lf 7231979435594699227144) (lf 2007277) (lf 2007277))) (node (node (lf 118757323341960) (lf 7527082315773431414812) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015911276715) (lf 12214403126) (lf 105015911276715) (lf 105015911276715)) (node (lf 8265136760400524181660) (lf 1130488178931875862) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3359031) (lf 7231862344203410636812) (lf 3359031) (lf 3359031))) (node (node (lf 29139809902597) (lf 1008905279020367912) (lf 29139809902597) (lf 29139809902597)) (node (lf 118211393151171) (lf 126456320278586) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400238163494748198) (lf 1103490771497566246) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 7305793440084505690132) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221568645) (lf 1008905281906409524) (lf 828753594659684384) (lf 13221568645)) (node (lf 130304007577741) (lf 8855247897879028072492) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 8486529211176512684116) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 6789095448238279049224) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1026940571136852058) (lf 7969822193439333613606) (lf 10134659219)) (node (lf 34638307680295) (lf 8855274923874838855732) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769431) (lf 1130488177992351752) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 666609712812425228) (lf 3211529) (lf 3211529))) (node (node (lf 981886983751221386) (lf 918820090991411228) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819308721) (lf 8486466144289054965814) (lf 12819308721) (lf 12819308721)) (node (lf 53332690018337) (lf 137999044313114) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 8191183108030599725068) (lf 3195205) (lf 3195205))) (node (node (lf 8412526040113556504708) (lf 963872580610506792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899512329) (lf 1053958868151468104) (lf 4899512329) (lf 4899512329)) (node (lf 16712081637) (lf 1130512369932877872) (lf 16712081637) (lf 16712081637)) (node (lf 3342703) (lf 7231862349700968775702) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1188989886728839172) (lf 12214919222) (lf 972881979022753824) (lf 1188989886728839172)) (node (lf 16040583343) (lf 963864884029227052) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522401300) (lf 9150593984532266614870) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859763) (lf 6789140484234552836104) (lf 1859763) (lf 1859763))) (node (node (lf 10537312403) (lf 1053967666459263076) (lf 7453367404769078444074) (lf 10537312403)) (node (lf 135802505322647) (lf 8486457135990288580660) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950553) (lf 1103490769484300296) (lf 16711950553) (lf 16711950553)) (node (lf 3244321) (lf 6493929530858903093260) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 9150548916650155622428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235342531) (lf 9150666024534118629430) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 137999849668640) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 7969669061156398088212) (lf 3457357) (lf 3457357))) (node (node (lf 31338833174565) (lf 963882476215304232) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 1053967664244621384) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307900334251) (lf 1103503967650562116) (lf 130307900334251) (lf 130307900334251)) (node (lf 3187075) (lf 7969849206241004863510) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 6272631660065350516762) (lf 1106053)) (node (lf 102815948431523) (lf 14362001448) (lf 102815948431523) (lf 102815948431523)) (node (lf 990904631520952460) (lf 119860458373196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 7453115184498247565320) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 1008918475777507404) (lf 7969759141945038684196) (lf 112710479093893)) (node (lf 12282405043) (lf 9150548925446248644652) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 136354072559706) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1117028512710705334) (lf 7305676339897124077576) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963870385950048390) (lf 963856087935942684) (lf 8191327247407931654200) (lf 963870385950048390)) (node (lf 16711622839) (lf 128654940913716) (lf 16711622839) (lf 16711622839)) (node (lf 9224362949183415074970) (lf 1103466581033435156) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522861) (lf 792710503452639244) (lf 3522861) (lf 3522861))) (node (node (lf 15235063971) (lf 837764092583575592) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839618) (lf 8855401027962940342330) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789605) (lf 1103490771363348516) (lf 15369789605) (lf 15369789605)) (node (lf 3277145) (lf 6493992585651732906004) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 1105960) (lf 7969849208440028119066) (lf 872488965)) (node (lf 11068262641749675245580) (lf 15435874344) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 184724396539976) (lf 8634040113371674230868) (lf 184724396539976) (lf 184724396539976)) (node (lf 1076488969238724782) (lf 6272568599774962565128) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 1117009265149542484) (lf 8191246171619522560036) (lf 1695919)) (node (lf 11363446580124630417428) (lf 819754093060210740) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804653068439) (lf 128658296356966) (lf 135804653068439) (lf 135804653068439)) (node (lf 991345) (lf 7969876220142187741192) (lf 991345) (lf 991345))) (node (node (lf 118759605043336) (lf 9150395794262824747036) (lf 118759605043336) (lf 118759605043336)) (node (lf 1126004372998078634) (lf 9150503894947532996662) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025195735) (lf 1130494776001740822) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211577) (lf 8191093036038052151308) (lf 3211577) (lf 3211577))) (node (node (lf 88255274414891845003001860) (lf 12080021544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 963883583311200390) (lf 131953878499386) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504007335) (lf 1103503965637296166) (lf 15504007335) (lf 15504007335)) (node (lf 3408231) (lf 693636808134836246) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074183301) (lf 12080701492) (lf 972868784883023904) (lf 11074183301)) (node (lf 1062946280693907596) (lf 7822239236948668891180) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 8634112170965712289876) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 747672307484590088) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 14630838362) (lf 7453367402570055188518) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 954862082686779444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865737) (lf 1130493675550572552) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 6493920523659648335884) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 10469572636) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752191664) (lf 9150566945342316298294) (lf 12752191664) (lf 12752191664)) (node (lf 6510288929) (lf 1130496975293464602) (lf 6510288929) (lf 6510288929)) (node (lf 3211591) (lf 7969876222341210996748) (lf 3211591) (lf 3211591))) (node (node (lf 1324087979945549858) (lf 1080966172666970152) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1663051) (lf 1008923970718318664) (lf 1663051) (lf 1663051)) (node (lf 16644882660) (lf 1130525564072607792) (lf 16644882660) (lf 16644882660)) (node (lf 3424627) (lf 7231871356900223533078) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 1116994971498381370) (lf 1071964470836232224) (lf 1155211)) (node (lf 1369155862660481064) (lf 1116987273641525292) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 121510330785989) (lf 125358687682646) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007269) (lf 7969732104954111623176) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283283) (lf 1117018061242564708) (lf 7969822198936891752496) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 8486466143189543338036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1130522262853320712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260709) (lf 7453160222693544607756) (lf 3260709) (lf 3260709))) (node (node (lf 516129) (lf 8412724189696705167388) (lf 516129) (lf 516129)) (node (lf 1613893) (lf 954865381221662778) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 134703328296992) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 6272586620770541846548) (lf 3211601) (lf 3211601))) (node (node (lf 31338833174537) (lf 1117004865827602472) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478226456714) (lf 1080992560946430024) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9224444023324234498250) (lf 1103500669249847366) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 85771235426332) (lf 8191237156723686408214) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 1597573) (lf 116557292929064) (lf 6272640667264605274138) (lf 1597573)) (node (lf 129205167055019) (lf 14630469672) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472097415308) (lf 8634103159368411021388) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 201218077835366) (lf 6051198663690790535176) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 7526974222789667537028) (lf 1117004866834595916) (lf 7969786163542802956324) (lf 7526974222789667537028)) (node (lf 12550856883) (lf 8412724198492798189612) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 9150621011627589025888) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130777) (lf 7305703361494888349704) (lf 16712130777) (lf 16712130777))) (node (node (lf 12416376969) (lf 10469310492) (lf 7969885257028256448574) (lf 12416376969)) (node (lf 16711622837) (lf 7822257256844736544822) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 1130493676355878932) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 891789696731185164) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 1080958476085461032) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 119859250413626) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 1103475378334548006) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473755) (lf 6494001592850987663380) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409392645) (lf 954857688062918700) (lf 8781650062872800903194) (lf 1409392645)) (node (lf 1351106279510409228) (lf 16643981352) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728595) (lf 9150566961834990714964) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 7305586267904576503816) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456905) (lf 1008923973604081750) (lf 6789194543922755797030) (lf 11879456905)) (node (lf 101716973625493) (lf 8264961099116549947444) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 131957099724906) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 7969885227341442498568) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 8855256896282189807644) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224227823600260169882) (lf 8412670160794827784246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008928926708973774) (lf 1130507970141470742) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391803) (lf 7969741114352389636108) (lf 3391803) (lf 3391803))) (node (node (lf 99517413499013) (lf 1008906378532012072) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489704943750) (lf 1008918473160097864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 1103489672254357546) (lf 16577781959) (lf 16577781959)) (node (lf 3441003) (lf 747680004065984534) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122439) (lf 954863185889493046) (lf 882802288551657504) (lf 1122439)) (node (lf 11879702695) (lf 100067101294636) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 9150639019429028773972) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 891787497707929608) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 7969885243834116915238) (lf 14161240211)) (node (lf 105015777091735) (lf 12080185396) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509781) (lf 1130496974085505032) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293453) (lf 7305577262904345001996) (lf 3293453) (lf 3293453))) (node (node (lf 1279039888305586188) (lf 9150503880653881835548) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 9150593966940080570422) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095064) (lf 1130511268944838682) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342663) (lf 8191264172823892541452) (lf 3342663) (lf 3342663))) (node (node (lf 1324114369164140578) (lf 116553870278696) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1486246157188948034) (lf 14362001480) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 61030076801099) (lf 1130522266074546232) (lf 61030076801099) (lf 61030076801099)) (node (lf 3252619) (lf 7231916392896497319958) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 117656804573256) (lf 999917870841004064) (lf 1155085)) (node (lf 132503030849709) (lf 8412634126500250615852) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 131955757547606) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 6494001586253917896712) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925125) (lf 15704580202) (lf 7305793459875714990136) (lf 12147925125)) (node (lf 31339772813353) (lf 9150566944242804670516) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558295504352788506) (lf 1103463281961631756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 6125012663782550487052) (lf 3227943) (lf 3227943))) (node (node (lf 778267) (lf 8486529180390187106332) (lf 778267) (lf 778267)) (node (lf 55531042054213) (lf 1080966172667084858) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 138002265882656) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 7305604288900155785236) (lf 3375445) (lf 3375445))) (node (node (lf 31339370061833) (lf 1008922871206674472) (lf 31339370061833) (lf 31339370061833)) (node (lf 5167996997) (lf 16107044936) (lf 5167996997) (lf 5167996997)) (node (lf 9224444022773874507946) (lf 1103500669518282826) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 918820095219302428) (lf 8781541974282720559126) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 1204363) (lf 123154631229480) (lf 8191102050933888303130) (lf 1204363)) (node (lf 8633913991695816810634) (lf 1117015860944044072) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972615) (lf 126457528238156) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058063) (lf 6789068426640514777096) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187979) (lf 963886877818667092) (lf 7969822192339821985828) (lf 1187979)) (node (lf 12550824083) (lf 9150611975841031946284) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 9150666047623862812768) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056411) (lf 7453313342881852227592) (lf 2056411) (lf 2056411))) (node (node (lf 14563844233) (lf 8633850931400998748188) (lf 8191327254005001420868) (lf 14563844233)) (node (lf 34638576050203) (lf 1026920777310076982) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 1103489670777962516) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 6125057699778824273932) (lf 3424565) (lf 3424565))) (node (node (lf 29139809902627) (lf 918833285130780712) (lf 29139809902627) (lf 29139809902627)) (node (lf 1468220762355195970) (lf 9150611983537613340730) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 61029808136231) (lf 1103483074916057126) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342691) (lf 7969759133148945661972) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630683653) (lf 11543830572) (lf 882795691481792544) (lf 4630683653)) (node (lf 95119232770189) (lf 7822230229749414133804) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 8634085149367948017748) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 8781325793804024987656) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 1117010364392734806) (lf 7010591501604692099110) (lf 1812111379)) (node (lf 1098979476296204436) (lf 8855256909476329340980) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348821) (lf 1103463281693196296) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326211) (lf 8781623031379431981064) (lf 3326211) (lf 3326211))) (node (node (lf 837755303000948874) (lf 7527109337371195686940) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819325103) (lf 9150539923744552026166) (lf 12819325103) (lf 12819325103)) (node (lf 122610177982670) (lf 1130522263792844822) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522875) (lf 7969759128750899150860) (lf 3522875) (lf 3522875))) (node (node (lf 810742502000967812) (lf 12214255656) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973286983) (lf 13690830920) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 1130504673351368752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162479) (lf 972859988789952534) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122313) (lf 1053942377691824182) (lf 891813885987192864) (lf 1122313)) (node (lf 12819226795) (lf 8633913990591875072044) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 136353669906516) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056419) (lf 1071931485487104008) (lf 2056419) (lf 2056419))) (node (node (lf 46731190509573) (lf 1117015862219309152) (lf 7969786166841337839658) (lf 46731190509573)) (node (lf 105015642841255) (lf 112162266251316) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272279) (lf 1130504670667014152) (lf 15101272279) (lf 15101272279)) (node (lf 3277079) (lf 8781316788803793485836) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 8043744272225569259548) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 126456051843126) (lf 14161584323) (lf 14161584323)) (node (lf 15101296856) (lf 1130522264061280282) (lf 15101296856) (lf 15101296856)) (node (lf 3244363) (lf 5682272796012252938260) (lf 3244363) (lf 3244363))) (node (node (lf 1035927981061849222) (lf 128649974579240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 1053965465221333064) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098570) (lf 1130514569895690302) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3449251) (lf 7305739397988488773654) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1207006484530044932) (lf 125353654517832) (lf 7231871364596804927524) (lf 1207006484530044932)) (node (lf 132503030833297) (lf 7896161321232462676012) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 9150612001129799385178) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 7453232278088559411208) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136348821) (lf 16107266160) (lf 8781532985775163473976) (lf 117110136348821)) (node (lf 1405154423445291048) (lf 123157382692916) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 121510733439131) (lf 134699569905676) (lf 121510733439131) (lf 121510733439131)) (node (lf 3457321) (lf 7010456379322219577356) (lf 3457321) (lf 3457321))) (node (node (lf 158336117121052) (lf 8855473069064303984668) (lf 158336117121052) (lf 158336117121052)) (node (lf 97926681079912863791333380) (lf 8855355991966666555450) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1103473179177041956) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 765693303332274196) (lf 3490133) (lf 3490133))) (node (node (lf 1400875) (lf 1080980466318344232) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 8634031101774372962380) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726061) (lf 5682227753418909384712) (lf 15906726061) (lf 15906726061)) (node (lf 981870490002604060) (lf 765696601867157530) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 548883) (lf 1116978478555529244) (lf 972862187813208090) (lf 548883)) (node (lf 96218878664867) (lf 1053959967663112232) (lf 96218878664867) (lf 96218878664867)) (node (lf 121509793800333) (lf 9150548943038434689100) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 6789032397843495747592) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 1138760) (lf 8781397866791225835556) (lf 112710479126669)) (node (lf 3959857203) (lf 116559775957036) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 9150639022727563657306) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 6789167505832317108232) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 819740897712603164) (lf 7969903268128231079992) (lf 14429642899)) (node (lf 12416639157) (lf 8855473082258443518004) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 1103489670241091596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391789) (lf 738667307118886924) (lf 3391789) (lf 3391789))) (node (node (lf 11208532131) (lf 131951865233436) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 8855392020763685584954) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848296484) (lf 1130504672546062372) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473751) (lf 972858889278324756) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597603) (lf 131950455947304) (lf 7969759136447480545306) (lf 1597603)) (node (lf 26941055131661) (lf 15301640232) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583932489) (lf 136353133035596) (lf 7583932489) (lf 7583932489)) (node (lf 1080995317913796782) (lf 675614713043927048) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695883) (lf 1080980467862077524) (lf 8191237164420267802660) (lf 1695883)) (node (lf 31339638464533) (lf 9150666019036560490540) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 131956697071716) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007261) (lf 7305766411889671651336) (lf 2007261) (lf 2007261))) (node (node (lf 118759605059732) (lf 7822230220953321111580) (lf 118759605059732) (lf 118759605059732)) (node (lf 105015911276699) (lf 7822338321638029361206) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 137998775877654) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 7305649320498383061004) (lf 3408183) (lf 3408183))) (node (node (lf 55528894308389) (lf 1026919677798285352) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486173379) (lf 9150639005135377612858) (lf 127007486173379) (lf 127007486173379)) (node (lf 13208400242012120989734) (lf 1130512369261789222) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506533) (lf 8191237155624174780436) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000375941) (lf 1026919680415924276) (lf 882796790993436704) (lf 10000375941)) (node (lf 130303739076749) (lf 9150395803058917769260) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 8855464092651374805076) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 7231817306008113594376) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1053962168901124186) (lf 8191183122324250886182) (lf 10403094675)) (node (lf 34638307581975) (lf 9150422829054728552500) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 134699301470216) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 6051198665889813790732) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 954848888547246108) (lf 1286173) (lf 1286173)) (node (lf 12752191664) (lf 8855401025763917086774) (lf 12752191664) (lf 12752191664)) (node (lf 794719) (lf 1103472078994309146) (lf 794719) (lf 794719)) (node (lf 3227973) (lf 8781478918390379118604) (lf 3227973) (lf 3227973))) (node (node (lf 1026919682631049348) (lf 981886979388424232) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166948361) (lf 1080980466318344264) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355549855972) (lf 1130514568956166192) (lf 136355549855972) (lf 136355549855972)) (node (lf 3482023) (lf 7305649325995941199894) (lf 3482023) (lf 3482023)))) (node (node (node (lf 145140367032329) (lf 102263910105146) (lf 891820483057057824) (lf 145140367032329)) (node (lf 1450033) (lf 1008900880974020652) (lf 1450033) (lf 1450033)) (node (lf 121510599237843) (lf 123159664394326) (lf 121510599237843) (lf 121510599237843)) (node (lf 1728691) (lf 7231862342004387381256) (lf 1728691) (lf 1728691))) (node (node (lf 12147925139) (lf 1080989263955099748) (lf 8191327239711350259754) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 9150539922645040398388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454570708) (lf 1130512367248523272) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3277089) (lf 6789077436038792790028) (lf 3277089) (lf 3277089))) (node (node (lf 120956816359564) (lf 117658213859356) (lf 120956816359564) (lf 120956816359564)) (node (lf 14161633475) (lf 131953610063926) (lf 14161633475) (lf 14161633475)) (node (lf 106993846205060452603936802) (lf 138000118136864) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3490125) (lf 8191029990041315360788) (lf 3490125) (lf 3490125))) (node (node (lf 22542605918217) (lf 1008918473160097832) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314768067) (lf 1117018059967332424) (lf 129207314768067) (lf 129207314768067)) (node (lf 130307900137643) (lf 1103512763743715396) (lf 130307900137643) (lf 130307900137643)) (node (lf 3219847) (lf 7305793441184017317910) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 98965375057960) (lf 6493992588950267789338) (lf 1138821)) (node (lf 129204227498147) (lf 1053962166686400552) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062962225558880396) (lf 8412724216084984234060) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929895) (lf 5534689829625983565832) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552835717) (lf 1035940073541779532) (lf 6789194542823244169252) (lf 112711552835717)) (node (lf 12550840499) (lf 117659287601196) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 8855464099248444571744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 7969759126551875895304) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 1008892084880736284) (lf 8781623057767711047736) (lf 10134659209)) (node (lf 16711622839) (lf 131953475846196) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 1130488178797658132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178801) (lf 828739301008474124) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 94562832187432) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 9150548933142830039098) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676933) (lf 1103500666968145956) (lf 15906676933) (lf 15906676933)) (node (lf 3359067) (lf 6789140490831622602772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 1138728) (lf 7305793443383040573466) (lf 1409359877)) (node (lf 1351106279510458404) (lf 1117021358502264872) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 184725470281800) (lf 8855401042256591503444) (lf 184725470281800) (lf 184725470281800)) (node (lf 1974385) (lf 6493929528659879837704) (lf 1974385) (lf 1974385))) (node (node (lf 927837190414745734) (lf 14228185172) (lf 8191327236412815376420) (lf 927837190414745734)) (node (lf 1387137825643986964) (lf 7527091336166825705524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 131956831289446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 991329) (lf 8191237149027105013768) (lf 991329) (lf 991329))) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 112162400469046) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025195727) (lf 1130496975025029142) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227961) (lf 6789149493632830849036) (lf 3227961) (lf 3227961))) (node (node (lf 99517413499043) (lf 918834384642424872) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177349128326) (lf 136351925076026) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577847527) (lf 1130525563401519142) (lf 16577847527) (lf 16577847527)) (node (lf 3457383) (lf 6125012669280108625942) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221666949) (lf 12080734260) (lf 1071947978161569824) (lf 13221666949)) (node (lf 1062944631225090188) (lf 8412535047308448284716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 8855473099850629562452) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 765686706262507528) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 14630871130) (lf 7969876236634862157862) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 1008905279020531764) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769417) (lf 1103473177297993736) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 6789068428839538032652) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 8265060165114212745244) (lf 18143888187405) (lf 18143888187405)) (node (lf 1507504) (lf 119858981978166) (lf 1507504) (lf 1507504)) (node (lf 6510288929) (lf 1130500273828397082) (lf 6510288929) (lf 6510288929)) (node (lf 3227975) (lf 8781532961585907662860) (lf 3227975) (lf 3227975))) (node (node (lf 1324114368224616482) (lf 1116994970222805032) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 58829979623499) (lf 1026938369496236104) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644964582) (lf 1130507972423172152) (lf 16644964582) (lf 16644964582)) (node (lf 3473779) (lf 7305658333195195957270) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1269899) (lf 12483387450) (lf 972886377069330464) (lf 1269899)) (node (lf 167133284016172) (lf 11543314476) (lf 167133284016172) (lf 167133284016172)) (node (lf 117112149942421) (lf 126458199326806) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 8191093033839028895752) (lf 2007253) (lf 2007253))) (node (node (lf 10537312389) (lf 1053968765702455398) (lf 7305766433879904206896) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 8855401024664405458996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 1103503963624030216) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309861) (lf 8781325796003048243212) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 8855446047466539712540) (lf 778273) (lf 778273)) (node (lf 46734412128323) (lf 963872580610621498) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789603) (lf 138001863180320) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 6789095454835348815892) (lf 3244369) (lf 3244369))) (node (node (lf 31339370061861) (lf 13690830888) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634058123378647646346) (lf 1117021358502264904) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224444023324234498218) (lf 1103503967784779846) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 810733704162213916) (lf 8781532967083465801750) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1204359) (lf 117656804573224) (lf 6789149501329412243482) (lf 1204359)) (node (lf 129205167022243) (lf 1026943867054456872) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 8855464088253328293964) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090855) (lf 6124985639985762959368) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7527046280383705464964) (lf 1117004867103031372) (lf 7231952429390097743908) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 8855446056262632734764) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 126458870415456) (lf 122610110881991) (lf 122610110881991)) (node (lf 16711884985) (lf 7969786148149640167432) (lf 16711884985) (lf 16711884985))) (node (node (lf 14563860617) (lf 6641602571436743295004) (lf 7969885260326791331908) (lf 14563860617)) (node (lf 2039993) (lf 8412553067204515938358) (lf 2039993) (lf 2039993)) (node (lf 14832853149) (lf 1103478675661520916) (lf 14832853149) (lf 14832853149)) (node (lf 3326257) (lf 972854491231813644) (lf 3326257) (lf 3326257))) (node (node (lf 15235113123) (lf 1116987273641295912) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839556) (lf 9150593969139103825978) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892455) (lf 1130496976098770982) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 6789149498030877360148) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 1080958477629521964) (lf 747687700647411744) (lf 2483134469)) (node (lf 97318390292645) (lf 6715425585324827770924) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 119860995244116) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 7453160220494521352200) (lf 16175194289) (lf 16175194289))) (node (node (lf 96766755176584) (lf 1026938371845161046) (lf 7305703377987562766374) (lf 96766755176584)) (node (lf 1098979476296319140) (lf 8412535051706494795828) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061472918) (lf 136355146301546) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195139) (lf 8191246156226359771144) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 9150404801462079504412) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 8486457137089800208438) (lf 1564735) (lf 1564735)) (node (lf 123160269373654) (lf 1103489670912180246) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440955) (lf 8191102043237306908684) (lf 3440955) (lf 3440955))) (node (node (lf 125906229502117) (lf 1026920777309929512) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 1053954470104891464) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 1103490771766001706) (lf 16577781927) (lf 16577781927)) (node (lf 3457387) (lf 792716001010778134) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 963870384875814966) (lf 891809487940616224) (lf 1237127)) (node (lf 12819243183) (lf 7822257251347178405932) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369477) (lf 128657088397396) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 909801896485847048) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 1053965467436007520) (lf 8191246172719034187814) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 7822338320538517733428) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762043093) (lf 1103478674856214536) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326221) (lf 7453151215494289850380) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 112160655638556) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 123157516910646) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095064) (lf 1103490770692259866) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457353) (lf 8781559983183671934988) (lf 3457353) (lf 3457353))) (node (node (lf 127005875298467) (lf 117653516124200) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 1008926169741606984) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076801067) (lf 1130525564609478712) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375481) (lf 7305703369191469744150) (lf 3375481) (lf 3375481)))) (node (node (node (lf 42334217805837) (lf 119856096297032) (lf 6272640672762163413028) (lf 42334217805837)) (node (lf 16174686383) (lf 8633995055385167888428) (lf 16174686383) (lf 16174686383)) (node (lf 121510330671253) (lf 136353804124246) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 6789149491433807593480) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 15704612970) (lf 7453367412465659838520) (lf 14295408773)) (node (lf 66524279136309) (lf 119858847760436) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610379350219) (lf 1130484879725854732) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260711) (lf 6272586616372495335436) (lf 3260711) (lf 3260711))) (node (node (lf 516119) (lf 8634103132980131954716) (lf 516119) (lf 516119)) (node (lf 55531042086981) (lf 1116994970222919738) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 134705073340448) (lf 15772442819) (lf 15772442819)) (node (lf 3391829) (lf 7969687075554907602964) (lf 3391829) (lf 3391829))) (node (node (lf 10920724719606218145828) (lf 1026937269984591912) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5167996941) (lf 16643981384) (lf 5167996941) (lf 5167996941)) (node (lf 16175177963) (lf 1103512765085892696) (lf 16175177963) (lf 16175177963)) (node (lf 954848891969896476) (lf 8781623039076013375510) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 1335435) (lf 125353654517800) (lf 8781397861293667696666) (lf 1335435)) (node (lf 8633913990596238000266) (lf 15033172008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714439) (lf 9150639015030982262860) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058031) (lf 7231790284410349322248) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187975) (lf 1008922873824018516) (lf 8191183121224739258404) (lf 1187975)) (node (lf 6863008549520194945170) (lf 125355869110316) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 131956428636256) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 7969822176946659196936) (lf 2056379) (lf 2056379))) (node (node (lf 14564139157) (lf 9150359765465805717532) (lf 8191264204709729747014) (lf 14564139157)) (node (lf 1414164371814629418) (lf 1035927976699035702) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 1103490770289606676) (lf 14832804045) (lf 14832804045)) (node (lf 3473717) (lf 6272631652368769122316) (lf 3473717) (lf 3473717))) (node (node (lf 55528894275619) (lf 954862082686615592) (lf 55528894275619) (lf 55528894275619)) (node (lf 1468229558448218178) (lf 125356808634426) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 65427854647335) (lf 1130504672680280102) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375461) (lf 7231916391796985692180) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9463472261) (lf 11543863340) (lf 891802890870751264) (lf 9463472261)) (node (lf 130303739125925) (lf 7896017206044386557996) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839151123) (lf 8855446078252865290324) (lf 5839151123) (lf 5839151123)) (node (lf 974931) (lf 693629111553441800) (lf 974931) (lf 974931))) (node (node (lf 3422724115) (lf 1117010364661170262) (lf 7231952430489609371686) (lf 3422724115)) (node (lf 1499191) (lf 9150404814656219037748) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 1130484879457419272) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 8781650052977196253192) (lf 3449251) (lf 3449251))) (node (node (lf 981870491076804746) (lf 8855274910680699322396) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12819292335) (lf 116560447045686) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1130525562327777302) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682631049378) (lf 102259413696552) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4899528713) (lf 963886874261880904) (lf 4899528713) (lf 4899528713)) (node (lf 16175128805) (lf 1130507971886301232) (lf 16175128805) (lf 16175128805)) (node (lf 3244399) (lf 999881586956828694) (lf 3244399) (lf 3244399)))) (node (node (node (lf 145138219294724) (lf 1080963975187660854) (lf 972878680487821344) (lf 145138219294724)) (node (lf 16040452267) (lf 9150422824656682041388) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522515988) (lf 9150566962934502342742) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 15033491552) (lf 7453313361573549899818) (lf 46732801187861)) (node (lf 105015642841239) (lf 7896161325630509187124) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885015) (lf 1130507969201946632) (lf 16711885015) (lf 16711885015)) (node (lf 3440925) (lf 5682272791614206427148) (lf 3440925) (lf 3440925))) (node (node (lf 86321998758028) (lf 8265105201110486532124) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235326147) (lf 8855491097756464660534) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 1130525562596212762) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 6493929535256949604372) (lf 3342667) (lf 3342667))) (node (node (lf 1035927981531652230) (lf 136347495497768) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206375243971) (lf 1080987063388209224) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098538) (lf 1130525565012131902) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473785) (lf 8191183113528157863958) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1207006484530167821) (lf 126452897726536) (lf 7305658340891777351716) (lf 1207006484530167821)) (node (lf 16174686353) (lf 8265096202707324796972) (lf 16174686353) (lf 16174686353)) (node (lf 9003002017000365523092) (lf 125358956118106) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 7969741112153366380552) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 16644104312) (lf 7453376419664914595896) (lf 7822230220957683957892)) (node (lf 1405189058262908980) (lf 8486529193584326639668) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 121510733373595) (lf 137998104789004) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162411) (lf 7231817308207136849932) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 9150620974244193681436) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 9150503897146556252218) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542276) (lf 1130494776941264932) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539285) (lf 828743699054985236) (lf 3539285) (lf 3539285))) (node (node (lf 58827831877675) (lf 1117009263874179112) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 9150539935839179931724) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 630578716770140168) (lf 16175177957) (lf 16175177957)) (node (lf 1008892087498440732) (lf 828746997589868570) (lf 1008892087498440732) (lf 1008892087498440732)))))) (node (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 999883785980084250) (lf 548899)) (node (lf 102816082665643) (lf 1080981565829988392) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 117661435084876) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7231754255613330292744) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 963882479503720524) (lf 6494019616045590200356) (lf 112711552868493)) (node (lf 3557187619) (lf 8412679162496524402732) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 128657491050586) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 7010528434717234380808) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 85766739132444) (lf 8191264197013148352568) (lf 14429905047)) (node (lf 136901614297269) (lf 126455917625396) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029675162) (lf 1103490769752735756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440941) (lf 747674506507845644) (lf 3440941) (lf 3440941))) (node (node (lf 11476967587) (lf 136349911810076) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 9150539925943575281722) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676963) (lf 1103489671851704356) (lf 15906676963) (lf 15906676963)) (node (lf 3490135) (lf 6125057704176870785044) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 136348502523944) (lf 7231952423892539605018) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1053968763756265512) (lf 24741897609229) (lf 24741897609229)) (node (lf 7584096333) (lf 8265105231896812109908) (lf 7584096333) (lf 7584096333)) (node (lf 1080995317913600174) (lf 6051207670890045292552) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1433735) (lf 1080980468130512980) (lf 8781532974780047196196) (lf 1433735)) (node (lf 1387139475112869924) (lf 131952938975276) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653068487) (lf 136354743648356) (lf 135804653068487) (lf 135804653068487)) (node (lf 1941725) (lf 7305793433487435923464) (lf 1941725) (lf 1941725))) (node (node (lf 972878684649324680) (lf 8412526031313100505116) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015911211163) (lf 8633995060882726027318) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 1103472078725873686) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424567) (lf 7453223273088327909388) (lf 3424567) (lf 3424567))) (node (node (lf 55528894341157) (lf 1053941275965161512) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 128655343566906) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911075) (lf 1130514568285077542) (lf 16040911075) (lf 16040911075)) (node (lf 3539301) (lf 7969885233938512265236) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074117765) (lf 1116991672695062580) (lf 891803990382395424) (lf 11074117765)) (node (lf 792728653582860428) (lf 98967589650476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 9150611997831264501844) (lf 14698602707) (lf 14698602707)) (node (lf 1666396739890462770) (lf 7305604282303086018568) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 1080983766665396314) (lf 8781478932684030279718) (lf 12013707411)) (node (lf 65425170161703) (lf 102266661453876) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332425) (lf 137997836353544) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 6124985642184786214924) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 1008892084880998428) (lf 18143888236565) (lf 18143888236565)) (node (lf 1556664) (lf 9150548930943806783542) (lf 1556664) (lf 1556664)) (node (lf 6510338081) (lf 1130493676758532122) (lf 6510338081) (lf 6510338081)) (node (lf 3342661) (lf 7305793435686459179020) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 1008908577555300392) (lf 1368103) (lf 1368103)) (node (lf 5973286921) (lf 1117009263874179144) (lf 5973286921) (lf 5973286921)) (node (lf 136355549855972) (lf 1103500667773452336) (lf 136355549855972) (lf 136355549855972)) (node (lf 3359091) (lf 8191093041535610290198) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9731907717) (lf 1053944576715079738) (lf 972885277557686304) (lf 9731907717)) (node (lf 62125695672361) (lf 1026915279751938092) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 8855464093750886432854) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056518695862450) (lf 7305649318299359805448) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295408787) (lf 1080989264223535204) (lf 8781650071668893925418) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 116560312827956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1130514566271811592) (lf 1794139) (lf 1794139)) (node (lf 3293473) (lf 7231799293808627335180) (lf 3293473) (lf 3293473))) (node (node (lf 270363) (lf 8486484144393913319452) (lf 270363) (lf 270363)) (node (lf 15235375299) (lf 136351656640566) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 138001057775648) (lf 15504023779) (lf 15504023779)) (node (lf 3539277) (lf 6051225691885624573972) (lf 3539277) (lf 3539277))) (node (node (lf 31339370061863) (lf 1026932871938015272) (lf 31339370061863) (lf 31339370061863)) (node (lf 8043708269824413548682) (lf 15301640264) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962027) (lf 1103492972668338246) (lf 131407411962027) (lf 131407411962027)) (node (lf 3416479) (lf 7453367393773962166294) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 9060286504) (lf 6789140494130157486106) (lf 1204357)) (node (lf 129205167038635) (lf 1080983764853276712) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970472097464460) (lf 9150593979034708475980) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1648379043718709350) (lf 5682263782215928414216) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 112711552966797) (lf 1053954472319729740) (lf 7231916400593078714404) (lf 112711552966797)) (node (lf 12148170915) (lf 9150566939844758159404) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 9150612004428334268512) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147481) (lf 8781415865796572561416) (lf 8121147481) (lf 8121147481))) (node (node (lf 12416376981) (lf 1026906483658653724) (lf 8781650079365475319864) (lf 12416376981)) (node (lf 1515701) (lf 136351522422836) (lf 1515701) (lf 1515701)) (node (lf 15101305051) (lf 137998641659924) (lf 15101305051) (lf 15101305051)) (node (lf 3211569) (lf 855760899175350284) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 1008900880973791272) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878448541828) (lf 117660227125306) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 1103503965503078436) (lf 15906676901) (lf 15906676901)) (node (lf 3391835) (lf 7231862348601457147924) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 94567060275244) (lf 8191246166121964421146) (lf 2483101701)) (node (lf 1351106279510458380) (lf 15704342568) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 184725470445644) (lf 9150548947436481200212) (lf 184725470445644) (lf 184725470445644)) (node (lf 7584210993) (lf 6789077433839769534472) (lf 7584210993) (lf 7584210993))) (node (node (lf 9731940489) (lf 14228217940) (lf 6789167522324991524902) (lf 9731940489)) (node (lf 1387139475112755220) (lf 7822239241346715402292) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8191327264458147414166) (lf 136354877866086) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 925793) (lf 8781532959386884407304) (lf 925793) (lf 925793))) (node (node (lf 50031738724379) (lf 8264961085922410414108) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998013082) (lf 7896161326730020814902) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025162959) (lf 1130500273559961622) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277113) (lf 7231871351402665394188) (lf 3277113) (lf 3277113))) (node (node (lf 125905692565667) (lf 954863182198259752) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575395639430) (lf 954875276826345544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1103478677137915946) (lf 16040911047) (lf 16040911047)) (node (lf 3359083) (lf 6272586621870053474326) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221798021) (lf 100064618414134) (lf 891806189405683744) (lf 13221798021)) (node (lf 1062946280693858444) (lf 8633895976193365557292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 9150621005030519259220) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 828737101985218568) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 8191237165519779430438) (lf 14161207443)) (node (lf 105015777091763) (lf 1026919677798449204) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691792317210438565960) (lf 1130494775062216712) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195149) (lf 7010429357724455305228) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635348) (lf 8486421093999130017820) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 8412724203990356328502) (lf 1597507) (lf 1597507)) (node (lf 794657) (lf 1130504671874973722) (lf 794657) (lf 794657)) (node (lf 3260743) (lf 7453376395475658784780) (lf 3260743) (lf 3260743))) (node (node (lf 10847144912192706764834) (lf 12482723880) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1486237360156401730) (lf 1053959967663112264) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 16644964580) (lf 1103490772705525816) (lf 16644964580) (lf 16644964580)) (node (lf 3506547) (lf 6789167513528898502678) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1400971) (lf 112159514787912) (lf 999907975236206624) (lf 1400971)) (node (lf 167133284016168) (lf 7822338316140471222316) (lf 167133284016168) (lf 167133284016168)) (node (lf 121510599237829) (lf 9150639020528540401750) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007221) (lf 8781388844198808289288) (lf 2007221) (lf 2007221))) (node (node (lf 12147990677) (lf 1080990363466727526) (lf 7969885249331675054128) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 9150548929844295155764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 1130525561388253192) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162407) (lf 693631310576697356) (lf 3162407) (lf 3162407))) (node (node (lf 221207) (lf 9150593952646429409308) (lf 221207) (lf 221207)) (node (lf 46734412161093) (lf 1008908577555415098) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 134703462531104) (lf 15772475619) (lf 15772475619)) (node (lf 3293521) (lf 7010456383720266088468) (lf 3293521) (lf 3293521))) (node (node (lf 26940786647049) (lf 963886874261880872) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478159274122) (lf 15704342600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 1130525565549002822) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 819740903416971292) (lf 7969885235038023893014) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1335431) (lf 119856096297000) (lf 7231871359099246788634) (lf 1335431)) (node (lf 6862972516324592599178) (lf 1053965465221333032) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 9150611993433217990732) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090831) (lf 6272559592575707807752) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7527046286980976582794) (lf 13691314252) (lf 7305739405685070168100) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 9150593961442522431532) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 9150639026026098540640) (lf 135804653084887) (lf 135804653084887)) (node (lf 1121531563521802424) (lf 7231952413996934955016) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139159) (lf 774704902646890524) (lf 8191246189211708604484) (lf 14564139159)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 1130504671472320532) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 999876089398689804) (lf 3375413) (lf 3375413))) (node (node (lf 8338730055520019054755) (lf 11543085096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 61029808365639) (lf 1103478676869480486) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 6789167512429386874900) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 1116987274648551468) (lf 765702099425329184) (lf 4630618117)) (node (lf 97318390292621) (lf 6862999537914772619308) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (node (lf 16175177905) (lf 7969669054559328321544) (lf 16175177905) (lf 16175177905))) (node (node (lf 1204243) (lf 1035945571099918422) (lf 7453277330577507614758) (lf 1204243)) (node (lf 1098979476296319124) (lf 8486322028001467220020) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 136355548954736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 7969903241739952013320) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 100066027552796) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 8634031089679745056822) (lf 4228341815) (lf 4228341815)) (node (lf 123160269373646) (lf 1103490770423824406) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473723) (lf 7231889365801174908940) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565637) (lf 1053942375476805672) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 1080976068271767624) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 1130512369530224682) (lf 15503777959) (lf 15503777959)) (node (lf 3506539) (lf 882787994900365334) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 1008906381149601846) (lf 972874282441244704) (lf 1368199)) (node (lf 16040468655) (lf 7896044227642150830124) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 9150666041026793046100) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 972852292208558088) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1080987064931844192) (lf 7969903258232626429990) (lf 1220629)) (node (lf 101717107859607) (lf 8412634130898297126964) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 1130500272620437512) (lf 14564384981) (lf 14564384981)) (node (lf 3195157) (lf 7969660049559096819724) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230805) (lf 9150539909450900865052) (lf 121506572230805) (lf 121506572230805)) (node (lf 13356277955) (lf 8855464076158700388406) (lf 13356277955) (lf 13356277955)) (node (lf 15101313244) (lf 1130512368456482842) (lf 15101313244) (lf 15101313244)) (node (lf 3162443) (lf 8191327223218675843084) (lf 3162443) (lf 3162443))) (node (node (lf 819750800901554310) (lf 123151745351720) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416455883) (lf 1117012562409111624) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 1103490773108179006) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 7969786155846221561878) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1206988891270258692) (lf 123154362794056) (lf 6494001601647080685604) (lf 1206988891270258692)) (node (lf 11879686289) (lf 9150503889449974857772) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 9150593986731289870426) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295670933) (lf 1117024658043895920) (lf 7969876246530466807864) (lf 14295670933)) (node (lf 66524279136297) (lf 8412724202890844700724) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610379350171) (lf 1103466580496564236) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309863) (lf 6493947545257412608012) (lf 3309863) (lf 3309863))) (node (node (lf 778263) (lf 125354795368476) (lf 778263) (lf 778263)) (node (lf 46734412128261) (lf 12482838586) (lf 46734412128261) (lf 46734412128261)) (node (lf 15772442787) (lf 138003608223776) (lf 15772442787) (lf 15772442787)) (node (lf 3424597) (lf 738671705165398036) (lf 3424597) (lf 3424597))) (node (node (lf 10920688686960707141640) (lf 1035944469373550632) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5167947789) (lf 8265096220299510841420) (lf 5167947789) (lf 5167947789)) (node (lf 15906726117) (lf 5460866824533992112136) (lf 15906726117) (lf 15906726117)) (node (lf 963856091224653852) (lf 738675003700281370) (lf 963856091224653852) (lf 963856091224653852))))) (node (node (node (node (lf 1597579) (lf 126452897726504) (lf 6494019610548032061466) (lf 1597579)) (node (lf 8633913991695749628042) (lf 1053967664244621352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040845519) (lf 128656551526476) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994831) (lf 7305577260705321746440) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433745) (lf 1008922874092453972) (lf 7305793448880598712356) (lf 1433745)) (node (lf 1482805) (lf 126455380754476) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 136354475212896) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056429) (lf 8191183105831576469512) (lf 2056429) (lf 2056429))) (node (node (lf 14564139145) (lf 94568469331996) (lf 8191327255104513048646) (lf 14564139145)) (node (lf 1414164371814629402) (lf 1080963973643829302) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832803997) (lf 1103500665894404116) (lf 14832803997) (lf 14832803997)) (node (lf 3506485) (lf 6493992581253686394892) (lf 3506485) (lf 3506485))) (node (node (lf 29140078370853) (lf 963869282075574312) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468229559387750471) (lf 8634112156672061128762) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 13208400242012121219142) (lf 1130507971215212582) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391845) (lf 7231952420594004721684) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000343173) (lf 963869285632622644) (lf 999889283538255904) (lf 10000343173)) (node (lf 97318390243469) (lf 8264952087519248678956) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 6125012661583527231496) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 14362402902) (lf 7305739406784581795878) (lf 5570207763)) (node (lf 34638441930791) (lf 100067638165556) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882133) (lf 1103464381204840456) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 5534689831825006821388) (lf 3514795) (lf 3514795))) (node (node (lf 981886983818403978) (lf 9150422815860589019164) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015911309487) (lf 8265105215404137693238) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338137) (lf 1130534358420930582) (lf 6510338137) (lf 6510338137)) (node (lf 3547567) (lf 7231952416195958210572) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 918836583665713192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 1008922871206674504) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711999717) (lf 1103489672657010736) (lf 16711999717) (lf 16711999717)) (node (lf 3285391) (lf 6272631657866327261206) (lf 3285391) (lf 3285391)))) (node (node (node (lf 145140366778372) (lf 1116992772206690358) (lf 882809985133166624) (lf 145140366778372)) (node (lf 12819226791) (lf 102266124582956) (lf 12819226791) (lf 12819226791)) (node (lf 12544182333624451366932) (lf 119861129461846) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056371) (lf 6272631650169745866760) (lf 2056371) (lf 2056371))) (node (node (lf 10182836931262867980292) (lf 15033524320) (lf 8191183124523274141738) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 8265096207105371308084) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 1103489669972656136) (lf 15101272277) (lf 15101272277)) (node (lf 3490077) (lf 675616912067182604) (lf 3490077) (lf 3490077))) (node (node (lf 120956816408724) (lf 8412679153700431380508) (lf 120956816408724) (lf 120956816408724)) (node (lf 13624729795) (lf 9150639002936354357302) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 1130534358689366042) (lf 6913040483) (lf 6913040483)) (node (lf 3375437) (lf 7231799298206673846292) (lf 3375437) (lf 3375437))) (node (node (lf 8486322024707295297670) (lf 589864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314784459) (lf 1117015860944044104) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545428901930) (lf 1103490773510832196) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506553) (lf 7231979443291280621590) (lf 3506553) (lf 3506553)))) (node (node (node (lf 86321394720901) (lf 128652189450312) (lf 7453232293481722200100) (lf 86321394720901)) (node (lf 1080961229026328720) (lf 8412670155297269645356) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834291348) (lf 8634112174264247173210) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130791) (lf 8191102041038283653128) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 16644137080) (lf 7969885253729721565240) (lf 1237015)) (node (lf 1405189058262908968) (lf 8855464075059188760628) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 122610245066907) (lf 1103472078054785036) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 7305604284502109274124) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 126454307012636) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 112162668904506) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848542244) (lf 1103475378200330276) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359063) (lf 855765297221861396) (lf 3359063) (lf 3359063))) (node (node (lf 1342104577746755618) (lf 14227767336) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 6051162634893771505672) (lf 16175177933) (lf 16175177933)) (node (lf 1008892087766876188) (lf 855768595756744730) (lf 1008892087766876188) (lf 1008892087766876188)))))))
set_option maxRecDepth 524288 in
private def p41254 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50c09f86a10042003c0628cab037536ee1328348995708fc0b2478f8fce1e3a398c28924c61a646dd8cb50cee0bdc6e68b0b063e1cc439a87e90fb61c5c39382a7059206940e48ca319561aac2de8cb29b9b0c3c325865f1b9936ee34c88f50d36321c14492630c96197c329869d1b760bc417986971616137427182b718e214d464c80e501de149c0a08d5c9b9b353c92582b69b771a64931864b0cbe1a7418f87310fd21c5c18a8dcd1a9e492c1a082b704be09545858d9d1b76078415347d98fb61f62932cd5123ce34ca931c699145d34c669891e71a9d1dd63f38774a4c30a14154525f850a0c7a915c6990d3a47a40e5922b1a9549763558cb2a4b70a14153525980da1a6434e821d24af00848e752558d5a326268cc06d0d361a74015802d1a06346406281550281494e6a585d71ab117562ea925184ca0d32927c41f0a6d493634e82d3068132a60578ca8a49703148e745d584ca175491c52498b6218aa687cd0f249233d40a38cf8a49305340a48d0c9a1f343c6a1814b19f948de0979236a48f0acc0dd45d58baa098c922c69d24870c241a04d739ae605a469c5237850a48da919c30f0375348e9198d2302ce3492920cd6502ce05a46a591e71a591bf63f186fc8bab35e417883350d321a744cb8a5f154607841848a5303920a2418a830f153e2aa452382a70e421c5c39f87e90f4e1cc418e86ab0baa15fc55385bd153948fe0c1859b03a51bce3e986f2a47b07840f48ccaa4771f4c362520d83d2483291cd20f2472479c6a481671ac548e69078d2b02d2358a91bc2a7235e0c7a91ac7e90e6148ce0b4816f1a851c6638c82a6a463369c2cd8de88d9f1f94367522f8d361a646a48d590b3645d46ab52278afe47be32391ef0f39489602380908de3060c91482010de21bfe3f286fea42f106c9124ca980d600f40484ba38d3a2e8a359c02b190201840e686c1000e1acc3a4839c8d7332a491486f719021ae46738751244d32a634e869b0d3235246d385d7173e04c463f4c818dde1bdc35986b90d821d4490b80608e9b1f4c3a64ba18dee1e5c3a8470d8d3a1a6c34c862f195232045d081fd04d61c3435986ef245204c46a4522d882e14ea915c17d043d48a60c181cca44f0d541ce52258d36487a911c021043d488612d821ea43f12a429d51e780da479a90ec07704d21b3c3f2870ea43709b4389c6b90e25486690c8d5d02ee348a90cc16f02e634f290bc003073934be6a6816f1a5d485612f805705a2075a907d20f04be1a741a0521380a6484601e8068a3e747cc377520f85a20d32906c02d00b9482e15e9206a4131bbc359870d04d1481e1349173039548163f186eea4070c241a651ff8d3e1a7434c824b049e01bc12d91fea403093c8ffc187043d47f63f18748a3f71a7434d91f980da04fa8fbc69d23eb0d0412a834ca3cb197c329805500ae0bac8f251f38fc61b0236bc7e50dad47c618781bca3df1fa43e351ed8d3a1a640e2c06f0389457e038915e8f631f9c3d851e78d3a1a6c8f341c584b6086a0dec1bd002207126bccd790d3a1a6c0b381691abe34fc8f5c06d23cd47a60c181caa3cf032c0a151e58d3a029c1a051e38d3a478604f8340a3bf015c12f91dd830a075a8ecc05323b1476e02b825f030a07628ecc069023e475e059834ca3ab004c8e9c02503754746059827ea39f1a748e6c69b239701b40a151afa35e1cc23efc18f0322199a35fc6bf0fbd472608382eaa38f04bc0a751c58fae470e3f38718a37f19bc8df51c18cf20e6424551bf85160ada8dec6830cd20c2c34b51bba2ca009a8dcc047037d46de07791b48e471fa439151b58cd20a3418982b6a36703c40af51b18cda10fc26b851f01e211e28d7c7e90e2d46b6336828d01ee0ada8d5c43708b91f2e3e586468eef1f6c3bb51a9868618e435391a4a34f146c8d151a58d2a156a8d1c4e30ab54686277831f0e731e543cc8738a33f1dcc3c6c7e90f191af624583cd0f0613b435e8790a33b191c3c887db0f95466e24591998ee61dfe3f4877ea32f1a74196832f0532086236ec6dd0e371f6c38d5195862a0d1a8c9c27d04ea02b28c8c43b09dd463e31886a88af300840118578a31b14840428160a317196c3269134a313096c10b518784b208628c2c51d0c060e0c20451838bf2144c1ef8408a30312f48bfc43508b545f60078023071945ee0c48187066145e6196833122ef01bc0c3825b0431450e1af9142a2eb01c420a835f07dd45ce37787e30e190cc634e8330a2e3028429b516f883612a4299516d875a45ae2d485b30ccd45a614682b4a2cf02940548026a2cb06240c58666895f1a142578059082a0eb28b1c059082a0eaa8b0c0710d3233bc8afc41707dd457620f80aca2b7032422851598a32103a8abc6550cc212c28aac5190825454e34e8baca2a31a6434e8ba6a29f014c8a6c0b300d1452e0298068a2931d243f18768a28f03940d68026a28b095c314514380e210541f344b5896a195c25751418d42156a89fcce709d633ba89ec4490896199432782b5227706e40d88026a273181c89bc65d0c9e44d629086a8a267097410d5131831a085a2efc3cd0bbd1e7e3f3879ea25f19743278607225b1464354512b879a13ca894c0d30279449e2218445004d44960c6825903bd448e293843b09d92c6626184c5163144862128429181d) (q (ReplayFast.packedGroup 6 0x5926f7c3bd0912017c1cd8dcba3fa1b026d2c6b90d361a6434e8d511b6201b46d24dbd8d721a6c34c869d1aae36dc6d2d2230285359e0ba81791a7a479c6ae4c7f9b3e35e434d865b0ca61a642dd8dd90b3631fa6b1d1750b7534be0f48d668d73358c35c869b0d3e37bc31c8dbd1af234bc3178a0f03d248e2697d29f1ac637bc6de920f1af2369409681731a5e485c6e54dbda40e36f46b1869f1bde18e494f86b90d3637c40b8816f243e4b4a903cdbd1ac61a7c6f78639253e1ae46f8841b25a537c69038df09b7b358c0b88dbc9bdf4a7c096869d254e098c1a08def24920b8420f92189bdf358c94e841f083a05cc6f752a7a53e1a6c953817102de4b4c6ec921fa43e34ca95ec59f0f921eaa953c41f25a5481e317869b1911359e05580a50d321a7410f821b02fa08849034d639ac6094c6b3529f8d721a6c1de8bd8a4630d549534d6782e248c26b1cd63253e4af49584d639ac6059c95892bf1ae1358e94f92c91af2095434e8341057a0d0c1de81671ac6359c2cd81eb19020742964c41f25614a7e0b88d9f25a61ae496a92c11af24a7c34d865b0ca60e5c96452d58d72106c20f84171bb235e46ed859b06aa4ad496a92df8e961d663f28758a5bb01bc12880aca5b701c41f552d9816202b296bc27b01594b5695383cf1b620fd49438d02a5a705c40b98ddca59316ec2cd8c829b87136c2594da58d3e18e46d28dc303d218bc51852bd8d3614dc29d86a10cbe194c34e82550682156c1a1849905d54a7e6ec921702de34ca94ec6990d3a098c1a086270c560af431685950b5e4a7c6d281e92539374602f800307351c361de870d04c609746d88d9f1b7a060c0f48dd107360d3c1aa8ba31bb5374634c87490ea21f8c3cb87690dee10c40e6862d0b2a188a35cc69b25621ae429b8dd10a7548c6096869d02ce348c6b4922585c20d026e8c6a11b8b136c2ad4d9981624b42386c6990c4e18ac31685950e192e8e34d869916e301c41f7470d873e452421846b9a562106c35c81671ae11ae60b892b1083e35e420b869f0d322e8c35c86390e1a483c6ed8dbd0bae18bc659470da562107c34f86b90c7235e45d18417083604b432d86530d321a742dd870d0bae04c45d3470d9b8a369c91881e90e191ae60b892b1082e02ac096869d0d722dc46ed8cfda44a0d025b8c1312562107c6bc8ba3077a2dc235cc1712562107c6bc8ba3077a105c20d812d00b6196c32985bb026233f46d392311bb61ae40f583431ba133f6958841f1af22dc634c869d0bae2dc25d1c17119fa2e8c398920f1b612e8e958841f19fa35e420d865b0ca616ec0988ba30b364af46cc4cfd99fa1cc49204cfda562107c6bc84170836196c32985bb02624b249698cfd250e490267ec16719f94b4e350869f00e60fd4207869d16fd4b4602b825301594b3e1e1842aa59b01c434d869907de0d6400c83eb0d3e094c05680b122a9492634c9248a597106c20f8df0a59348c45d152c78ed210aa962c22104d14afe350869b083614ec95f8536a493098492452c3883e4b0634c825725094afe24a855aa57b1a7c34e862f0c722eaa943c251250d4aee1ac80b108254ae6015807aa56f07a4137917323d14ad61aa92b3877a0e72958c17302ce35da957c2230ba94ab6058834ca5573734954d2531abd4a9e2eb83d2a54b48ec3b652a380ba4a8636287d30e2209ba94fc5af1b854a760e8929ba2e609ba3e4c7e70f92191a94cc1e5005e017294bd23b0e214a5608e855aa527151c21852918d3a4a3e12a8340a51b18d4312527b830e49ea3a2c7d30e894a2e0e09289830e092a3a9c73d0ea54a1e03586990d3a08dc10d52858c6a189a941d1c524b54a06023823b24ff061c0dd527da3f6348a398c06f0e6149ee34c869d00de08d410e5215830a485293cc04b24ef06140dd527580ee017c939d23b0da149c63568be0a4df10ec29384eea4db149c648515180ae454238cc7e70e31499e8e780c502c9498e128821e8e631a6434e87309b9b04fc479805b061234368f3924b02411cce3f3873291e737344798d0d24c6499c6615263a4c604fc6e68d4d03e60c246a7526782320d326e6c8f31a1a37348a6c053007e45326adc6a10d36356a6e6c13f24c6330c6e683431a9e07ac6a4922585c2348a6e6c13f0cbe194c6e6830905d1373647991dd1a1935f63b8873d0da9356e2ad853491e704fc184834d0d42035c4798d4f02be0a946a386991a5234ae68789829a5301ac058823f244923ce06b865f0c960adc34c8b0a8e63063412c821e827f1a846ad813f02be1a6439889830d36321c6868335068e192c32e830f1616037462a847909be135c64c853524ce149c6ae413fa4c61cc46ad8dcd23ce35f4036833506920d1c47986a10d361a7409f91cf02ca008400780b124d634ac694830f195534a669481e500d233026bec33506920d1c47982c5239e00846be926b84a6075a6bec699061e0c545858cab196a35f40cf8aa304f2497237dc7c50df549a692a8cb49ab7492c6ad52678d3231c26adc731066a0d24398833524ce330c47992631ab607ac0f892689ab7353c08e8d5a91e71a6447952699a8e45446a44d5b9ab6350c35086990ab6152c64c526782320d1a8eec10f068d1afe35f877aa2a3094c8ee47318e6245426e6c69916c11cc634c873116c132ae036869b0d3a) (ReplayFast.packedGroup 6 0x19b423e45ef8d3217ba2f9c6990be517ae34c85ea856f19bc15b42bb8cde0aea15ac66f05691a5e334869686671a74199432f8d3a0cba195c69d065533f60369128827b01b409e413b80da04ea0a0c06d0281143634d850c875f01641d743b180b20ec21d5c0590755050e1e5814282e301bc0b84cf98cde45a2678c35f22c533be02b912499d704046784ce7820233ba672c10119d533860808ce699bb04046724cdb8202338266bc10119b5334e0808cd6999f04046694ccb8202333a663c1011995330e0808cc6998304046604cbd820232f265cc101197131fe0808cc2973f15d401349678bf21aa24a7c71d0e131f1438449238c061aa2484c60704911b1601e80af2295192e3038408876701641d942c38fa61b1402e414380d2197c329814323ce0b0a0a1c06925221a84325865f0ca61a6463f82eb19ba050c93d928702c204345cf8d0f022a041c34b8d5b1306197c32582b512ce0f344a7892312a6242417c8d4e92cf1a6c4b4494f89d60f346d68dd51b22078c484414399ba194c32f8c7f05d6253c0a186a102c21a640868d2a929f01a48f280b32421050e329865f18fe0bac350869b0cb61a7c0b08cf9242e4b0c2dd8d790286175c6ca8d651a0236dc0a4859b12ce0f34207894e99f31a840b08cdd0ca6197c63f82eb0d3e4ac46a18d5d19f2103c2ab854707ea25340868d0e8ebb1cf43ae4cdd8202330c0b38cc698ff0d0c0344b9f8d421a7c207406980d20d22386c023072505c634c869d24c501a60b880691ad204b40b49264858f01048a7406982e20d1c163870d00d11d2631a827e8e1b02cc90940698d420b1c08c80b300a601b434d869d02ca05040078068858f04040b58cc682e30d240b882c70e62050c12986990b624a320b8c171069110e60c281be82e305c46ed82c70e6236c43868d790bae040466e80b31ad2015c21c470da5a60b1c1298699083e4a1237bc06f22651bbe12e862a8db7014c02080688d73106c2dd46b380de1a7c34c869d2402086a163c2c7069110e69088ddb0d421a7c34c8d03081e05841fa814912a10b1e08086990d3a0b1c0378251043e1acc21c8cc28d671a74163869900de094410f810102e2337421cc0b307d50fbe3558c8887d7005c0088068858f196c32986990d3a0b1c0a1817102de4b4c6ed8d9f1b6235e469992170bae16ec6ec8c7f0b3604c45cf42c7858e35449618d66858f4b0c9694143a55223ca080c69d0202050c12f834105c20b1c1f58d230872105c90c43eb8286483c08042c78202050c34e825f06820b441a682c70202050c34e825f06820b8439892190db610e420f8d78858f04040a1869d04be33f20a1c69b0d321a741f58071058e050c01183ef082e10e2163c3eb00e20b1c08086b90d361a6434e8d491a9a1acc6a5825b0682087c15e80251a5e0fba359c2c70d7235346a481e90d321a6c1f591751aae0f2c3598d79245e48a41de8c808d67040434c869d04c610641a08627057a18b495b43eb82021a6c34c869d07d601b40a1802124420fac8f386b31af21b6e35c8dcd2482175c6b946b382020b1c19a869b0872107c29b853b253a14f4240870c8873479c21c816902ee35da21ccd2502da34f21f5c2c702021ae434c869d1a9235340f483eb00de47b412d821f04420d040be920a87d707a435c8d5902021a6434e92071a96098c1a082bd256e47a431686f70c4e18943cb841d0b2a1d4495a8d56858f040435c865f0ca61a7412a82c706820d0c17591e71a92350c0b68d5d242e355c9618d79240e166c1de86b2858f1a6434d917500e2040435c865f0ca61a7412a834106860af417580ff23ce34c46a48d5703d60ef403286c10fc61bbc91542c3a5220d0c17541d38c5e10b2080c3490d72373434d86990d3a34640808d5124ca35e403681430046074c2eb8ddb07de105c0bb8ddc83a704046d282511b61040668c86a10d361a7c34c8dbd02021cc41299219240e01c41f583ef25764b42080cdbd0d721a6c34c869d05860404038917507de355c011814282030b0c68c8dbd0d72373434d869d058e01b48f381432432005401180b704a237bc29d848108721b6c2eb8da71bd234e40c182c503a6040236dd1e702ea34b221cc1751a7d074e36d87bf0dea074c2ca83ac858f1ae46ab92bf1acd0b0e68c8dbd0d721a6c34c869d1bde14ec2408d47079601c41f583ef07e20094011834f06b2473c6a98d5f1a9248bc01883b907421d243a587510fc61f943cb87410d6a1bdc1bd837924c61ae46e685611a96060c914923f0012079416382c30872489a6a3cdbd0d3637bc29d84810a6e0e5c68c86530cba351c8f38dc29a8f1ae46af8d491ab2481c2cd835524f60e846a3875102fe07943cb86f703994866350869b0d3a4862903c6b9255536f635c92071ace02ac05286b91b9a4b2c95f84171b7a175c6f452079a32481c34e80ab0d32029434d81430042087c8f386b91b9a37bc20b81751a7e34e42eb8d2ca40f1ae46e68d5f240e1cc492984171acd481e35c8d5f077a37346a4859b0d66494c20b8dee8d671ae493d92871a8e33e40f286b29bdf1ae46b34d198d721a8434d869d04ae481c6a8806d23f6050c00a80c51be21ae49328d511a32106420f841d1bb637746ec83551bdd486603691fb028600540628df19be202b2903d2c10d72107c6b34df18162))) (q (ReplayFast.packedGroup 6 0x41a288dd11b0a8e419a9c0c0b1046e02529bfc32702754df61e190f6a6f710741d8537984a2086413f93778bea17aa9bac251046a4dce0c38216a6e31aac5f9536b80aa4daa975c44725d54dbe2b08582a6db0fd41f98ed0a6d7016425a536980560fd403c4d51807635429b3c06f04b602b271dc5f90bd938d671d85d71c6907fe112818303fd4d960278026a6c715c49b0c6870ccd4d7e050809f0c4d4d7613b8607010e092a9adc5930c06181404c43eb815602841f581d8a6b318bc1375357893a4d56065810aa6a71254991c41b07613d9620a93229ec73d8c7b284951ec14d461938d02a69f094c13f534d8d060c1c34b534b816202529a4c33905260caa9a3c521011e05929a2c41f22894d0e18982b6a683145c2ad533f8f464cf62af857ea67710d425d845ca6731cf43ce52278abe489a99bc0ef056d4cd607b9333861e0ada998c5170d514cbe28b8476a65b111c283532b818a04ea994c44108ed4c9e2fa86a8a64b0c5434b532386be0eb23afc7990f650e563af83f887170e2c0098394a64301241ff931f86b20e3298ec721054d4c6e3318592a63314ac2a953178ec60fe298ac511088211e2989c28d06614c463ba879f0afa190422d530f888211f2986c30f05754c2e1c1847ca613041c983c689096d4c1634482e8a60710fc23d53018f5e178297fc43f08f14bf61c18592a5f746bc93052f98d12041c17452f7841e0cc297ac4b90aa54bce2b485eaa5e3144c1ef8504a5df1454975475f8f521d7a976c689020e135c25852eb826e141a974c7910eee117207cc0f908f94b9e2b6856b004d4b962208504a5af09cc96b52e389be154a970c0f108f11cde3848736a5ab1b7c969c0dd02a14b2e3858230a59309e41a452c5841e17b2961c11d02bd4afe107832aa57709e431c52b7850a0c82958c18704311f663ec87b2a5571e5495352a98ac21782953c43709e54a7e12d832706814a7600781baa52314848c680ad00d60582946c5130a154a1e1ab83aaa50b0124049527ba5b62dc41ac9154a4d70acc02581c0a4cb1b3c3a55263873a372c0304077829a01da929c66f0cd60702924c56f0bd5491e28d8164a48300c41dc839d1eab372c02f4f4f9eaa166c7a7523f8a1e146409e800f012548e601e8092a45f14c42238504a457032c09d522389fe33f26a5c0a1013e352c2b78626a44309546ec827ea43f0344146813aa43b02cc90cc0432295485e223850f0a561412909c10b093204aa908c1bd037e0a3c15b4d9f86ae12a46cf520b806e0fdc03d4dad8bee36b2903c13b23f2034c2824b9f8aee2e7a900c51f0d514796290809486c70d8c1b08666a313146420451878fc60e328bcc43709d945b60bf929923e6072a8b4c28b0569458e02a80aca2c300ac1e183f722bb017c9398078a28f1b2c3b88430a27f17e42f85133801a452a898c03f22951bae39786ea8e93095c3a451298c020932892c6290c4e37be2b785f09bd3152c2154ddd86a20e6a6edc617015937662ff86a89bab030c0854dcd809e0e326e1c7e3072136f620f8d4a9b6f0b8c16e86669b63098c8ae4dad8ad217c26d3c6d90da136962fa85f09b3f106c1d546f58dea47a26cac2850639364631685c89aef0fdc03c4d738a3a11e26b4c02b00b9359e01281c09acb0d5c24a83aa9abb0d5c1c64d5b804a0e3a6acc3c700c9354e33486a89aa311640704d4da2f606ea6a5c2630c51351e1ab83b29a8714743544d3fa2ca070a69ed23b00c134e620e8d3386ae0eb2698c6bb0e2d34be1a8839c8deb1bd439782fa9a5b06ec0c585f09a5716441c847878f0e1f1a161c02b00ee0b0c3684ba1a47601923f4c5910fcf0d5c1c847e58bf6092a134c6c90e2609a23f1c35d06b6199a122c2450d511f6e20386a88fa74b1404847d18e461c5a3e7c03504524872176c43706de116a172c2e50cb20bb23e6cba107391f2e02c916c895f12bc25847c581e6451a3e1c69d22f11f0602592468f771a6c8b047b5820244fa3d0c7db0f951e0e3ed87828e4f1f6c39347998fb61e82382c7e70e091ade3e986b68e5b1f4c39646d98fa61b62358c7e30d611d5e3f187ba8e7f1f8c3ab473b8e7e1cea390c73f0e411c2e39f870a8dc31cfc37047958f321e523c3c7990f0d1dee3cc877a8ecb1e643b246df8f321b7a3d7c7c50f691eb63e287ac8ec71f143b147558f8a1d523d1c7c50f451aee3f486ba8f531fa43d7473d8fd21ea22b2c73d0ac91efe39e87c28ee31cf43b847478e7a1d1a3cbc7970f811bb63cb86ec8f171efc3c5472f8f7e1cba372c7bf0dc91ad63f286b48e871f943a146e98fca1ba2323c7d10c8d1f1e3e786468f371f3432346bb8f8e191a2b2c79b0ac9002635d80088d6f1adc00446b58d6a0022358c6b10011349602b926a9a3301bc8c34d0380de46221f3c07107cd02660358098812b01ac04a42b98cde0ae20ebc05703ad0fa603883e887db01c41f645ed8d3217b20efc05703bd076e02b81da83b3015c0ec41dd80ae077210fc06f043d085e0378216843301bc10c421b80de086a680c06f22610876037821c865b1a7419644798cda11e2283c69b0a0d17c634c85f08a131a6c284450b8d36142a282c69b0a090eb602c83ac82170154085409380d6024a048c06b0121025e03580968b2719ac2c9447f8cda11fa23dc66d08f511de336847688fb) (q (ReplayFast.packedGroup 6 0x42bc86085d7218d23ee2b088f58afe236698e87a6918b01ac0378605036a0932461c4e10d2d216e28c885a915f212406e8806911f06842c2488987ea0fcc773486d803a075a430c4d92739210e27186969007146440147278e4e210a42dc07100d617e4207485186ea1f1e3e388418ef6116a41ec5fd0d51205e290840e902317c42f985f50c5120067be8f6d02923b32393c31511fe1c9c400480da7521c7a400c8011079200e2ff8f6a90031aac3f988fa8fff15fc3fdc7a30e391fce035806f04f23c3a3f7c28305511c9e393886c8fdb01d41e68f268fd7145c26992fe8f833ddc0a48ec48e4f0c5447f831b00d601bc03693a30f821c9c3f687eb1a1642c47ad851d102e204409780751de91fb600e8221001a48cc3f680a3003a075c04d800d00de41d43f7908703d2452c72f47ef80da01bc80580a3003a075c1a188028fdb028c00e81d700de067c3fd87ed0fde059c82047ef80d601bc0f287f31c56380c1a18e871c9a0b140a487ee8fdb04641878d0b0fd91fee04d800d00de01b480981e522963902393c7c10d4e0c6c18a88ff2746028c00e81d70442026c038806f03fa1ffc1a187270e9217ba393c85b10021fec39390b10a2e2362393c06b00da22bc39347ff814635fa3fdcf7f0a1e23623f9c1e503c23a0a3e0c31b062a23fc9d18221118e007447a88510fe61fec3e08d0b274d1fee3ff88510fe601bc42085fd0ff640dc0b48fbe9007422446287ee8ff70c3c40647f38442028c04d81fd111e200c3fd827f0fe5200e0fe88d88fe721843f987fb8bea21023f9c07100de36b43fd87f30bf221023f9c7f3025e22223fdc8030ff6230a430c0a500e201b443085390a11238e8e1925a911f01c4006806f003a06fc6d688d890a30884006801d10a207f44478ef724663eaa447c2210146026c035800d003a01b413f88410bfe17d42fe888f1002208c0df93ab11c52146051801d03ae088404d807100d601bc0368ef51f5e404c8118edd201608a480f834304fe210481085ff058a0fd44284ef780d601b411382231ded2036406819f034e2072406c80d034221127b5c07100d6103a78fc1a11e1315842bf48f5862a23fc9d193ad1e12202c68581fd11e93c26463831511fe4e8c42082210146026c2fa827f1aff0d041a44d0b80de3dac685814902963dea685cf6b00d601bc76481471e112316035806f1e3a052481b484180e20034037801d00da1aa4327866f0c9a4e94929850b0be23c7c6858841118a35fc40b4f1f801a0074929866f00de1fb43f588011aff067c0fe8d7e9a1701ac036812f19ee342c0a68d40918f028c038834100d11fee03588030ff6231c40b807504ce068478f4803a7661aac40153b380d601bc036812f00ea3eac77b82231de94eb68588f5b014a156c2ab84d30a754eae03a81a11de13dfe7bf8800a7473dbc35688dea11342247df82c520e94e6e1e684ec9eb701c403685111eb543868cc845ca163006c006830f01f93f460fe83cd21c23f4416290b0a3bb117486ec2a9201b1c843be4fab80d601bc0368ef1201608948064f5b8882142a76ec00d003a48ca457c8af058a3d6c7d5814d1db93ffe2d38666915f01ac0368ff91ed20534779431b8636006c08588af09ba23fa457c01b02160c6c4574f0f8c02092a457c8ff066f0c549ce431b9e1e22bc18d833686ef1e8c2be4337866a028c04d827f06910c6e457886d06ee0cdc787880b066a1a9c038806f23ba0d2418d883d1ed607f447a86350bdd0c6e00d810b00e201b4097831a9ff7068499e4f6b80d601bc0368ef51ff605347b548af866e3ffc35588fa86372334457831b088e126428648af80e2485c28888df099222ba787c3771e1e202a7ffc6a700d601bc13c824a9e1f028c1a08f0e9f37028c04d827e9eff04bc4624f0fa3ba1c9a77dc30f068d236635688d4866f0cdc08b884381460d041a347ff8d5a1aac46c4337866e006c085886111990c6e035806f06363cec0a58f9a8e4f01ac393939b1efe052c787472780d601b439343378ab60cda393cefb1ffd0cde00d810b27564bfc1bb886d066e1fbc86e812f0ffd0cde00d810b25fe03fc393830f274e1ab444f884301ba0cdc9d147ff80d601b49d68f748e4f1c9c19a83468e4f19dc14486ad0ffe04bc18f87350e4e0b2c17b881aa7630b1c1a653af8cde1aa29d6d005029a3c029d5c0a3068247729d4c77b08b94e9e35687fea74b006c006866f0cda03f2430c07100da2166223850a86ef21841a3837710da03fc035806d066a3dbc0ae80d701de4e943568858a74b4e8c3568842a74719dc14482f505524e863e882caa1bb214c26488589edf01ac036851b02c12186035806d021e05721bbc86d00363dbc08591b1028a01ac036815d02c2035c077810f021a148428a939d112a232443088ab10920ddc179882886ef10dc038806b00de498438f877b08c20dbc1ba837711d636b447883cd1e823a6c86e81fd24e94e7e035806d02b94e7634086969edf01ac036811102b93bee7b7814d1df54e6e0a381491d9d3c560a58f14a7331a0426e8696a72f09640c681d8a72b094c9c55393809202529c8c9f513c20dc44e9538f8c761904245538d83260654333538b830a076296fc35507424b7c1e9538986b610fc1c6538782fe1ac29c2c3550b360e829c1c59b073d446e88d853f0a96) (ReplayFast.packedGroup 6 0x34ae053809d0c6e173c302827e91ef164493548efa3860aba470c1691ff120ce00c800b1a55209602c8055104a20cc7ed816920b522d602a805301ae048243ec46f0d5120ce412805900aa21f44198ff0912305a47c1487d904a0164419816920dd20be0a6882e906723841898429084622d485884e50cda21f405485330882144423e889110661aa2448c019001622441c748e591ca400c0a58f1291cb05340a38efe912319ac35486030bfa2242419c5ff1065238645283c3104a016402a8019001622d447788e107222392477c05500a6135c09148e191c20f0c02c805511cb3f940b4906491c30f1c43e805900ae015485888e11f9a05a482348e18b221624335857b00b2015400a801711c23d8c7dc8ff11f8a00b424b849102fe079494c86670d861ba40d5829f02d63f84167829d064a059c7d848e18cd6016400a801702ea05bc0b49061207a400c83781e5092e12448b68667057a0c94187829c919f147498548b787be17aa45ac8a5078e209402c811d20da015402c81691fdd229641288a380a60164729805300b201540b48e32913b181c0478412904b10a41898833104a2272450c4410a22047423e481f8152006440f489d80a60ed402a83bd1c6205a4728487986aa0f3a412c3bd104a21e244cc015226a04f243cc05500a621e471c81691cb121e600c800b072219ac1c6883510fa02a443c488d81fa048243cc5370a261aa2412c835077621f443c88250cda21f4054853711031444354487d8152014c34d853719cd21e641a846f0cda1aa243bc8731c2237dc0a48e0e90e721cc6fe814b1c7921ce0a681471bf521c60d38584906b006400585ff0b1a0e3a419c6ad11ed20be03c8da701c1207e2ff85f507d1204e9fd8e98901f0dcc21a93e123810cde003800124c50c4e18a831309c20cda22fc03100be0dec3a186c2866f220c19b85c30b7e3af406b831309ba203c22f889d0852229222fc313097223bc214845e901f0c4c26e83c327d90cde75e80d70626207c43b801900160e4425c86690152016402984dd101e170419b8881114a239445c842306e610d4448845d19b61de43d1888f106a181c35485130a663ab41de9116901f0c4c26e8ebd01ae207c43b84b9101e21e447088b527fa2282407cebd0626137406b881f0972204c438888110e621f4476843508ba203c417877903424cfa409cebd0626137406b881f10ee0064005839100b2014c00b888d11462264452839911da204c0df88330342427c1e18e66911b108c18984b906e6118c3bc87730f461dfc446855f0af9223645b88cf111923b613c834c919f0c4c25c843523820dcc05480530afa402c9c788ed077a460c2998eac90ef0c4c25c8877113a233c46b84dd06e6170422fc8b111a610d48e0919908bd207e00c800b06263af41c880d70972014c3578877113a233c26e8373116210d422f87790ee61e8c3bf857d271e0ef440f8e9691df235c47788b927fb10d48e0919926754fee1de83c321e53af602a80530241207e05480a700b2015c0298019001614e475a8e7f1d5a0e442df85c30b2218a47368ebd03c6207a9fcc513275d4fb6054805900a60ed429c8eb49fbb01647ee93eb877a0f0c7d14fdd80b2014c70ece1f076a387240fc59b103d0cde2e0833690bb0064005858d0721215e21586af0859213e30286a8904b01640298eb9077a447a189d3ed06250cde407842910490c4e19b805900ae014c00580171d72436488f83bd101e07ac0f2910b215a0c4c186884f03810cde19b82f1102b01540298128866f016402b8055237a0cdc18a93eb218a1a5c8808fdd0cfe121c40a484f8b7e170c4278857085221740e488eea4830d4492050b5a0fa07bc85a53f780b2015c02983bb078e39e29fac37320f534c669882a6a7e71fec2be484f8b7e213a74ac1e103ca3a529f8c8d926794fb69f880a900b2015429c93ed0a6d215e42b81c911a54fc605486810a714fbe3a1837890ab1a0c34b4815916e21540e48814a7db111c25953eb81524e7429c53e9873238ca9f3c51f0a420e329f2c5150d514f8e8069260a7c3466422d53df84f206ea846c1e903ca4232427c84f039221f29eec605036a4f6e98d82b4a7b319e43c391c0a7af13f41f353d58d8e1d3c1de8dd0a7a71a241b153d1990207329e7c21f279b0a4c19653cb8a2a05929e4c351076e0e6a9e3c17f039934f669e876ca78b004c00c801f004a449c23d53c38e8a1d6a9e0d16707594efe20e83aca77b16dc9c5522584be48929ddc0a1013e18aa9dcc3ff276f0d641f346b7806a060411386b70e0208029dac4ff23954ece3ef81d6a75b11249d5c3670ccd4ea604e809b06b2013401353a78a02450a9d2c51307ae48ba9d1c3890096164a98ec7af0f2548ce39087e10d2142c602a80530245422602b81d9003a02b2843c69d0d5140de21f90238d12199a810c443071d407e1b984630ef21df43d187210b06190c155500b86e63efe2b0857c9f5f18f431f91dc9f57146c2ab4f7f860a46fa7bec4470a0a3d9425b4f7b86e215f27b6c1a505561c7438f87a30ef615fc320845c9e4f0dcc9884f0f8d4e3bde0b0815f008a025276ec3df08213a1e3b287a49d071a2425640eb852203ac15c4e4d8c1a158c2ed4e418c0e023c125470d801e1c32701c049013137be038806f1bdd206e357881a9a17)))) (q (q (ReplayFast.packedGroup 6 0x22961988340913316bc9df4891831a3462445c2d3253d221e85a81e9212121ce20b85010a6d21762fc857507ba17aa40cc81910ba24540d2891890bb067c0d089269033240448781a71205189628d91988c47188c05586248ffb083c12447db8caa193432d86610fbe094c0ec475d809202420ffc59b0399002e04e800b23ca024201cc1ff00721d741de805500a60eec71b475d80aa014c01c81ff0eba0ef4712475d83fe0ef43ae803903fe224406b805500a6006400587db1bf2053440c885d071a1ff423781649033224401c805500a61f6c6fc814d0eba035c3fe87f78a4205923edc0530072015465f875d198222d40ff885d1f9a1fdc34a8d2b1c5a1f6c029805500ae38a400c800b071e164471381e110311d7601c81ff10ba4abc854805500a633043ae485d877a3e9a41ac51d08f920ce3278649096d209605480a70c62189a1fec43708b500e681e8891017222d40ff805700a6006400590b111ee42a41fe90df007201cc01988250d4e4abc23793fd071a20cc44c83f10a4221cc3fe80791c96395472486cd06aa4e1a412c3fd11ee00e4039883502d205dc41248358032002c1c6885d081d209681e90b109be135c4528886807342c401c805300ae05a4725475d89be3bfa01cc8f7207a00e426f885d255e22d447b83fd21be387a1d0c6ab11f900e60ff8891207a42c447b83fd104a120426b81690032002c1c683f1017202a405380531caa0d544198e49007205fc00487530eba4e141d083d11cb616542e8862a904b07fc45a903d216223dc1fe90df2152014c4458dfd1f9a221c4128429091222e441a86a8910f42c40ff8053015222c4244888691171fdc46e48878a7239621fec8f7207a006400583fd071a0e3c26f84d703fe234c445888709122092469c423084a22c446b83990b7a234a1fec8f7003202a45d190a907f60ff435453518a0204f2887c4b709c9441e0dd8592a1bf029c922806891ef42c40b488f6a1630ef40ff46bf886e1afa827c4510ccd3c060a681471e0140f644880d721613f3600c800b080a4fda451d10f220e175c86f47f580aa049a18bd315071907fe02c87f520b607fc18b90548fa71aa431b827e862f016402a8fb9068605d483041ff9122016402a87f51f72015c82388a3002a483436086fd02ea41847e681450fa63c4c472937f0276413c18b81fe8fa7224445187f500b23f340a28057208e4834364871303d2027400587d29f9b016402a8fb90172035c02b9047241a05d483086c30dd21b5c367802d01c2114c02b8059208e07a404e80190016005c1e18f6310660e341c8903d07e215ec0bf807903523c4c1108223080a0244827935102bd1fd644888a300b2015c02a93ff0fea05a47e68fd50fee483436386e502f51fd63fa88b48fef14f49f047f58fea228c1e183c702d201640298cdd00aa00640058d371fca3fbc34a93e71a551fd69ff889101ae015402981230972228c1e187fd09be136c27187f50fee201421a86750d7e1a429ffc891029a0514451805900a6337404e805700aa002c1e183c702d234dc7ed8fcd1dd23f947f780930122101434a82211a563f5490681e904d134ae69586a8a7fb0064005851327ef11bc1c653ed8a26103a3fed3e10ff922d645a8890a123079484853e18a8e20929c7c14d00f11ad60c186b4a55f00640058517255d4cfe3038090a4c717fc896482f806620ba7eec66108f939463ee869091ef016402988c19ca20ed472948919182224402c805311ee3a647d8c3b51d2d23de47b8891023a3f727d3c05500a60ed47184e0d8d4e155a460c3c3077a224447b805921e604747d14891918223dc08e88911f4e0ef4029805502ee38327d3c8911f4e016402a81771ec13e9e460811d11ed395e02c80550cc2195425b4e218efa1c8415748c191ee016402988c108e6386c1de8fa0918323040298cd710ba387e85486a89183014c66b90a911ee224402c801900161a9c237838d0a32144c1fd88991c3e0ef487e902909d623042a3905a9c3f014c66b86a70032002c237838d2152144c44c83fb0a323a6c72184eb1182151c72746bf8d7e116a47bc8910a4a016400b92631c3e1564710933f1f620f1c83683c30a8e23dc88a4e218a4a15641dd83bd1cad387e02c8e1f077a0f1c7d34e1f80b2014c7108e1ea4c7016493183bd078e43fa9b5c3c31bbd395e292936b00aa014c72b8e370a8e1224458533f8a4a4dac02c805500a6394c759854b1c6612144584891a67e0ef4448530b834e3af61578e118ff61612448c8911c223af499f83c700b20f0c9859114a67f3af4708889100b2014c99f8eb307824c2c753533f80a60eec1da8eab2617156c00c800b08ea4abe28c838ca4c701640298e9907763a728ccc6010d5142a600c800b0cda19ac1c84ebda15222440298ebd023a3a7a75ec8911c2242a475e80530aa20ed408e84df19ae336477f8e96a2db4abc66750d38286338275ed0a91d7a2242854c8912152047402c8055077a05a47ed50a980b204747e2c3bd20b53d8e1de90649d7b0164029811d1d31384675e88dc91ef23dc7b18e109f63016402b93f721a538461e390a89123384402c805511223d827b1c1e5103138461de805300aa38340b48e109c430eec7104eff90ba1aa275ec53d104938e633086550965383e33791349b4f173c2e685670b25) (q (ReplayFast.packedGroup 6 0x327c6538c2525520dd43d98fa50eee150423153cf8416081c0fd83cb0d5a2bec608897119220dd406e92a91a361ecc843871b09fa50bc9e78b54a923470ca17548f8a1e421aa46c1a52679522e1ba917ea88b0dd4a22548986be10541f454878a2a50ce09b9432848b00541229467802a144c843866b28cd091634e82790492092c1028401048a2dc4328802328ef04f419854678a260f5c34e80710d5209e49ae86510492092c195808d067602b400b81c0a8bf0cd496452ab8cfe16ea58ad26105520a0c58a51398d0a16ea6afc071224e11dc23c835901d2009a4dbc2f505f226da44ec359113903e628e838501f135263d987991f7d22762708476802b00546a48521011e2274a3b8d57a396058244ec5210d3a1aa4334889d1f5652026a4d1752272506ca2f91f9290e4aaca4194850a32256461a8b89025e354c329865b1aae35246af85bb0b363142955d487227207ec1e592ab284a522c3558bad1916519c4c352aba272521ca3481fb07965064a3d94890b7e523464e8b9718f225c464a812f25563932a46c6af29172614644946717551ce639c8320a913522464892a90f721cec5cb8c7912e204bc95b54898d5e26146448bab194a04bc95592a8a90f44e4a2f92baa5eb4bd435786ab187d4bd661e86ad18ad44e634e92f52272520c28c8d53290b31643558c5aa9073164a3ec6af18814bd634e81fb227245d41e5947d0a3244bc6a9912d284a23e4324866b0a32520c3558c8b130e329c21b80dd25521ecc3bb92f508b9520e4c28cb71912329406e843725521ecc3bb845d097212fc2568c72a8fb5064a3e9481a8fe32743558c9ea8ff1abc3568cb6a8fb0f2ca3d947d18f225c421b80dd28fe1ecc38d877708ba12e48de8b550fde0bcc50e547f993a4aa47268c910b7e3252a3ec6af130a322406e919f280631caa3dcc9928f31abc6595419a8322beaa3bc0210046087c0558b70a8eb004c0e054738042472aa38c0d7055102a600c80a8a8df1124013489d913a4aeaa36c12d254d227620c8b7106b22272054c0a916e151ae34284ac8d03136434084aca8d314642ab5467825e4a9c39c92b6a8cb1dec3d2545f88320974a2f5463a63a13caa30c41925754aae95587b6a8bf087c0128b70a8bb136c256545b8992132c5ee545985d2515e065813ca8ab1f5c8e187750552191422e519fa246467c99d53cf86724f3aa29c4190c4d3886710845ca8a3158485a544f8e360abaa26ca2f034a328a5dec4c3099a2ef2a25c027053651262258666a88f10dc953919f08b551162b0875f8ebe15f2a20cc8b195e2fd463a83990a4e447a9bed37d1d3950d632486a8a6034c043c95139840e09e41028b710032004c89c824f04f2082ca0981c0a27309e41028071010e02b2102c4190c71005610280149e033c040944205a2720f5c1ed8071286a023c2899347040a0582a1ac017014e087a102c135288a081412894412869511610f80ad030e510e13b824ea883012c12751afa56e46bc92d475f8ebe178289cc513026e44e4283543f8cf247baa1ec1870b2550ee06e933aa8630dcc8c04015802a144ca188506a8730eac2dd54318a2650c2a1bc64f0d5150d610f80a7004d50ce28394318c9e1a6c354542f85ea1fbaa16c387285706dc2c948f9a4ba32d21d0c3a111f150a62718552a84f1aac5865425961a508e3558b0ea8430e1c209541f89ca048aa0ec30905c9505e26384c9129142a67108462802b42a4a0b8014a837063412c821ea8331abc5865417801e04ea00ac5130d36005433586a8a82b131c26484bb17a1504e31c825d0b7a18aa00ac0150a26104c1ed8390a153005428983d707b61a6c038813904161aa48549413004e19ac3348413009e093c13d85cea15342a4209401587ae08dc0438014a827081c056401580e200541a44d758a7e152c6ba401584b64dfc00a80aca8231914154540f8cee2afaa06c4c709922b4271bc6751c6d240e03589028ffb17ec3fe508d83d6423276ec5131db940de3369036a47f146c91f4077806601da93ac02b24e94f9e28a93e6a473144491c48f7809e23da9c7c033271d2276290889ca69f0c5446152eb81664d3a3ddc51525d5040608087baa81700548e7805500a65026660816f18fd501e146832aa5e717dc97947db8b561f6aa02c0ef1efd500e18a93989a03096468048c78d3a231aa00c6010bea17fc9c394010142025c04a93e100260fb2a00c6010bea17fc9c392db07d24f840098098a70f4e1c04a93ff8022004c9fec21901560fa29fbc59b1dfd4f9e09b8508a7c31a9c9e8c137276b141c3328330a70f027c0508219004a0fa29c2c41f259709740564d6588363592957c327069149de0d38230a47304dc46951e5a5961ee2870c7990afd437e14982e6a16b06942bf50b184a60772848c79f0df140f6010800f038140160c281da9f9b0f9c6d641cf866e073a7d3c66505d53c5602092769e0337540954eff866e4f4272dc17f03c6072a72cc04b01f938de21a8e37097e438272ac37526dd38de25f8435091d38b606e83751a35387e7808f15200937f628b84789a5719e433a8cae9a332fa43068bee924f0cc411a87c292330dd41b989d0922b034c9da490380a602bc6d84901815e48e247bc2350b22235e0c381be91a7110428348b98cce1f8c45ac573004d22c61a983f3079d) (ReplayFast.packedGroup 6 0x52960a786010bfe4f844aa87610ebe053c06e85ff0bfa180460c81a72949530606e949b26dd52962b083cb0afe1e743d387a90e424aa4a5e94a4a93352643d2475f829e18042ff93e10ec21804a6094c50ebe247aa49c3751f7d1d7e06e85ff0bfa18041e5875f1552531c52994cb0f4e1c84a4987eea9973954a64c1a5132d531e149934906721a0c185889105cd1d7e1ba856127e607ec3af54c58bfe180453c54c18bfa180454e47618796053c30085ff27c21d84a6054c3802234923b0d4c3298a24b41ba807507f21d843cc8e55034226aaa62c5ff15b5530e2fe8b02a983053c3008a46a7c31a9c51c93e0a97f0dd42be50e18ac2069c870480d886a2032a5dc2830cf61aea716c673156d053e716814f0a26155c34e8d53292d52d614182a6a9531fec1574e2d829e144c716948f8cd6421aa27c513026e141c33086650f86164c1ff8160a86720343f7542f888e3a0a96ac5030ccd38b60a785131c5a50cc2ab876725a70e544c34e2d829e144c71692d30ece32d2969c6ad0aae3262716ce2d029e523c289942f2952513c96981a70a261d9c06e856125aa2d9aa27c0dd07964b4c0d3908726920ce432481fb11224aa486f87b305e2513a80fc4b9203e2fd2a54c513295150be28986ad296a52fca5d81a7285d43862ed90e10f6550be2b080dd0ffe50bc15782f9137552fe2b086ad2976069c87083cb0f664aa4a5ec1fb269152ee2898557153152d62ab8c90a91f144ca4785130d3a354c587548f8d5a155c57d4e8787f23a1c2c1415386ea01d4370414f829e29040a9895902a631540a994b50cd6170ca479496a97309943058638a96f011c04c54b582a60f2c7168ae717fe2a146248075034e2f241b8941326dd52ce2b081a7050652be17a88f482a7053c52081531306053c5208153295e170c4c3866b0d5a421c2878970a95f38b40a78a4102a624b4a5789550d3a261c6a9850f296325c4211894aa95f29049a4891f12aa25dc49b81a705060bd4a56c8d91ca94f4614182f5054d290628a93d082a7054c52085c3196a19ac356948f19312906716814f02a62c2c1e58a40a75710d422e531786ca4eaa520c0dd183e328c9a4931682a705140a78e2d148203740a9866b220e0fa405080970b7a170c1029349210e42c428784fd065e0d0ca568c2515522fd45b38a33193e131c1b7819f05e642a2a56c6ad16aa287454c8c11192a0bd40e480751e594f3e1b98bb2a5ab0a0c3ff82ac82a74f3c1e58e2d029e290406e92d50a1e13f41988281052652ac03a93ff19222d64a5682a90e3e1b7c2a78152a95b0bcc51254ab983252940d3871d0f464dbca43c37317754b569e783cb1c5a053c52092d5290e01d49ff94a98ece329aa43c76718494f3e716814f1482037453c94870a1e13f4198828105264f3aa51c1a5131d4f3e54e8a9914a60dd4a4982a90e3e1dec9e7549385e6265aa43ce2d029e29041e592d51c5a4b4e55487678cd2421a370c0dd07f21d843b387770dc211849698433025a141a96ac0dd0d5a4fcc9fe807527fe324428792d4a7ff069c9dac37529254b5606e934916b24ed4a17812d25aa1c7a9fecc19269215840d387ff29494fce06e8a9d14f24d242b0837514a64fcca174a4194824ff42e18b0ea7fb19ac356948f15f5441e0128013220d4e1e0d089a8a3cb01d41fc4d218d5a2bea520ce2d07962c0c2b08a4715b601d41ba83f90ec21e642be4a39a70e04dc0b0414f829e28e4a4389589473053c71693fd2946290462a81fb079628e2520c14f15cd28e65ff8a8523ca31220a7ce2d27fa528c0fd83cb029e521c4c1948712ee4aa43d9879912aa206472a43958d5a25c20a7ce2d27fa528c9ff938703f60f2c0a280fd14720e5406e814f148213f469094a7183e4c5e1ba8aa3288a01d498b871c94831a746a990871542290460e5445954651145b045498e420ab20a7c0dd03f60f2c0a7850f09fa529c69092a90f661c6c3cc8777294a0dd472a8463034a069c2a4898ea94b29e45969445834e0a0c1564d219832511454e80750f73151476c414f83f6421ca52864f1a424aa428387b9025a1b840a754a58d3a354c8438a9b182e290603a8cf2872b2c2c1e5839494734e1c0fd83cb14720374a5286ad1546307c5208c98a94f0a4c19c832ca94b03740fd86ad288a4aa43d987b90f321b84a52850f153230440d38e54a94b421c3278d210a0e04b40a7c16d029d511654e8c9118322906287807519e6421a51ccb0b072b28e456d8b0300ea0dd41ca92a894732904a228a38a3cb069c03a91e525514ff6010802327f9528e9ff94a3004a441e1b38359220d528e1f49167032a061ca4ec38d0b25519e02380929c5b519ca438e2d2939528616487d10fdd527e3fd82aca9371e943d387210ef6526c156549d84f20814124824b07d2011c0128093013e4aec31585bd0381526e3228460a9331dec23154939caa504e74383f89c5b519c716941304f208141f48365292e143ca495497988252563568c5a9c5b38b4a09c279040a170437792ba9c5b38b413c820528254f3e2a484629c5b519ca4393cf04f208141f4802300260d6407e8cb50d5a32646518b0b183e260c716948ea79f4f3c287948f0c9e524e283832725914f3ea33948704f208141f4802300260d6407e93cf161e524c06e8986a9270fa41ac81fb0796))) (q (ReplayFast.packedGroup 6 0x50042e085ff298e424420c862b16e2008c9f950918c7209945428c49167a31444ff81a7267a0bcc0e4909103e94c460ef85ff09d219a49889086a803005457341df89d200540a792db07da02ac20c802500260d941b383590b8250040ef85c3233e070c5738419233e170c6248bff150a2cf45e48c5113fe0dc40d381c920f550f661b8a7d1ff627caa00c6690d3a0a4c341866689d300540a784e90cd617f484393ff0a32525a340c68104314ffe2fe92db07da106495d910689d300542749469292d4fce19d825d06560cbc32893f5027913a600a814f25b60fb40558419004a008c009919f0432316c20c934915ce02848cf80950386525c61a8c4917fe2a1459e8fab0ac2069c14182f50cee04f44ac82a700ea1c5c7788f2b09d21aea4fac19f13e9467e30092ba92f321047df4975886a25461b9900b108321043d249298a3651da48dc36f288d1ede0ac824c802b00543538557002a17fc9f0814f002a1edc2ff83ed25b610648ba85c10c0202ac01280130bfa070c1ac94010d4e438448d94c703be4fcc0d3892906ea427c85290a720f615142cd8c94925352ac06b80dd02ca255248dd19f01ae03740b289768f6f49a400a8601029e17fc2fe87b68ec3075c2dd4245994e054e3568c90802b09142e1814f27fe091400a815322ea1d84a3494c71f564b6c1f68929123625d44a88419040a00940098359034e0dd469281c30b82427c853907b0b3625e23b0c14f048a19a484393110ec14ffe00a824502a619a44c193f527c3326460f842317dd09160a98015048a3eac4c146818ada50f2122d269002b005433482450d0214648434681829e091400a917500e24b6c1f680ab01421064011801306ca1a048a592bb298e3eac085813d01fa465c8d48120848b00543348153029e4f849fa82450b864ffaa22c2f3054d4ffe4bb8561103215fc3d2877b12e225a44a5843727fb131c1b9845aa7c30054334814f25b610642e190e12576421c29193e10ac20fb400992db0142025401280ab04320f2c9f981a70afe1e743d3878d0e424ff4953812d06620a040ae80d705594ff663c8c0b08462f629fac69d22694fce54c8a6d084629e29f0cc91276b2f9c2118c18a623148412250e195f6388656d842315a500560a9814f1c4219ac00a910707da421ca34852125a538860a9814f002a3884a348e2100e24b6c1f680ab040a0094011801306b2070c87093b50d3a30946538aa92622261a9dacfab027a20644aa89771226465c1ba82f906864252988c51b06ea069c6c386a8a1c33eac4964e21a5a61edc290869d0d521e541e58e210c1618e40de90e11552329c0d38c131b1d438613a869d0d5201c41e586ad192231e450e8a99034e0be47848d830f3a0d0c3c6946d232d38867108aa921c2329a710c6ad1922438454c47b78f2a4b6c1f680ab004a004c1ac81c304324d243db8aa9184a329c1ba81a7214a304e2a28c9e8f6f1ab46488c79143a2d5454c8c110ac20dd421b888f050619dc8f747959a422c3a00ac279029e081400a92da8ebf013c1c8454186ea4c4200ac245002a39020a9c14f02a61e542a0910707da170ca3492688a831e540a9814f0ebe531c1e58c8719462c2c21b80dd288a1c5c38f878d0ef613b422e84610a820dd464c9469183d1d7e0a9814f0f2a2c2c06e814519462a8c65a86ad193251a496d83ed183e0284011801306b20dd403a809701fa3b420a9c14f07961d7c06e87b70f2a304ca348e21220e2dc410285c304ca2aa46458c9f14662fd421b819f098e11743bc87730efa1c243c68721045a4a9c15681fb02a5407e1b98bde9c43053c609879528d21edc3af80dd0796407c9da919f0ac2069ca60837317c238845ec519f8796324463e919f280631aa9dac3cb15222a648cf94031519407e06e83cb19162aa46538c9f034e1584710c57f086e1e743d2878d0ef613b42a0845c98271e543db875f028a053c96d83ed015600940119107043204f49a483310ca2421c291855901ba138c5b38a33194e2aa4179819f203d1ede3af80dd029e1ab43ca87b728d22a6463c8437143a2f840cf82f9099638823dbc0dd028a0f2c96d83ed0156028401280230026441c04b81c3043203f49f993fd00ea4ffc762819f14491e560a2814f048a1d86a3092da8ebf05140a7875f0ec2091460983cb0c1610645b89107160615842ed87b70f2a51a45878af515f6448ca018af098271a7431c8c130af606f45878d53298e17041fd90b1148e26ac5838abf15a606840e493f498272c3c5f1c5c316051d863af8145029e4b6c1f680ab08320094011813d257608641988651210e148c2ac84e3161d1d7e0a786ad15f651a41e592db07da2b6c20c92bb148e441c4d58075160606849da4153825a0a04198414f82a631540a786010bfe4f840a989590ebe053c0a983cb0ec215845f181a7182601d4743942986e22f22609c5ff17fd2f8e3008a848ec317f4624475f82a62b9a370c1fb2551054e0a785ff0c020f2c9f0875f130617fc3538b0b0ec21b840a98c1e8dc317fc2fe86a7182601d4370836f17c51d863008aa28ebf053c30085ff27c21d843af94a5298a069c1ba94c1299650a4a5854cb8d4e155c96954c5829e18042ff93e10bfa53144bb50dda1ba118aa14c6a7285153160a786a70ec21d7ca5283cb00ea1b841b785fd17cd) (q (ReplayFast.packedGroup 6 0x22c3fb5239aa763272787c1370cd21454843869d247255cc78793e6aae3147cab85579887655de141867d0f4155d6096815ea33b46748915571a69e195cab854c9a992291aab9c5212add55c607884e108f155be2ff8d52aadb15842ee556b8a2a04dc9779569aa06142aab3c1a710e208c438587a6aacb04dc94692ef07ae14e2ab1c40302c155860d388fa8b4307242d0555f821e057aaaec4170a65556e20c931716e1556698e85daaaaf0094228555588c251947df5447834e52d2564c37315911b861e6837507fa511c3bc812d0f5e1b841985553898e2542a9fc78d0f3954e61b183b2aa630dd41fe952da8ca1612a91c37512f128e651c952d14830a3499b4a399482552c51c8137025a531ca98944f062a500c1a6834726aa09542e1831528f631e4a9c84370f221ddc13f80b3024204a46eac0d70972117251cd4c72a62513c520953f1472170ca0c948318f210dc18a9403069a0d1c12a827f016602c40ae816101ae375435381292a4612e4140845d0efa1c8498882acaaa312c4259841b0a6d54fe14683112a7d553e1b7911907ea3d2a8eec283086e4772a6fc02529bd552e2e19482aa6354c4a27954b2a59553659684231645552e2e195498d5e308c2118bf2aa63513c8db9530aa8f028429c4a39947254b4a0185150d3a354c09b8f0f8a7202847875337861e4cdaaa2c41725b5550e2248666aa830f2c1b58408aa7f1f0c15a553d8f1a13baa92c78d2a495116141819f288939361e68e4caa77183464a55399822549463c552daa5a520428a94f6aa6f105c1f4552386620cb412d9522a3030dbc8c04a39826e145451c8508aa6b1ab463c5533830e538aa96c795289e54b4a98c6ad29b954b6a96944f2a52327c63c843724d22d545f0951b29020a0c33b84cb07fa1dcc35d85632a5f16f464a552d9482525aa95c7630ef154a61849526a54f4a9c61283cd1969549e19c8346aa4b10dc89555238d020864a90c011004a0e32a8fc3cd12354d86335856726c154760fd80730461546e608836f17c154661bf8592aa2f19dc3398b34aa2b45d425654218a42180c0459420aa2731042668bc8aa23099c116550f96760bcc4fe550585f20bd44d742c9850619dc164540da81a2b4457c84c715c95036a82940d099a2b2aa82cacd09962b7a91cd2392a07105c29c5415aa0a50545de9502a9bf008422894deaa1b53a4195550b802e065c10880acaa0b542ca849504aa17309c61f84c5177d542625f84cb1795541e036801d1abd54165ef84bd18c5540e61784c1178d540633b867316b553fe57a94fd8a4e2bc272bc5371cad53ee12894f9816209faa7bc66b0bfa421aa7ac6af17e153ce196832f00de53a2a78c06d00de0cbaa77c0b1272553b60998d5ea9d72a3c9378a8aa9d30a6414d8026a9cf01b40358162a9cb02ac050827ea9c7094410c54e18cea19dc59f483d8cd620f2a6fc66b0d3a0a642b686669483147c335869d0d5217f42c68a4129015376612842317e9290628f8a40a8e310cc322947108f9536e19c830921bd53660cf82a6a9af0bc415354d5883a0eaaa27c66b0c064fd2971d1650375290627092e2947314545208a390c06513aa69d09f09123f0aa68c35907d91e0e24587830f21528e09694a6a80319dc5b053e184324d2246cc63f11b102a60228090802b0054a0994d101524f82971c0f108fd48e600a851125c60054288869d280253446a985fd247150060549268913b180484340a981520054a0094ab25b60fb420c80250046227428f813d233e357c32c934e913b500400a80a929560fb41b2889ca803005405494d10b8648e627094009e57069ca5140a9802a504c3ca923929a24b6c20c919f0151304e32182ac815348e4a6883ed06b20d9400a94a5247253441f68013029e00940e192db014202540548ca7184a4b4c5548075034e304c79554d1a9560052a67c6870ae6199aa66c045299702c404840a981520054a098794a98b2244195546d8cc2195ca3654af8a3a022c1c284129abf0cc4196825b043102a691c8015282652ac1f6802525b602ac20c919f04324d2400993ff015252bc28f8d5f09721ab41228a9916aa069c14182f50cee530691982a6a95f52ac9ff92db0832467c1f6802501560864011813d294e0cc414086ad048a2a645aa8561034e52ba4dac2f505f226d2a55c66d0bfe147484354a58a3e03c423e546d83aa16eaa09c51725c54e1e331832aa473005433683cb0a2248e484386010bfa17fca09946d160224ac56c8a450ac201d49c3837115a14e1e9c38e86a8db005491c946d25a619b428890870bfa17fca52546d802a504c288866d210e18042fe85ff28d9424638d8799055a42442c1546d87962aa46128ca7034e01d42b08e8706e22fd2a09c015247251b4496946d002a144433690870bfa0f2c58185610bfe180456d8a4700ea2b4c1b894131ef551b600a946d0a2219b484385ff0bfa48e4a528394a8db0054288866d210e17fc2fe946d294b137ca00546d8a2219b484385ff0bfa18041e582450ac21ab46088a9900ea069c743946186e22f82a00c511088211dc98a835927e701341c753119532067c50e51078d0a199a848c36b01ae11f245cc7ff055d13a634388b883bf1444220804f009611f20a7c5fd220d00560a7801518a9053e27485c32622077c2748015029e) (ReplayFast.packedGroup 6 0x1df439082a705e628b2547ca8f18121e4c619c1a7155130261ba90a0951f2a3c6048b4b034e0dd495382f31421207e28d81370a16207c97747078c8e146c54188a918a62ff457281a70ac24bbc61983cd178e0dc48488e8701ae1c1a977cf6f0a3604dc977852d27c234c23ddd333295a521447c86470f76322c21b949eaa0f04dcab1850a8f7714ac3dd54eb9afa10ba045d4eb011553b60fd8d48a9d7191c954c51b1b891e4eac083fc8dc3146c2ad408b81164ccc3c992a9196a322c3708c24a7c34b0c2ad52a98c8e022c28d813727c11e4e0459333185e314c5fe8561299204b409b8c3314720f3489587910f261ebc95481fb26922cecabb933715c95326323851b27c3357c198815f02c200449c08761a52a0d32045c6470a364ccc8c694ad0bfe155c29d80ab082e107c20d8409081e17fc8ce86492316022c1c885cb004a4f843b054ad91f231d462d8435293f25445fa547f85e20ad29d2c311068d4dbe3ac876aa667469c323531d8f5a1e12980c0a10a7546e62719324a31b04dc196833b002f541c32381371abe463400b80ad07ae14b49f350a186e62ee272ac371111d28e621b843b185d191e3238a390d1e32423d0c18723711a3e356868e8e0f01cc0b2468f8c8e1c1c51c8ca68c8f1c1c93490a11caa1a3c323829305021c1c3d0948115322d54a5581a705ea3044a3092a7ab060a9a850c68f214139563d08e550d1e191c149865105021c1ca4b948115322d548ce81a705ea52b460847a18c8e0a3438387948d1f1e843475091834e527c9b74d31a3260d323d0c6ad0f4113c62ed931d09e11e8672a91b11caa147c2b0864705260a0433287072ad642445288a8b151e19f421d87a10f2234c4a7550918e0e191c140828d0526158472a86652ad64a9c28f81a721221e44645947f18ea448ca5583cd18494a9e28f8abd15de19f4579843b0f421e449378d31825a46ca323c6470d1f1c1c93446478d1e46c42b086470d1e4e949538d3115314a9e3839349294e07ec096948118ca31e4a55843b18220f34980912a9a634ccc0d392a70ac2191c34793a529c2319463c8b55087634c2953c64721431c1c64f48d991b215fa45ac6850cce1ece2b888b48d1f1c1c34792688f330c241a3468f9caa4ccc32387070ac21ecc850949718f21a3c54c94c9086e069c698879916a942863d98e550c8e4284a6447b38ac2395499986470e0e53b4a4b948118f21ecc8ce8437254e2d54a26c677289953b62b08e552666191c09b90a1294e55aca708433289a2d52a64d50918814e9685093a4a667191c99b8afaa36f0df423e4fc7804a06fa323c6ad0c8d1e6619c8689236d191e72a91b129921c1c3239349294e224409694db0d0e31d45548caf24de1e443cc8ffb1465191ea648707266653b43238b0f025a31d49378791196a10ec2b0957716cd191e27387c3066214d463a8b0f196a2aa45b388910a4e10ec2b081a7050619f408590830c8e3f1c39082c1054d532638394c919164286a8381370f86357c1988891214153263838e5519164e96220956aa6674e9407d9332a74b1ab472ac7071472329c3838e55193d4a9e19c95649cab1c1c72a8aa8a14304dc1988195004a14543dd84470a62142ca85918d07d13956a648a410e0e4284140865105261e54934947f034e2d9c8ce8c251caa1e9c39082a705e628ca850d4c914821c1c3ca9269034e4e9464590a116ce529c0969571184a54fc953557186721c1ca3f919d2acb19248db50a18e0e4e94645947f14821e54a648a390506428409681bd14660bcc15387172aca1e3495350a18e0e4e94645947f24d2532451c87c31abe00440129565184a0fb41c990a0aacb46742a78d60a74b1c1ca3f94c9147204dc3e18d5f002200949d28c2507260dd42a7903aa74b04dc1988d5f032a22443e19507231a4674a85864f274a55aaaa6c265045954fea9f8e54aa7b17fc20954c98e0e525aa63c3751caa5316a3283fca8f31cfc3664d499a9255b2a26c28305ea1aec3ea86909a630a0c17a8d30a76b182c2ee51b7861253128cec5ff27e91c1e3838a3919221c1c51c869d0d5e3294ab993b48e0f55c4a0187069e1f40342304c07aa7a1c5a383cc07298e1c1c8db957f18ca326463c8afb188210ec2b08c6515322d54608867d034e0a0c8f78e548f6755f464c4707980e531c34e85212ade51eca4185610f6631e421b91b728320c541a6826518ca2a645aa95790cfa069c14187070c8e08cc3908073055a035c0b247b38d3a1484ab7948328f6301c09b9565231a10cc32b86610cca541c3e183311abe07ec448950b07ae4f9c20d841f0b7648e4ab687b30eee0c5434b8dd502bd301eab88c0698e3069ca644c07a806531c51c869d236e51e4ab98f0f2b0a3884638954d0506301a638cbef183e3154638944d098254c2603c5612af64674603842317a5467621b85610cfa12ec8ce87c7079a521aac2cc0b15ea317c5a68c87186a0dd4141867d097610d42b087c6aaf730c45ff83cd233951e6357941928f231cc62c8aa716ca069c14185610cfa10d4abd55838ff64dba9e7c375279d5606a32936ea7434e84153519d8cfa10ec8ce50a186ea0f34850557f8cd228e428a90870c12500c78754c58526531486f557d98f230443708c40a9db0084a76557996aa3194abc8afaaaf71aec3ce8f08aa77))))) (q (q (q (ReplayFast.packedGroup 6 0x199402a9163021653a41d18368816f19ac2fe80b70a3e1aa434d86990cb6418c97e93ff0cd617f428f86a90cb6164c02492fd255a19ac2fe851f0d521b140348cc70d320d0c669916d20a21ad48e6924d1a45418e33585fd016e147c35491b30cba147c0aa859108f902de36285fd016e0bc4aaf958f0a3614840ac88ed068e0d340588275272602542c980110cc615a43ed821d20c65662ac7c5fd2abe16f405b82f10d8a19ac354865b0b264c84034834d04ea434c0ec9225239a348aaafc0b705e2011caaf85212559557e02380b705e21b142fe866b0d521a6434d955f11da0d340dd8025030a3eac8af90d2aabf011c05b82f12abe4ab695688ed0129557e33585fd0d52011c05b82f10d8a023c0dd81852abe3394a0a83470cbe47248fb555f8cbe13948e48319a3ee0d1a05bc5fd016e16f413685150a3614840ad815906320124990838d004a00642b5955f010609e4124905106924bcc30b9366aabf17f484693930be2527e058957a863317f42de86c50b26198c2b5856d0ad2414410e8319068e0d3413a87db0256418e27291c91149414613c824906923f4612d821e86330fb4362821d06320d0c10e86630c72098c18488a4863315741a487db06120c6409184b920563f44554502baa02409634887d70eea1ab4acf42ed85da540484843198612045ca639025063240ac0b390628633561ca4f95010d220c643eb87c90d5a525c21b8c78a04b40940b3905084db17f4362866b0d52196c66b8cc70b264c84034834319a6330c136816718fd45b634c81c522d909b699080690d32473c8e6917d011e08748b640b78d8a17f4335826d0a3646342c88cd7252a02da387c5d7040109b62c886c50bfa19ac136815b02aa1aa466b869b0ca6197408e955f19ca5544a0a426d8b7a1b1405b85150a4209b413c83490d6a490c47642eda3861dd4176925b2b1e2b9c569836f15b50bb65c48b9316ee0bb45bf46b584c6467a136c0470bfa06ec2b695a2816f4a0402385fd0c5a19ac35486990d36336c66b8ccf197a00ecada81bb0442023c13c93ff19a601a4670921506a6332c0af91cf04da02dc35a870eab6b057c8e6c021239956ce5d18068ab630d941f355a3a502011c0dd8095004a02c431c95a30be24eeaad7c8a50691246e5fa8c5b184a246c64553338d3a17f4335918d0c8e15a42c9804703764ccc8bd42e785ce045c17755ad820e472498295ab84be0762ad4c1550255569e131862aab4b106c1d65587ab0e2aa2ad1c09501420f9aad0c5690bfa4bcc2f881872b05567e63c8c412a360ff27e2cfc51c9d395e8b38e57004d5676a9b850aa88314d4a20559b840a4b6aac8c29b2b2253a2accc15b0255565e4ee89fd098e286aacac9dd1436108c4f54fd196ce2eb465a8c251fa2322aac9c6872aee199aac8d167014e18aa2eec7a90bb9563e57383fd15e956360cf91aea11b17f410e958325e53a467488e63211a41e2ac5c19f24b5562617580cf0ccd2c2656281fd1611561e65a81fd175956163449448ab0717c430c8216ab0329942648a60aaff137c2ad557d851e0a440135577852a55daabdd3bb0c7155e65358a97098e2a0aa89ca991522149c5464e91aa263a42abbc297004d55c613081d88c7b18f422d40eb81d60ae41478026aad73264ab2cc11079a31e2a89c1ef03c239d288cc68908960a5c3334f4b8a3e449c01380e908f101f67a5911907ea01f41a78355277e4452a63d4c729835304a89549fa93e2e5aa20d441193d558e5fa836f18b554fe08d815ca3931a248e44817811e205aa85c10705c9541e07782baa99319941735309a6121392a63cbf518b6131c64f54c1899613245f04b6d89962db2748d0b3211a3a42a59c68b0ccd031e06380c90ccd52b62fd86990d5151e628f816480fb0f44a3c807ca93f2ddc2118b7e9927286c0e48c92a89b19cc63654018bf65134a00820f0bf6023c290824d0b22104aa26c66b0a2a421aa00c20f0ad217ec2f885ed083201c433583e70032083c2fd8c2b25de0cbc056869904e2092c999c1590d514bbe19d80aca54f17ec34c918d8a361aa2615c08304ee092a5e7c25104fd29ee8ac927b07aa457a531ca7b099612fc5314a7b94f613145304bc39786132c25f8bce97872f0c2628c2aa143191c28d808b1c6312e42ad4e119c220a9a5b0c6ab16c92d7e71883bd1fc92a3e33a8c7290a319dc5b2481f826e142a161c22905851eee28d85528f270d5c1d747078ac2176a045c08b0c8e146c2ad84df0c8d022ea948a410e0e022ca008b0b15462d840d3828305ea5302383c6470116146c34e87bb0f2619941408651051a0a4c354919d103e42843838a53169a2afc5478b2c8e0f463421b870710a11e4e0459529266e2d7c85092a714a62d3455f81a70f260dcc59152a7a31a10dc383897906e62b4a8c6ca9115ea069c17a8283254e0dcc5ec50a195ce2cf4a598a84a1231f5c34847bb81161aac3dd8e87aa522d923ddc08b0d1a521435586470a361a743dd86650ca20a343548b0d0c121c1ca83843719111eee045868d290a1aac99b8b5f161a1eec6444851886e158455f885115b52d7e09b918d29912a3e0d394c690a319dc42847bb886e1c1e2b0944c8117191c28d869d011619941408651051a0a4c99987bb233a1aa4383881f161e2a3c5508c1d190a2d7c0d3837507fa) (q (ReplayFast.packedGroup 6 0x31fab25c02b00bd59263f5851709be04ac09184790612591e067810aac83003cb20564585120c7ab21c2e105ae0d2ab20c023071d58fe0128023053a1f8ab1ec5172afd1d1e3a386d4ac77063412c81d6ac7310541af83b2ac6f06f421c963585160c0c02582b6ac671f6c9ca85929bd30eec6f455ff8bee57fab18cc5509be3262b17c601049158b61ef928cac57312426f8c90ac5309840ee562781ba1fbab12c1070251236631d88d8ac2f55f401380e5056d5646182828b2b22585a07dc0fb237d588e20b83e6ab1f19bcac756218d3217e46a9561f840a185c2f5561d889612cab0dc309069555b618191688f5f15843d187af2ada15fa9fcc69b27f154568af9514ac33013c8455617860a56b2b0ac05529e6032c013561389d64052103c213040e191ab08c7df03b5583e2db8d32ac1b09ac21687710e29582e0dd81051a05582616081eb23d1581e24393c8ac0b0d541cd41958436085c0ca85eaac07032c9a8560186a20edc22c8378abff15a42f648d38a22234a2d2c1c90b4957f6afc9260abf71fbcafcd00d267557de0d293f0abeb15bc96255f386120baa01cc0391105123628a8137258510f605c843d09194b8628f92e0abe3015c02a941cabdf04bc93755eda8161aa247ec8fd0d5a2372af5c6630caa0baaaf4c2850d7555b6ab6819903f60922af3d2c5041e4e1a962c5fb258957962dc9570abc73dfc0e05563860a0ada999c5f52665207e28a881ea85b181ca1652fd8c064bf276ec5f91db94ca6287956290871444994440d8d060c34421440b881a1a9c20547cd8b361f340ff55e18786577e018805eabbb546c32355db84ee09c405655d98c0a421aaebc79f0b09575606e9260a38f01341c646dda38e1b749304dfd89be37f2ae9c24f049a09c410f55d1a6920ce411a8348a887020ca2155cf8bda34042dd55cd80d601c420855cb80da01c428555c98966569425855c782120baaac2d5772b09571616a8666ab87040c17555c1815e0252adec5152b7956fe21b8460ab7b48bc05655bb888211148e555b98c2a187410f55b78a6a1082adac56d23a5568e013813329e5567e2248368aa871a24aa1544d9a565132139c24d049e09cc10f5599837656460c291c8ab1f0a2c9b150e38c32438c31c556b83fa08b2ab1c52b2659557e02581ba8bab334c2ea8cb8aa371a748c654dd873231d2a39c3830825068e0d1925aa8930e04221847ca66718542f6524d830e4932956c68528914a76036806f0661474e2fe9332a1b751cc10b508b80e2537279ec69b23a53cee79d90db1e7a089c8494f3ba116088c1148f3aa1173ca4112908aa3a755dc811516d99a601a48b68cc6a047111c8114e83a6123a0a871c25104ae17b26bbc251042d0bb60fe831c80fb013c8e9838c8017002c2fe807d0a360bb203ec00b00fa17f428f82ec8bab47b42ea8225199d246e01b8d7685db19aca77407d801617f4335807d29dd09b60c3821c820b0a3415b407da55a002c48d826d0bfa09e412581af0692096c10f85d111da0bc40da82210a4214540cc814506124a7c0ae811d0b7a164495d85e9298e01f4176810484db246c28a800b04da4cdc077829123960572136c91b0a421454956929d01da06ec93f802504da0fb41c691cd0d5a2e5c6208a992ad63264a8d81fd21c54de60fe91aea53b145448d92ad001605748e5902b80424a7248dc91b04f223b41a482f1298e0ce429091cd0a4214542de902a9237531c52086470ad2148428a92ad001609b493f8187009616f40ae812d064e0d1c1a482f1061209f431a9379079640ac48d52ad801617f433592ad29df1aa4933d26702c153761ac8026a8ff0d6410283e6a55b4ab4a20c30f2a0d4c461f6856b06b2164a956c5210a2a17f400580b728fe0d1c1a6827d29ba4ab4a2091cd0d5a2bec50e93112ad60be484c5441a8824bcaa6ec5210a2a17f4323856904da164c10a83270c6a4de40ae814f009a5272a3fd4c70a2a148417885bd239a0c2481554418bfa15a4ac1933380220094a4e52ad8bfa4ffc0a7856904da52741f38011249b02ac10b502593e6072461c426d8ad217f42f685f10c2e053c1f340b784f2093a005c0b7001617f4335851f01f61aa432e865f08fa164415c400ba04a02dc005826ca36708145b8400b836a011c2fe866b00161aa4831c65f266d002e03585210016025404f80a1016234c41a48303068109b681280b720c617f433586a904da197ca3f506382b64c32812ca41016d0416ab18c24816f19ac05b919d020a23b41a694ef266504162fe9063016e19ac8438159233a46cc28f85150d3a463408285690b260124990838d0be20d6c1918667298e0bc48124105816e17f4335908702b2467483191b306860bc428f85150d3a4634323808904920c8c082838d0fc6531c812c671204a4736a6e8c9e9caf108c6124105816e19ac8ce85fd210e056483191b306861a748c6864704920c8c10580890b7a056c28f85150d8a01ac2c986610ad60414272811701aa395a082d4a705e2048c02a8027020a0ebca0a902b288146ce2fe832d0692198c13c80b12726164a831c0b70bfa19ac8438159294e056c28f85150d3a46348ce86c500d6011c940917b06620cbc0dd86650cc60cec041940127fe16f42c89063024613948d9801906d20e8c97751b3ab22467a831c29b0cc6) (ReplayFast.packedGroup 6 0x36b26b5c605071250aa6b3c20f0ffa31a61268c5d8162024a61fc56d035e4bf255cc66b2bb1269e67c810500965a6a457d3970fb617b23bbc9a7054a1ddcb5a82f115711dde16589a7054a1ddc17a82f91be6037450582f101ae1a946fa920d120a22bc4d9477785e20d344d382a505e219a43368777185e2ae69068d668eef269c06e82a505e20b2c06b86a50cd21ddc6b58df515720bcc49a88af16a52ae66fa86a50cd2244450d88af82ca3cac6b08d8d0a8e363c3628ab88eef22bc4d382a505e20b2c06b86a50cd619a4337920d2d4a22ec0b2966d068e0ce4058812d066a09545c680ad24be1cd43bb8c3f1b1a19ac3348c690d4a19b45e884e506e6155c29683fd18b9483606b810702425acc6b081691a4d3cae335866f187d36fe335866d1b7e1f9c6e049a78cd219bc4d38aef241a37d63528dc4934f269c6f9c2f10699269e4d386a50aae483267bc6350b9d269e17882cb01ae3cac4d3812b1573126409049a785e20d1c12a80b300a61934351866f24e6041c08a960122c636c420b8df50bd637cc67b929f1b72175c55c82f7134d49ce17880d7024a136c906c6690cde1e5267bc25501ae1a94328866f02be22949068cf71259483611b8ca89e5719bc5784df1a4e64ae26f2c3bd1b15378e1ec85ea9b434a5c9ac4d998cd619a42e74ab38d5a2aca6bac3bd1bd535ae5a382f31411359e334866d0cde359ca878ae49acf19b4a82866d0cde2abc17b899c95ef194494e8726952707a4950920c947f25dc0d289128e4b2c044d481a114891b964d18af7034228fa165c4b90d4a156c165468f809e359c1c842cb8cde19a4165866d28190b2e16584590972035cb5181230d4a19ac33680dd2d565804a0b81652cda4d54a31868f0dca4d1c04180890e4a12a4549835707252a4e6f1816d1ad51c9602a84b90cd61924337864f095a2a4c6c38cdf1bbe08fc0e083491b7e06141df8db11b421c946f24a938cd619b41c546e58cd619b433781bd199235846c380490fce152c6c5817b0dca4f52347c4b9024659b49aa80cb0d4a0594b00866902560154335864d0c92193c6ba83491e56285454984ad0d1e464c6f88d9904ae44e42e3468f8c9a1a8c2988417083e472c2f5868e952712a45494f2b8d4a1924328864f2bb608dc19591cb0a62141420a84ac9aeb066435183432d622a4c94f8248952719ac6ba8a159e562a4c0cf8a14ad630d0c0cc864d0cd21a8c4458873049217c432383412d5f098c31c9480a82f0b2c25c9463282d5aae06b84b92d460c240954c3f847e06f2613c643054d1c960f493f6859712e406b96a3024619a409596b10e4a0b2c33694948597015407f82f10c9a1924334866d0cde193c44f8c3f184e2b7cb578107095a2cc414186770e320b3416581c7204a0cd489c8349083e464c97a4725ad6219b4b558d7518811c6638c8724ad575ac425c80d72d46048c334866d095230bc3568c26ad4712e4b5594632d455ad6334866d0cde27bc61782f915b95aae25c80d70d4a1b140b2855b282f19a4336866f281a0374a0b896f09965aaab59c66f0cd601040e08187037a1a8c36282c704955ac625c9462ad5f19ac336866f186e27cc0d28adead5b372cb0251efa3de15f2b55cbbf01ba251ab54c087049d1d068fe8740ad4f0ffc1c954bb8abe52eab52c6690cde2bbc334866d185e03744b156a38cd219b4a4b56a192de037461f54e78cd619b43f348af81ae1a94334866d0cde539c45788aaac031944b00569f8c92193c02a80590965580694e831a921b03744864df18d4a37c2a31c6a50ab5177e01d960085df1a1c17744f189e20f342ef864128c513c61e684f086430a140fe8320ad3b17ec2b785ecad37083c10a81be8b4319ec2d056998106093a9dac55d276948063369200ad2f0694179828311f55a562dd93b305b6199ab49c25f23be075c0c782b4ad23125467853b384be4ecab47c0c7004d0c7619a831cad1b082c1984d5b8022356ab45c04501315a2612f82d127655a1e28e838308ed5616ac28026a7cf0f7c9f35685883e105c92444e9aaee13a2b41c4472b613ef60b7816702e63ef2b40c69f049245b2712c16f02ce3892b3fc6a702c149ae0c2926aacfb10fcb3dc689020e12ca440c66d0d362202ae0c50f0a3604f29e1c6a7049529661a983d127860dea51bc03d2b81262e52c8a37034a262ab3cd5b306b201a2b3bc10f25fd4bb621f92ecaceb1fac28b84d32ce7013423b519ba2fe10d48cd566b820e049a96ac69d25aa0cc2999c41f2cc53ff62b793329df359ac77c814b1ff948261149208ace3147c23e566f8c2a4922b36c6a502bd59ae0a68ef89de705340a38ef2a993195ca644f85830a0b847bcc25f03ad350612e821e99f7147423f4cf799f635040a68cf699f7052c0a38cfa9dfb3bf40a581471e213bf677e814d20013da67b48ed29e1b3c347634f759dae3dd40a48f849ee73dc40a48f809ed33e0c0a48f729e1b3da40a48f789df33c340a38ef8acd3288c4d481a71329599e0cf81a116014b8e02092e290db21b405642b385660d32b32c02f00bd598e131862685b307740ec82d90fbd598600f838eacbf1aac4c2565da71a085ab2dc4170a024edab2cc327240d4716262867505f21a448e294d8acaf105c9db565589ce04f2b29c35d071d59469c68d02ac9f1a342e7564da3f6))) (q (ReplayFast.packedGroup 6 0x28420a8ed50be6175cb3283c717dd1da601283ae8ea70a54a3694ce8dff356476b46138a523b3a100c25304fe105c1008ed5256a1d443cb86ff1d92175c30946ff84a6088420b8ed5256a1d2c37f93450ea61b2c1de82352c76063411c8ec52d0a574c017833900c23b3c3b4936582ea3afa9a2d39703b23b240be870e840316549b28df7077a4d147638253272a4e5c858908903b209fc7628ec9083e105c0be8221005e3b6c76a966d0bae181410085c70e020c2c91d8ecd03e201829a2c5950b364d1476d53659d864d943798ed5082e4b4496f8ec704ae166c76d56df91323b6ab6ec77108555b6e2f4862a9bbb0ed46ee56d9a71a087ab6bc5b703b15b561848124ada7145c23e56d1846a09fab32d14b1bed4ece0b48ec29a7f16c4ab846f184c6226420e801f0159029e75f81771db205bc760859502ea3b3c12a8ecb04c63b6c34280ab014e028c67a8cf309660e9c69f93b31daa175c3788ec522ca009c06887ca9a7f16540fd80a7014633d467985d10c4215bcb4e86f12bfe199c762957d1a7d091e2ca8ed70086013c6fb8ec5078e59943609205048e3b2412c8ec703ca4f1a123cec50b2a07ecb658ec704a63b2c12382232d9f07bc4c656cd82d205ac75f82e11d9d5b2e0c081e503995af62548ed893a30f044e8560b8db6452c762801329863b1c0f18ecd022658160b48ebea98716dc1f583aca6cb003404d914aa6b3165431a8628a5bf014c05980aca3e7491cb0151739d860284768936d2bc20f0c36086cb0e7e1dc4458842b09ce14f42a385331db1372e6e580649cb733c476a476f839647cc032476983e2079476682d71d8d1d5e3f193648de71bcc1dd8ed702d2045475f46f386aa014c3b48ecb0de61d6c3b6816b02da05a40b38ecf1db23afc760876f2d7a1d5a3b7c06d0c5a18bc76d8db126be17441e984e728ae491c927476986aa014c059921d26da1da476c816b02d2059c7678ebf1d8204540368ed71b6237a476d876d0e9a58141ce84810b364d541708ec68ed348749b6854708561db43a6876e8de71d34b0286f30ed23b62379c3550e9a0e742ca960509021bcc0b5816902ce3b3c75f8ec126aa044c15e82e11d9a3b1c2cd8e5b03ce072c8f48edb1d8a05f47648dbd008223b4b0547bf813e028431447bd883e4e0a3b7d6050ed312242418ebf0eaf045476b47159d9607bc317939704d6088c76441d383a610c2388c48925bd14a60b58ec284df001c76381850eae1da43df87150f7a1d341de843103a616549c5825f1d9e05d475f826f03b60b5c766426f83e609ba0e9c3bd256a0e7c76a852903a63b62307d4c32295001e2cd862f2d9237dc00381e71d9a047c76b8ec32d7a0eec3b6876f0e9a1e5c1ce839f0c1e0d3c1aa84830ba23b5476c84171eaa0fa2003d173000e1c449ac40078b361d34379839d000e07fa8b9d6c91bee166c1dd8ed7023e04547668ebf05824d648b981d0ad9307a49fbc3bd27ed1bc60f082230de14ece2809174a7073b640b68ec29eab05a40b38ebf1d821fdcb0141d39eaa1ef43ab874d0ed20e740e9835107e24e0c7684f558c5e183c2e88f55073a1d343b684310a7a21cc6e84f55869e3d548af5383acae3d562808dd19d82059c76147cd9d86059c0b6816b1d823b6476793550226045c24084a91bee3b5c76983bf0f9a222e3a6923b1ba11f369aa84a3095633d467987110f9a4ecc76347cda6aa12a44458ec91da6044c6fb81171dae0efc24084a3095601b402a8cf519e61f3476d82631b620d041a183251d96199c0f4826f0c5a352a3e6c7cd2706000c7aa47cd83061f340f496c79d965b16761816b06863b3a97dd2fb24bd3ffe2d68ffea07f03c49954eab876a0ef47554f9d8a9614fc81f4f99a92e3be63ca80dd25a5200677c880089373e3c7cc82231f39124e24d84930ccd5b0e6c383f719fd5b0655496bf8d5a2a62982d5772609579634484b09eef10ec7bb51d387ee0fcc76a4d3d9a7a5aaa1c9c0250322474c1c943b3883a0eca2dcc66b0cde06140e043b3abca16e401283b2ad7b152c1dd8430ad77004c1d656b9809e0e4ab5bc04501f95a9e024866b0cda5a9ab5ac3f32d56175c3b5875907a15ac602680fcad4f0d64b5356ab87e610b2b52c06b1fee0932b51c3c708624a9402f569b9afa10b2b36d397272a0932a73c04929cd580627b91f8abb31a6433383230be14ba621b92e909d95566068813aaa1f10ec24551a1825e468226ec4e309ba14d2a31c3fb09ea595a459c43f220d227e038806f1b49226e44d84bf099222ca44dc89b0986227a7bac435097e117279cc60328c53bd60fe807100d601bc03680751e723bd41e6812f10cd387e70f8f74aa0b01ac036851f02c1518e28e83832b9950ae3f9806f253a191c3318ffd102144a6035806f22513fde006801d03813dde1e6955909d937be2fd8dee8e07181c89a45ddaad607f42ee87029ecf44942f747c18f823d9a7b4cf051fee052c7bb4f07ab163a064a7956a9c6b052c78348e591ca3da2715ce351c55204605280a300e201bc4084e719ce2175c740541788e60e42989c06f00da4c4aa06c02500460a727eec51d07063f7497e53d58046113409d928ca57303c49a352a1804e04e4a795297a55e092a939c6072bb60f5c8ac520d8ad2008c107829b258a36b4198841902720f9a795c06f00e2) (q (ReplayFast.packedGroup 6 0x4ada0e7c5fb041e17c20e5c3df227d06a6048809f230608620c8c607102d063e30685630bb9060e0588047012a44d469440a787fe5342032c6230c5210642f84061851a0ae2000c0010ed1001e04f81d6800300040838ec30de606440b687cd2425000600380611da6064408582bd0de637dc1de85291d9e0b841698ec71d9a07ac03286c1240a073c00080a1013e166c9ac8eda80c3000405086f31bee4a1c8b98e5a800f3b2c379800104ca02d2000c0071da64eb40038ed30de637dc0d480611d8e07a40008ebf02ea3b3c0b78ec100da01640bb8ed91b623b6c6d081828003029c0038ed300b206a40308ec70de637dc0f4819102160af40c186c1240a47a40e581d11d9200042ca806f2c72351c0568ed51da2097452c8eda8307029c0038ed30de637dc0d480611d8e07a40c192871da1029e0038ed300b21bcc6fb81a900c23b1c0f4818f1d9e4d9c76482030b2a48a490286c1014e127437f40a78de637dc0d480611d8e07a40038ed300b2063c76793671d92080c2ca9229240a1b040c18ed11d7e05bc0bb8ec11db201b42508495015a091c0534203831e3b3c0038ed30de637dc0d480611d8e080c75f81771db2125476b8d330925080e0038ed300c23b1c0d486f31bee12742548ed71db20f1c29f8f6517423b543b6842b26ca4db20c7c0071da605d40bc8f54830700c41e18062800f0e5c0d480611d8e1bcc6fb96c9000e3b6c0c18ec900de09743dc80ac8307018476386f31bee06a40f483bd1dfe1654b648edb072e001c0c1818f1d9e098c9d98ebf22c601b40388ec11daa0d54ad38ba10ba21c043ad820302620f4a100c4f70279063e0308ec703061bcc6fb83bd0352018476381e90ede05d475f80611d8e0af415f87d280c306a43798df7031e098412c8edb1d9218bc1358ed3077a0184762826f0402165430842018de637dc0d4818f04c23b6c12c8ec904d63b4c1de80611d8a0804768803104d207cc16b8ecc860f17f431c42698de609a46fb426b831e096476482611db602ac3798df72c1e16dc7688f650dda3b52134cda11a31018601781ef044609a40304201830a013c2c890050b9607040e9c28b060e0ada0c7c1a90de637dc0c78ed3040216542d88edb0c5e074c13581ef1d8a09bc308426b8de637dc68c8029000600c401792b31da23b143a88591030a1c4c0df822104d5074e31786f31bee0ef436086cb23fa1dc40e94201831e3b4c0d482650de637dc9c58ec5005e07bc68c86c90e261c543de9088831f16dc0c785b7083a42220d4cecb040206a476385b72cc906a63798df7035207acb638ecc83533b2c100805910da06a476a8071015a095430941a9866e3b144338ec91d9606a4436820100b20f2c2948ecf04aa02b441085a90b5e17cc76d85d7104521b676593ad0401219e765820100b21bcc6fb92dd04a223dc20a862d1da23b5401883c31a790cde76581a9066e1b0490293c6866f1bcc94c8df68403080419b8ec925ba1ee602a8768866f3b4c0d487b9066e3b1a3e9c7cd1d991ee60fd8ed303521bcc6fb87b91daa4ad43a587590402015c3ed825310da44cc96885f326923b6c03685d724623b0409888668f73080403892d11d8e3b4c0d483378de637dc1de8cf51dfd094612896d084033b4c3e982011d8e3b0c19b8edb083e05b476c43378de637dc67a86f327ee37da100c3370d4e59b42d88edb066e09e43798df704024e0a19bc1a901561bcc6fb874904fe3b6c31683bd1b22320419b81ff1d8e33cc762802f1a321b0436591fd0ee24ad42188ed5082e1ee26c8c6f31bee36447638cf323e536463798df719eb07ac8e94cf3a72a45442de96368fa702ac67a8cf31b221f4c3798df71b9609048f9cec503e2474eb628ecc9b9733d467986a89b2306a476986f31bee0ef46c884191daa372c95a4d919b223b5420b93829b233b4c0d486f31bee0ef419b8c811db607fc7638cf519e60f2c21082010c6e1aa268cc3bd00c529661e191d31a7a0d4c031860d0d821cfc1e846ed8bae00c41e191d306a62964b5a857b1b2106a68f98ec70b2a06a431a82751db6166c9288ed2835347cc763859503521d2413f8edb015609442cd8ec91da634cc76885c9075a3d946d6834f1daa1bcc6fb83c31a325ad20d4d1f31d8e09c411085950de637dc2e4857b2c0a3b4c2cd83bd1db606a47628235228a188c20c8dac835307940bf802f00c606a437686c8ac0b1654928d251275b106c9c1525180b202b400f83aca3e71654b3247df8fbe07627aad6bd1d7d27468a583eb2d751bce761960513a23b0c0c88cf519e605b40b581671db23b3c76084a909563b4c3798ed5082e3d5428083e723960c949d649d19d86274476986f31daa3b0c0b681671db23b0420b91f30a0214ca4e8c1151dae33c476a8ec324a23b2c90e80b31da2102c9b6960b13a149460898ecd05e24942697c3b51a5d001e7698ec7000e1ef63de8eda831f063cb6b5665acca42c2909d2131db15996b668ec2974307a45d0536586ae10c431796de89273b4401883c703d2124c69e8f651da90b5e90a90051d9e0b5c9b2546d8ad2164a9a2c357113144ce13085b12111374689992de8feb014c3fa4d598a0214ea0c8c1910ed34ecc75f44938c5a18bc6de8eda8323032c6e8418f8ed233d4679818f0322124c76b818d004a00441d68edb1d92) (ReplayFast.packedGroup 6 0x120c9e453f58d1a513205bc601016d4b9628892e4a7c717d4b3753c7887e59d296cd1cf018a47ec350940b00da008cad9816504aa4b62828c60120a14ece20b8536a75b0a5cac453918bea560a139c60104e54e0e2fe949ca6df19fca1c536d81e251e2638c29f18e124a62878928a2db1a748b650238d36408a871c5f521c50b2617a82c8a6cb0a54a6753598bfe0812993ccf1081d4b2e2f585f1083a4b2a992c1bd0382061c9e151bb8a02557288ac04b2375060e11f81829f4f0fcc2a388b126de4b3a100c0c502ae0802755c50122bd3a9e32b8fa689ef13dc1dd8eaa89ef13dc1e083c71d4d13de27b9114a6371954331865b1171077612f81dca5ff51948bf52f98c024802959d2b30c8d4b8633e83990abe07242d152b38c0e4fd23b0c60104f21d8405b52998e1208ca94ac08301694a260ea81968b4b19f41cc85a4a4a3137c97051ab886e46ac277924b81ae55d2918c56725f948a633f9324a427181c843437786ea0ddca4552098cda4cc21bbc3770ef147ce28c855aa3d3037423151d387160e440249158a34b15fc3fd8eda8c1b32bc65b860d1969463e0f09208a2e71a142595133860a585c07991bea24b56f41f180ac8c5317c42f5825d0c51441e28e8476a1530134a0b4fe789a614ac2ac4f55a056396276ec567220d3b6e14282ac9db30ba4175825f0fbd3b5e2c685c89dab0c44769c2b50cb21a5a768c55f297d3b3e51b81209d9b0694a984ec98bf24fd2763c33905264be2762c5f728d91da608391d50ed255dcacc4ec3ab2255b23a3c03706f21d1c03c4c13834e1e7c8e18c130afd37d60d38c278f3e470c613857e9b4b072c330962c9a970c349cc4873a3260d223b0c1bd038218049444633973e369202bc41f1d8a0584036816500ae18cc6989295083e098c762816100ae18cc0368d31249e04dc92146338c661a8c02b8ec31d8a05843b08d4b1bea21cc2074d4ba60214049f647618c6619ac334866d0d46015c7618ec504c6058420f838b1a9637d44398761249d352e131841f260214043b0c137224a0d04184834d26ea369a319c0571d86098c762816102ca0314925806d083e1d841a08137064a14ec9278ec7210e1a1431986670922156a3b0c0571d863b140b08165018a492c036841f067224543b085391d8e1aa434386330cce0b3c69893330bee10342e748258d5628ca3b0cec502c20594925918f1d8a05840b280c50672472c2958749a806520204ec68d2901015e1318ec502c20594925841f013a1d249278539026e0d0402b83a10c6257b202bc0570ca20c248e447499d8a05943a48dbd0c6a1d823a4c2631d8a058402b8055083e16b43a486511a9614ec09b95f306811d26762816102ca492c04e8ec90741027604e8ec50a4a354c18988250bf61d248d2834c9d9714ec09b83409d9318c48c64ec7883e36f441095a69a97136cb4f46338f66352c01f863301693b1628a851b249d3b0e6d8806d02c23dbc28a924e9c230a147084ec18cd650b479e41a98ad2072c301946d1dba061c023823b03511bfe20b86fe93cf0fd475449d991123f9a48cc91913b2279a75fc02b006a00dc7324eb386c60eaa72dc375159527669c8891906de2762728c04d1b85246648c93909bef03748544ddb8826144c5b8840a8f130c3c15a44cf899e1e248fe839a9b970584022815e9b43012c02381629b230dd4aaa4d47819251ba69ec52f0ab133d6107920d280251da5d0c5fb1aa523d63008880919b031409e47d9808a024a075c0eb0a3a1f642708c248fb303ac3ec84e117e922e61b183ae8fb303ac28b84230f53138464f40eb8a2e1a3493485110a3a145c07586ad2ac903ae466851701d649c22edc1a5117103ae28e851701d616863568c1081d711c425c86ad0a2e1a9c2128c9d01d632442b083711ef61e743d287a90eca176c1fc860b00ea18e413c8a9881d7145c2128c9d11be23742de8c950ce6158c0758a9911ea2bec8cf8a1d0c160be42ed87d90d2103ae339851711be23743538075143a2e8457d8f7f01d62d540cc82f70b4239425d0c67305f2067c34887d70fba1c148e185a10462562c5aa8a5983f64d245cb494f85f22bea47bc2f9143923d60da80ea919b14744aa8517296103ae35380eb26360ae2465c44f089a44ea45bc5f1049a10649dc486d8bf222da42ec025042e087412e885c8eb706943ad82ae90cf15dc0e5484f8042003c0df48238bf6083c12646718d5a19c434845a18f5a1bec0e485a1297207d2410c699264d1f4e30a95f48f9b18646ed47bdaafa0ae23dcc38510691dbeb1a956c8e2b0a2c18292f88ce318fc31d8c790e2a31f43388af51426069417c88f48eb71fec2c046718ce219d462f8677169a19cc64187151196233408384db0e260754ab6875b08920e9c259475b860a1d6c3b4c04b0082049a3adc02701ca578a38ac673190616f41f7471385160c148e44701834a23ea37fc35916e11bce44882ee8ddb149c63946c981ba4ba2309d17d2b81177632b866505d11716335884e8a5309e41a244f79d560f0c75944938ade15a42e243d38d3e164a19bc699266635e216bc5f525e6594c2f5426f850a069c19081fd24ee052c156426b887e5a1a134c4d725fd096606e93e308c503ae1c0838908ea03aa115c22b129e0a9a123c6050b25080e36c80e083af12fca4541d1825a)))) (q (q (ReplayFast.packedGroup 6 0x27c9c58185000e165416386c5060a12443a58d2f0ea21e5c2ca81690c223c623a5c4910d8a01dc0b48f108923061402080072296027c9c5859500ee014c04d85ab0d0e16e4369874b02d235b40ba817720be41a416d96950922563c980474b82d2419a369cd2f0e821d2c2bd86cf08720884905430580820c1408d816920ad0c16af1857b060a05a478543058e8205a482940778082452c04f938b030a001c2ca82c70d8a01dc18286d31f6a3b8c7eb811b2bc63d742c8814d1fa6246c9328d2e8e830fdc01b83b506a234bc3a0837a8da701dc369804123b11b4e18280412296027c9c585ab030a001c34380a101361b142dc80531a763fd47dd862f2daa04644c986d305b63c543f1840b11123fa41da8d31176d1b4e0b58fe2860b01040c28007058e590a03bc2c700ee3f5408a90ee80ef01dc110830480ef1b148898fef1fe63ee4774811b0c5e3d8403b921b0da5444e7c28115222605ac83656358972563c33395852cc13c560c28041000e452c04f938b0d0e16e47c2921505b658d409243058082452c0c280071e2a0c148eb56618a76449cb29c559282958d6038866706ca264a835d06b07ee3c62b18c06d2b1e2332308c62f0c2138e634484b31c7219743329584891719d4245407b9afa01eab17d12708f95616aa19584ac571434291561fa67e11ea899c02326a13f867dc816b1fc13bae0388eeb2265582e3558b7aac0b1aac611558f8d36199c803c44f089a009a775c3652b1d27662b786668e631a7c398824a911322244ec83f71dd53ef607f81691f7a05dc80355f5897e132450055f3883e14eaaf6c62f08610cde19b8068a98711b48ad47559cb25ac42c943c98f461d543d68581079207942d148c3861a1a0c4614fb3880a4a127d6c1cf08324b1271ec39911c938960b3816f1f712386470816702de3eca470c8e11f59388e7128e3d02d2388a2bbc5fb0aee08342f647e5841e1f924e8d4c30b6e00944e8809f03b14e160379384aab30c94aac4eff877a3bfa941c52717a5455e94186909a8719b46a14c97992e455a532c4cb09922992003c0072295264e029803f2d1d263e4c786af1325571663889ab2b7b06840d28a46ab67038c0ae5599897a31d2ac8d5772b89560eac1815cab1305740b285152395560e9e591eaaaeb0a2c8df866708da370aaaec20f2bfd555648a932b2c0211e2a9ac417239e008c5d1475d881e1d7420454fb8c6a57faa7ac4df08ed53860d28e10a99f3acc2dd54bfad0e198497e53d9898210ec29393d8a97310fc26b8476a96310fc26b847727ee4bb41ab95a4a93b10fc13484d727ee4cfc1ab8476a8f355dc0138577206d51de0069660a1d7426c87581e121854cb620c83e6a5672564265894aa3df008c00980fca1cf042406a4f7b98f60aba64bd5a51c71323e1ab93f6980f04bc21b8c0724c131ee563894101ba2e223f4c04f0fd131de8be96b098c710fc9974c158cc63b62380c2850e0124f65c2893d01ba2b0a417c0b9105d303e231900d1db52d2e80682ac8f5314ac2ab479b893248ac99646bd8cb2194432f86652db10336066810a8ba704ec285457d81a2050202cc4df00b20a542be86ad16aa0a0425c84df09ae33c41d5841b25ca016414782950cc653540c985f3075e15f43568c6529c2114c63c963115f610ec17a86910fae1f242b0949d2c5515f626b8cf10756106c972866329aa01640c985f3075e0a5414780a109c212e414083970afa1af43cd87a917da2f442e98b208f53135c67894d5075e0eac050841b00b20a3c0c982950cc64b942f9857d072e12e427086bd0f360a043d48b4b0846301459585d38cfa174a5a5c42318391ea626b8cf129aa0ebc1d580a1083601641478193052a198c97285f30afa12e427086bd0f361abc3d490e719611ea6a6a83ab08360a041cb8c750bb2174a3cdc4e10cc617cc9728b4b190a31ec579969714211af68c285bd29ea108c3578c208afb138426b84df18ee325c6318bdf16a610ec33e857d191e46142de9121193515f626f84e117be0a0433285610f361e8c2be8f7b06d6303c959883480b3135c67883af09c2137c02c93e32901122e33b8b4880b351dc26f84d709c201641d580a5267e1ea4a3c843b0cea12e4934841b0156535433182810cca0e5c8f785270ba61abc24586bd043e08643c094e9233e1f243dc8d6b0ac230528f7d47709be135c27080590756029499f87a928f210ec33a9269075e0a04332845301d611f41b5949d2c5615848f7549d8b7a1aac64e54798d5a3192873c65f1bb319b428e8dd88f5349a43d4805919e20eac052841b18ea02aca6a84b9072e149ca3c86bd21ce461461254798cca17645fa95770f72395a873c52708760a04332839700b21af42e9848b043e1e04a7487c90f72158460b45d98cfa2d9a2e9c43b0a4e122c3c0878f0f92448c2e985d921cd1af621d86bca8ef135c67883ab08364b9426f84e12a6a322a99fc0e701ea009a274c10309d14ace28e847301ea03c4205933f0811465ea7891969d933b2495940eb8a3e03aa459c66d11654f561ed93d4a8df1a74b40546d8bea587a850c57b2141022e2bd808aa637193498d4ba18d322e82a26c60727f150e611b94fa8f4308ec3d0460f8166183a8dbc51d236d17568ff85d4a8573dbca1551898bfe4622a0bc2792c5d4fde26b967ca793) (q (ReplayFast.packedGroup 6 0x44f600c9630a2770064ac750078032401a893c0192b093bae00c8eeaa24b0064b0f511b8032527288ac01928f1444e00c9114a1df006499f50ed803253ca85bc0192b2113a600c84e8a1170064965476980321da2841c019224918ce00c86328f7b00643de48cb8032232a6a3c0191a8d1ece00c87b2916b006445a4ec180323b02439c01910e51f3600c87cc8de30064378475780321d5a838c0192c3141be00c9304a0d3006493950678032564a830c0192541417e00c92e6a0af0064a25505580325432829c0192bb53fd600c96169fe70064ad14ff18032422a79ec0191e793fbe00c92ee9e9700647a54fed803255f27f5c0192aed34c600c8d309fd30064a744fe380324b727f0c01926cd3f7e00c92d69faf00649484db1803236c27eac01923251f1600c87c49fa7006489d4fa5803244f2056c0190159009e00c80269f4700648934f5f9f463e942448f5e9f77146c312882101153ede30393ae9f6b21a49624f938ef63dd27c2c097016218e27beccf10b753da633788209ec3481c28445418a82424278cc6071aa53c5e337828b1d6538662af943f267937569f185ca981315bcae74be58a425882216c42d1e112e7e9a68dd503a523f6303808f049910b621687a691d30084aab48dd8cd6218a45fc0dd0eaa000245dc0192c5a04e497883df0bea0c9c31985ef1b6202049f648ad841e4e1c0e7447d87124e8c23e48a98132380c0238ec4912f225c193962c912f17e41ef81cb0bde15bc6de4893a5e24f9c330851307be072cb2c850891072f1c6048be490d300645cf48638a26259a42fc1332b65212e3019154908f17fc8aa483b85a258ea1bec37d220d20de19391f89057279c703482786a20de240ac603100920262fc88058a324eba2a2d0390a8e42721d0c1f103d6420a189c1e119990156410864680a73e4c70c81e51f1500e683f90b703de39ea00cc039003223742a28312807323f400cc03905e23c644048827074200e4178881509723c5c78c88091152014c02a812101ae136c45d843508ba1de438487a31106502c00c88ed106e20ac42f82f3108e19bc0779263069a201444991c704ca395403a88e9046606642fe93da905700e41788f1911da20dc40a84b91e2e22a402980550242035c26d88bb086a11743be87212be20ce4434882b108e067c76d482b80720bc478c88ed106e205425c8f171152014c02a812101ae136c45d843508ba1de4384940b0cde03bc8b49263069a20140cc8f6111252026029805500720bc409080d7102a136c78c8f1728160e8447688bf115a20ec4158f7505f20bdc3bc884b10c61c2433780ef22d2498c1a688090332225c7b0c2651ebb01d41194f1989c6205278bc4df10293c56287855a9e27143c4104f118a224c3a785c4e707cd3bc62958f7c9ddb181c1274e6183ce3982774c1ef1cf93b8e10a83309dbf1e743d392350e161c841374e39888233f26b8d22b29b64d52194c667065259726b6c43b23411fd618780f7261a1fd48df933509ae03341a68b7b858e04824e8c6ab0d5a28623fad3350cca03dc18791bf235a11ec3fa89d106360d3490e812693a303dc98693350cca11ec02782910cb24d3c4e8802707022dea69dc5eb0be20974b2e46bd84b61af25bdd30d061e2dea5eec0ab06812dee02781bf16e723b42e74b6996f62da42138b7296f7108c2148b7a976f56e42e549d1851e4cd21e4c55f0791264e28f847e8fa31f4416647c189b61562372ca150dc91d463a887c08e630a9439847519ed205340a38ef08e6353fc57d46d38bd6574a2dcc10702491246287851708a110b6385956a873f326ca2d8c3c860b01d4000400793a2001a16fc2b31efd001e020914b000e027c2d8938a80f747a406e8b4a80ef01ec2174007830a0104003914b013e4e2c34385950142026c16386c50b72014c2d5849100ee12e416f8e39060a0e7c21686d31f6e05b47f5816b0a763f7c16d958e8da70eec69786d30e9a3b8c76f876d0a9657b2216ceed0da63fb21cfc3bb02d2121c0bb839f0e9a1db4398842b085a41aa398c4b90a7a14e478b86d3223510b6af6842b20a60fdc785430580ee0b7c362842d060a3ba2216c07705be10b43988ff28e9717fc31c42df897201043628185000e0b1c8a5809f27161a1c2d584910142026c2dc8053021a0b7c08181072bc6563c01385bf0a764f14b294731885a01040c28007058e452c04f938b0e62578c2df85bd0b1e1d440b5874b0c5e3f547c290ec8ea301dc020914b013e4e2c029809b030a001c2d58687014216e47dc8d7105be58d23a5c42d00ee01043628185000e0b1c8a5809f27161a1c2d584910a9605ac3a58fe51f0a44423a5c3c107ee2edc8aa8bdc8e6301dc25c8041030a001c8a5809f27161a1c029809b0b5602842dc810d1c723ee40b68fe11fe20b6cac7853a885b01dc25c80410d8a061400382c72296027c9c5868700a616ac24885b901fe05a4838905520ca18bc1e083f7006e10b40b7876b02ea400c367906100f2485416d81452c620492182c1691e2501de18280770082452c04f938b00a6026c0c280070b561a1c2dc874b1ae205d40bb90610e6241ba3a5c16900ed0c1602086c5030a001c163914b013e4e2c34385ab09220c12398c2db2b1e561498044918b7206142c884390382578c93587312ae90c1603b80412296) (ReplayFast.packedGroup 6 0x19bc2dd969522a2199415a53fb861e4fec8da9313051a33e407280f3069a249c09e96e78cde1a4c2e481b10b1644ea9fdc30f26693ec69fd8fb0aca32f7429c4a2187864162503c9fb144225d4503547ba8f62c2a625c60d2ca127e659b89f90392312aa3dd47b11f25b9625c830f280646f476a93b12dc70c3c780547ba8f623e2aa0c105057659946948800a8f70c3ca3d92291daa17242c893b126fa2fbaa3dc4e328f5516e1b9952d28615126187956d1efe0a2c0d881112b8656ac1754bdb8d5e2f6a5e2c6af19310e7ea2d839f17894f9634d93e4987f417c7f5903681d33ce41c180e880333f7479c83830a3a180ca248413008e006461f809101422dc48c247078f3e1ec47df95410e0d264e0788992a6c74d8c916c7b320cd231679c8fdd25fa039c07a905e85730ae446281b527ba0ad4079922cadc3037415756df8a3a19b490956618cc211eaa8cc64108c11ef6037806b04990ae60da860705721ef433195188f7b06d446282b90f7a198ca16521fa43e5982b6bc4d7087e441ab6ac4db23e55a96300806f2d494f96302866b27c95a6634d93e4a25344a47ef969901592e065b584c517015b46542944513fd5b3674d8ea10bae3a12aedc6c5243a093a5e6d5db17995b261c18f10a4a313144ba522d86fe3fb2810c5012459264e28d816501124d1c92884df2042264ab63c6031b4d5676220959d11a5115622a8fbead8b0694a5a56bd854e18fc3485629a16258a431c56518c46443255cc51f157153fe2b394fea4d717fc93547358d1a1cd2431c69b10c5176633a85d8872706141c94cf384f233ca404c6991011530e1ad94c2a4cf1a8493346bd86461af2066c2dd019946de22191b682e31a7c127817104995856350803d007e059245bc8b70bd9415e34e9056a9e30be42ed439380220e4a830d4f120c1359e2fd8d66ab0347b4b285579a9e25852532ca652af14156a78905494cb560453284cd14f9295e8bf8a56ad771804904569f811a013420954538cc61964332836928a616eab47c6670fc611b48e3568786e60dc45bc56818d1a521425f8c72873f1a341cf567dacfa2f4c25f8bc8acfb13142658c308fef02143fb56758a36491c0628160ace703c428f815ea9f30954a7c567181ee1faab37c71b28894d2e11f934aacdb31cc21d8c88aaaf1c84a2246c9879a1b22a84c12b018604a202ac69d00a94cfe34e951b00a93fe6075847a977b2ef426495089e1b1804aab94169de70a3499f81049c6b3c347798e351ff138b633b8e2c81d31984074905ea73710dc9cd406199f20a340305665aab2598699582b6acb32d542648b3c90e7027c050834110e5594e3208582ac8b555c124549d81ba437298ad49d2629590e3038d42ac6b137c8f95631825a01cc0b0562f86de37dab10c68d292d587e1418b4aac330a145a556178d5a2d52afac28500f557c63568a1c9f27575406e8f930e3d576e26284cb1851573e1878d30ab8704741a3558fa72e563aadcd0530691033e06782e8ab67011c0258164a8231c84a0855a38d1a5212ab1c28b01ee558aac9c33d05c956463558a30ab1f07641298248898757d4261439f899a0e7aac2d56b0e121de2abfcfa321de37f2abed44b00d103a60749670aaef19ac34c8569223141ce05a87cca0633d5c818814920e555d69cb95710bd9558630b93b6977b2ef46205557a8ce092a093c043024d543626b826aa9ff15ac64b4fbb8d3a3eea2bcc579223153ce28786a8a9d3009400981bea99f003c04a4195832a17baa4ec4410a22174c062850aa91725dc54e8075183151e635686e48de70a4c19c94a72692515c3794e398f86191c71c54598cda1a6c2208666a897434c2ea543f8cda3e8c83344c393de130c4f9433f867e02b2948c2492522092a5e6cbcd097e2f02a17c00f01125622a06d67308f1318e9e384d3071e318aa05c29306725164a5340fb860603ea88ac69922294fe6295942ea7cf0a5cae153db8d5632929c3c52d1f554e16ab587371b294d9e0818026969710d406e8b4b08b94cfe3e282b4916b112445a509185e223b239ad33f0e693da62698c628e6b2c8c96e87271ed22ddc39a963d24e11cd69388bc912962f9c84884b9097e2f4c8f98bbb06ea1cd419a8efb25922b4c53680dd26151cd69b396450e6a1c6cb138ad3061e34f4698509192962f2433b9385066a42448e196271df62b4a9c2cbc9129619dc84891c30e661dd4b13964515a604bc9b3866f17b22f4c34d948b24c62eea9b3c12d025e4ca45ec4f699ed24cfe59182f713bd4cd61a6928f068d3da693891ad25ba2c8c33b8b7717ce2f2414489df1ed24c3e25c86e09ed33da456981a522ad3da628d8f6917de158434885410fae2eec3e485ff086e4fe45ec530587ca17aa977c08f0a420582973c5191f6d4b769b88bf4a5af187c31080aca5973df492452c583fa1ce2950c24b22ca4a4602381c0a4e74e3410e526b84fa18e2932c28327e11ce61e6843b025e1ce42794055a5f219b428f805480c301843e14acf833e06845674fcf9c0a3a141138e629dcb3b947e082271f9d3d0614295609c17382c1fa83f31e7d382e87a83f71e8120ae41583f307ee382a90dcfeb05d5482ea068eb2a40f198433294cea35b147cabf4061827a23344278060963f2c7c3558b20a34302c404b4019803258ba8c9c0192709))) (q (ReplayFast.packedGroup 6 0x3a2c90281fe83ef0c3c39581f71cde06d4187822f069a3bec12a855b0ab209fc2879300845f027411741f79cde0c3c117868d09ca3beca9180e5036a0d3415891770b1e07dc8fb93af12524a3a1b4ceb71dc20bea0fbce6f036a0c3c117868d09ca0d346948efb04aa09fc2c7859122aa17340dc952301ca026c82f8fd30142044415880d7097206c40cc866f2a4e1a1cb3282eb2276071c2db930124f60da42199591069a0994777882b03ee1be43ba845d17fd3bbe7778fbd11122eea7a3cf371e92175c7a64eef87862d7c0b48f629dc31cbc3638ee12bc22d7a770c72f0d8e05a4af08f629cdf593c11742b9846a54ca117c2b905e208bc7378ebf857600fc746d1d7229539be15c82f1276208be15c82f10e5608bc7464e698b6637e61b191671d650946145866f1e2e0d8c8b3422f84a20ae4178822f0b9e06d42c785cd0ace19bca408efb04aa45dca91827f05620394050935f1bf24cd449490869bf31a1c17585bb0222450478b422f9a5209942e781b90b1e06c40da85910b9a159c178866f0b6e094c2da9151112209fc7bf828b2692026c05080d7243e3fd489d93011bf23bec8aa927b0ab20b841b484b9086608bc444816902de3bbc1fb9000845f2ff411789529bf3505427284f712921a5c818425185720bc412893b1201509461288df89bff07cc0f881eb20ed37e615c82f10e5745a4374ccf926690c067338e6f1bfe3974732859b0e8106ae0f881eb206a3c6c83d90090292458201ac8a70dd60d647388e5f02fe078c180872b0dd206ac01a8df89cbf39a473785d71cbd1bae703881b1d7e39dc0bf81e303561bac1804e779cce0ed473248a79bf60d644539333060200ac01787291dc23c7478d92052c1137ee75b9333005600bc6fd4c45877a41f2503cbdd2cc5229e0f881eb210a41d42eb907e8d2f2f649418be084a309449d245a797e61abc5f042519d1a0ae417894cb0cfe1a5c2df866f04aa548c158811101ca03cc2d388850f66229c2d8935f05d6094413f88a5035a44ec46648a785e2548c07280f3110a1ecc45380a104ee10e40df802526dd229e1789523110a06644ef82b104aa34a4132825104fe06b40568ea105e2548c07980e501ae19fc34b84b90b2a19bc14f80a522ce1ecc89d834f074a04f495588a5038e0af417e87290e5e47f4363839d19ba370c3338433140e1be40fb964b2bbe3d1a2d3c2b905e23a34a9180f301ca532c2df85a70136028413b87b3087206fc012935f26dd206e73b83b51cf1169e15c82f1299619fc34b8e8d2a460444158825504a209fc0d681b31036169c2d882eb23ee19bc3339663014a44ec67e88a490373a3412a827f036606b415c82f12a460394a65867f0d2e044415880d71d4216fc40d95d105d659942d593bd2812229a4bac16f1981229e750867f0d2e12e47758c4525a225d4453862311cd311633780a5227656da4bac6af12e9281e3cf87751e12117462286af186d206e12a827f036606b433f91df1036196c7be90d290370bc433f8697097219bc6e195411d664aac3d9806d1c4638240f5881b140d550633780a522ce1ecc1b196e8aa470adc06681209f6f0e2c7db84052785532e15c82f11d1a4e94a24d449269b4d3478054498b9206c40dc81b504aa09fc04d8ff5004634a4750858f0b16164433794489c7f34a475085c90372163c0d881b50b161644178866f274a095413f809b01423fd471f802328931a4ca2491f70216354c09082b12dce199ca4cc52306ca102a75dd3331d6f07ac704c3c3077a4322703ce07076a3822746cdf3057139ee7468ebb0bae3ada71fc3b109ed38a6714816f1c7d39c67388e7aa7f73a241138e649d5f3a2475785d71d514f761e18b5ea6670c0439786c700b948e6026804f0575402e76a811b057537ee0188f229bf337e40b78dfa9f631824a65840a9da7336c1da8cdc90273ec44094dd3878e0eec74c4c5d8c06350a376c6ed1939312e3318368942327ac1e68a10902b2eeca918be68e7b068421646d38e7a1dca311c3732932402a15cc6231d42317496e8ea10572566462d42b9861e0d3477d8ea10da609946e98c4b102a159c62d898718ea550406b80f305723b4a369d4852b321b4a87dd3330ab131763118ea125ba188c25c8ea10b9a1b4c2b3898709723a8477d830f069a0994aa080d701e6046c66b881518b60ae47698c748573317418793dd0c0a06d415c952119f235041264ed3886a11743bc8709045e33e40cc8c251eba2aa2117c45d0ef21c246128aa92b0e01d411746d3a90a1b4c4a88ca68da710d463a42b9861e4f7430281b5057209dc2e2838d06b23ecca908cf90da53a86187834d081a138c76982c72dc5188e3119480973f108c6104623861e2e7c76a92290c464ec49fd9239221a3a845f083c5077e43ec3c99102a7f72e7c357830f1daa4ec49148bf3061e4fec9be85910b914fee26384c118592e7e187866f09724fecab68f7f05161a0c0cc811b02220d3466b82eb04ca071c9ca85ab0b7e199c21996f10d5e2fcc50381f50df21e7c3ba8f09173e31129fdd6ed27f55bc65f0897598ca32444ba8c40addb4e9418785bf0cfe19bcb76869d236a4c4c1468cf91ca2039407987b3069a199c6948927253e04f496a844d09f61f146a9840b0c115bbe3578bf2addb0c3c8fa56eb8d5e1bb63768c88add3) (q (ReplayFast.packedGroup 6 0x3ba484041d3809a0e420d6c30f2a460d1a01ac30f0e5200d2060d27117e900d6187834d061e00d4ab682b50522042c094830f006a0aecab681ad19f209d41a095c2806b0c3c1a6830f006a46fc15b8291140d00d60d68637006a03940e980c102220c3c1a38f01067259920e9c1d3035a09e402581b30562039406b8275256233cc31a8265033200d4187866f0f8615c408883471e020b8c1cb8cf121a63c5c1b180a50836444c1b4855922b650545f784e71cf61bac0f5910b21ee44147d3905c872f06b413c857102220c3c780834705c60ac43e181d3009606cc07280d704ea4ac46798d290c6a09940cc80350c5a19bc37a853d0ab6156442391410a1e0da4aa282510d6e12441a7872b072e20ac5dc8bb5175e2ec425f8e7a8e571cac0b39049208a4134b5a90408e57406480b901d2d6a404a37ac279009606cc1588cf31a5218d431b866f282a221467293af0d6e19842dd85cb1fa6232ca4c46b78096459433391130ad606fa2b8c2b1035a09e43e181d3009606cc06b8cf31a5209940cc8035061e04a427288e106d2388c29e830f0c5a0e5e0f584310eda48ecb2595e11e7d0da64ed898d13aa274c4de89dd2b0a3dd2128c87f10de219441887f11dea21d20e9c1ad04f2012c0d980e519e618d431b803503a633c486993af04a2042c1b480c1861e04a406084e486d300d40d68cf304f2012c0d981d319e234a41cb80d704ea4ac4187829f11c2388c1b4840b03d60acc160888913d6278471b89e284a334a4678840b21a60ac4072804b035a09e413a92b1061e19bc14f82bd2692487c35b8111068e0b8c1b1825122ca3acc8ad84910836139ca0a937d0dd60acc73d882b0ae22fea375ce7d219a412c86b8fa721b11ade15e88e11c460acc1b4ca2107860bee0b48fd8856707ac37a82fb0e5e1b1c6b483c31e6d074e0d68279009606cc0728cf30c6e00d4187829f09ee139408880c100c106ce2c881b280c3018440940c1a3f657049d740619c4607dc1b482c127b900d618781ad0cde0a7c3468ea10b82170c030956d056a33e415d8ed50cca197c32c8291051e1c9c06b80f30972570c0889611004e23b41a686bd2ab2099413e86350122074c01a8bef069e0acc1b5838b27aa1bac4fc84630ee61dfc39588151f8a206c7178e851c0a390c73180c10d6d206e0f281691f8120560f58e228e57281450b8a27141a10d429391c08dd71bac7e4816f20291bae5178e2903e23112159c1f7102627e46fd8e070dd639dc1b981e327f6264201ac1d301ae1a3401a8a6d13be5944395838b06b24f5434b88a307420acc738472b8e560acc7728fcf03ca05a481c42b383d6078c71382c105651cae71481ab03ff41e47968227215d074e5ee83b0806b074c1ac81ff006a5b341de86239c4a40a201ac8a7006a38ac72f86230582078c4d741ff9ce2229c68541d383ee204c45380351cee188c0f1817f13ee27bc0ff93e880c30c3c1a681ad0b860c3c13c884f00c2074c5034061835a09e403096e50b86170402581bf036600941d78bef0b8609e402581bf004a007442785c1272a18dc18784f703ee204c34995c30b5627e439588150d3a2f745d148158cde4ebc88984f922b51cae13c804b037e009400e80d7109e34a40cc866f21a6102c889843308ba1de43d18c1f06de20ac2c281eb143d018603084b90e550186187934d061e01841a644fb83d24a8a030c1ad0b86206c18780610d2616ac4278a068567292458d842d1621018618781ad0d26170c2e0881b0b563a3c0cc868d0cde012c15895c3022206fc0d988d7056600940c586370c6a34a440a869d210e1f0c03084fb0ccd2056b3283af04ca19bc14f8bdd1bb60fa48698667086623cc40a8bc116d610b453048f39026388c75d802b00623d1a40dc30f11da06b237cc30f0e5106b618781ad1d7e1be40d647b5978631bc62984bd17d907de704881a835b07dc0d6872b861e4d322b8d54f183d07de0fb88f8835b06b4187872a83673f1c1c841ad861e06b491c81f70cde16443f385c90b9e0e2c1c88571004a008c0df81b3289a05043da865f05160ac474792ab1a82281c7db47b587220d6433f8dc311e613743da8c86835b07dc92e81f7035a2fb45f584e317b506b618781f7035a38fc65884e5069a34a44258425183938fe0d6829f03ee51ec18785bf1c7e0d320d6c1ad0b9e172433f884f061e19bc734869d236a4c4c14687c30096570c030937f037e1ecc1a692d522ca3ec427d90869cd30c3c2e785c90cfe2dee99a85ab861e3dfc145963702220baa0d6c1b50b92173c0d681b38cfe06cc187866f0d3a46d4989828d01ca3bcc3d98667069a113467e8926835b0c3c0da85cf0b9216ac74781ad0d3e197c34d86a12686570c1a68bdd1a52434c313c41325b506b618781b50b9e17242d58e8f036606b431388d5069a4d0c148830f140f042c5bd48d58cde0ac40728e688c4f19fc18788d52686198c14885bb140e0d14138862728a6459a747d15123be0d1246ac30f23ea570a2d5c4e30cfe06cc0d681f7061e3dfc14581112b860bacae8834d2cca16ac6948241196623544ba88f291ab0a2c0fb867f0cde354c775840b0a461abc46a913a9d171aac5534a89a2fe2a22737c5b31d651ca637c8ebe83ef07dc1878ebf03ee1be618793b0845f0c3c1a641ff85820bec37a87291d1e) (ReplayFast.packedGroup 6 0x7f454d457f8abe167c99c857e90bb199462543198aea217418c4a17946e05924f4c5750e29259e2f4821c924f31a412448db91b6249c62347c58bf244fc3e285ea924f0dbc1b98c1691b70dc41b98bfc9113448444448118cc220447d1489b8d32259a3a0c69b29e51ca61d693bf1eca02ac0ca47278d32350a38ac5f5272217aa16bcff127220b5a2e9c0230a220f942e946e98b6217b235bd26d18f916ae44d88ab11b612ec45e4507842e01921eecc8b184a329ca988c5a86330f7489f42b78b423092158d5690a0d0a3e1f1922e851b327c645852718e900d61878034830717f42c940358e5200d2082c363096503962fc8064806b039483180e5061e04144768035036a541a082c0e514820c3c1a680e5061e0414337828d0576163c09081832b050a3607780e4820b039499b810505620a3c0df804705220a3415b4035806a500c2e742b7ab120392082d44101cb0c3c01a810510c2039432f82b50b560c6418780e5056e00d22d5c1b516e50c66187831901cb0394082830f006a136cb1240e5861e0d34072872704fa09d4082830f006a136c0948d3d22c503961878035020a218437485ab061e0d34082830f006a039426d812a81cb1ba43938105061e00d433782b100963bec12a87151f4a136c07281290ab212ac35b471591ae213c26d89e911491ba618786e88bab134c9a04105806a500c493830f020a00d42ea88ed056f197c15a874119860adc2c88cb92c9a0524350869f19b6104c1fb8954856f197c15a82b7009610e22eac927061e041432f82b5056e1a6c32e80350b9e06d43a087f50e2a041c0728ec30baa04a47cd94e50a6e4c241d38fd28c4f1a8434d869f0d3201a4b3c8626924f0c3c18c81048b5706d42e745318bf23dac434443988721c4a25bd5f114650f8631a834c87470d944004105806a500c082422f845e12da1b2c87703d638d2082c105290108be08884ac820b00d4a01830f006a08bc13c81050d1255b4b128ec30b7a16aa082c30f068e286411780350e4e09d4187928f06ca04141f083a9074603947e985ca87c30c3c11780350e4e2864947810504ea0d94025828d07c203945108531142e23344348926944308bc50c83e1143f18d421043e1861e08bc01a872714324a3c082827506ca012c14696930832039450f83e1114a233427e883d0b950f8613e827907c245da50fc6850f6616ea50cc22f0e4e3f5250bc41f0a6223349bb8926941b52247fe8f64940f059c0b48c7f23ce3302502ce8b155127a6ae0855a93cb14bc7ea486590ca21da4f1ca111459276e7b2840a9063276c1e1883093b73a8c1de9110935f36c431c48e191ca21dc1dc8efd000223840a48f70916b4ab445a802693233d949df92f291e74edc31448e19f020ee47c148d58d3215bc45948cb9c26078470a48a7a68a18e2451c02307210b6616c8423085227a216cca19084a279212fc4770d4e164a0d6c25f05b100d601a830f035a4ec415d403581de00d21b2d56d06c922265f88bb9084e2f7a0d6c03501de06b201ac7f500692216a68806923fe478ca33487fa47a332a43ac615181121be2fe856d0b2521963a881e51c6920c61da8ea48ae3374c2b8481b8bea185496542b3856639d2395cb5f07861caa393d3130e4d20568ed939506891e2612a827e8e8334a41a6472b876a38ca37cceb71ced104628e841081e73b147f88dac806b1be401a40619ffa57fc2e54035861e00d4030872b0f124c3467c8291051e03cc2fa88ed069a18d46bb87c287c30c3c2fa82790c6a1f0c037818711ae3f8c1f08ff48e570c3c2fa81ad11da0d3402580e50c6a1f0c037818711ae3fd4ae783e187c24bca388d3750c711bae46b87c28ae343fc1de8e9c80c300d42b885cf1e5619bc34c80610f12196433285f70cc60c3c67c828f261a03cc1488ec51fe234ec2e692f30c3e414c1174623ab2228ca2b8c061261a3b54ae1872b04aa55b4187836599f20d02188d09d1d3e079486242b3877a42fa0dcc1e31cfd019603285ec80c30c3c37582b3036206e42c583110b9a0d940308f0086cb0414146866f0d0e44f4a5340618cde00d415983110b9a1bac14681b9262606c47fa83650d32041446a85950b1e16440da857b053e139408888091df64ebc2a880992a4e0e5c193806113be15c43118e051d2e1d0474c46238b2a1c4492086228e233ef47ec4571963e0bdc5fa4311856616fc9d294490e550ace375828d006a1a642e8866f053e173c2e4868d062216542b7867f020a269c333804b018e3944a0383312692591c911813d23be224c2b884e725aa113404c85f329aa0acc4ef871110562eea388c71103d6205487c92412201205640a924121fa3e9c82d481582da4162388c711219e490486a47118e2249048238fa721a11c468648fcb0e22432a159c813056623040b687f19d5a0ed475a42b383ee3aec159802b00620b0477347c584ba085a3e1c5ed0bde01c443443658d3236b4aff83651ffd1cae188834c8deb072471a46eb861e0d3418780350d324dd437586f50b9e17346d681b11dd63c0237ac30f274a48a4a2446eba6ea0c3c01a86990dd6173c2e68dad03623bac99a46eba6ea0c3c01a86990cde4e9434981ad28920ac42b785bf0cce2dec2b8c56f0bf637bc3e283650be10e5e6928f7906910da61b48e951cd607a48494369a172)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26fc21189bc807305d4ac8868d007205d416691ad29010b363558175059a12e401c86e1073d0b3601c87e10f76181433582cd13c24c44a2186770d221f5439189f1231a26624f8c65b00d2091c19a92190592335c91e834319a51f863dd803902ea1f8471289e102ea3b1435586770d221f5c3ba836b19120ff462c47e18c0a1f824f0c7bb27ca00e24d1c6050ada417c04495d2851f510c28a828f2106414c10482488f771eec4ccc17501391eee4d18039133205d41668e8b288a2acc38b84b90f1a1eec355852513c1268e0ba82cd134627c47128ab293e3268c0ba86ab1529268e0ba82cd13462acc25c86ab18b212fc74249e198463164659939b1911268e0ba8e8a933300e40ba809d124b17dc3f0c6990cd64632264c4c915650b3673c81758d1a002c01cc175137605d401c80351cd105d601c82f7006a0bd44d54039934605d459e8175134627fc3f08999016e240413c82cd124a05d42de89a32b6a076c01a868d17fe16f42fe866b18a23154a6381c90e8230d49ff83cd007126661668175134628ec3f085bd2b6a076c2fe899893a7274c26289ee933337bc4cc42cd947605d43f085bd134656d40ed8ec5059a380c4ccc9ff17fe25645428e7b18a124963f08999282e07ec51d89250b7a268c0ba95170d221f5439187d70f6217f433589f913c21ab456589f713e6158c3a085e1079a27c2565d2c9066a0b240e48c5093c327845fc81c9159527e64fc8acba8be0b224ccca3b0fc216f44d181752a2e1a444cc87d69477268c0ba899d806a2b9a492c7e10b7a268c0ba95170d221f5cada81db0bfa00d47628569059a380c50c89251333470cb684925933a2b8c4928ad5159628ec0e480751e5a3ccc798811f077a38020bac999099605d45914999933205d449b89a181ba3ebca2a8690933300d455f817582ea00d4690803502ea24b44d1803502ea19dc3f085bd2b6a076c4cc8ec5059a380c6bf86910fae1dd474789aa933300d40ba86770fc217f43358e7f0d221f5c3ba8e93133626641b7874113413a4e01a87e102ea268cada8e7f0cee1a443eb87b1161616f40ed85fd0cd61a347498279016e505c3a0890103f60da426d905125921a2c34e86bd19824ed431c4e938cee1a443eb87751bde3a3e56d8a4715a62c1c8c0807503922bc426d8f329cff00d46bfc4cb15a50b3613c8d67282e08246bf41758fc216f44d181750cee1a443eb91c32c4e1f54391891312fe072455982c928be247a0bad2b30b7a589c38b872309960a0c33b89df17d20724164817505991f863558b6513461f84ad147a98a1e1ea23f0c0350d562c3435589850cee589c39087e11cfe1a42742c50f263231ca73fc4cb26e11afe35f86909c671aac7194e7d81ba3c3cb134e7b8392067c03a8f1a9cf300d4a134e378d561a34a4292dd284a132c71b49a393461814b1e868d0d5a220473885bd016e505c13c86c52c760d2450e8e792622585c9348c952aca072401c4e7984b639ae107834097d719ac762846f10412d4694c871c956719dc9199444934758f45a889a305f20bd45f549a3806a268c17b8ab2955b0bdc5564b51ac7a1ab454c963d24e22d4473c8e6b2c7a39c43569617033e511438e86fb0b7a0f1c0fc81c919292d46b1e96bf1ce216f4735963d1cf21ab45a886910fae470ca22961696a319cc33b8b509cf358f401a8d209ce358f404e4e6bac7a57c24d1c6ad1345397e72f82f71cd30be455f4e5f93560bd44dd47ed833e1fb271bce37130a2d943eb80dd2921394606e89369c7f54ac8f24e378d2238ce5b282f5161938ae1fe89689c532bec17a8b549c4f2f842128c109be320049158120916f083c45b4d699be235a26b3cd670092208a4d0c3fd23d22682712c6ab073d388e344866709660b4c0344e158b5e450c9794b1ba5ae2c6a704c117221d381e49387d9013e087a702d52105ad37ee90e957b243137be04b93bb1f09374e2c985fd0b99271631a88ae938327044de89c51b87132c1fe48758bea21d26a1cd7729f535063558c590a825812685cc511892342c4ff4d3d8d562eaa69cd5ff25e6085c05593b69a3321d48a193e29a173fec5424cf38d3233ca5b5c60316d533e610688b699e717dc2b48b6a931f0dbc8cd4197a0be065c89d44bb89763cec4c74cc18bfa2dac8be859299733d949df85ee9963135c9814c69922227ac03a8994989f221c73c81e11d25312e2b792ca988f144c4914c4587b202b2617c37f2d8d0a4699b80ef061e4c34148834d2b12305e023934a981318048944bfd8d5e2ce254ac6ad152913c609784f097f70f2c6d64beb8d5a26ca4adc437086a256a5efc6ab17090066b64801897b72a2c03a8c048987423c83d81e91cc912ee2618a1b141212ec4fe46eb909e1baa0c7c267031d2f0ea6e8bf496d72dac2c9457f873215fa5e0cc2f189e0e645e3488391b6220a479c507015623ca2cfc59f19412536214842512992ed65418bfd00ea255a5d8cefd1ee600025d7c0271a8e030c2584b7b805e34625b5c7e3209d2d7ea4f809096231f342f6489f9622227a58fc02707ca18ca58dc7c300de21a4982802694c33d6c5304629883e18a2588c6612b951c9e2fc872694c321a4a2c4a27919a0cc2460c8c107863d8a510cbed17720f345eb4a199eca34e42f549e9897a255a394cf650e5200944f4459f9736) (q (ReplayFast.packedGroup 6 0x12ee28f830901e2057c0b291eb1d9d091ea6787ba82eb58f434680eb001616e407981750c0a09dc6d3921922fa5204302866b0a3646343a0908724ce029c03490d3239e4894a0441758d1a03ac0059481007205d4a9483090975087e28d8ef682eb1a344fb80eb8b7203cc01c80eb0ace05d413b8247250a486410f846b8c0a09340378567048e1a1c3358d6b070228ec7f595d32836516498890d3271a11ac354421f82ea18140758567048e16e413b9285049a09c401c85bd01e600d4a90821f2a4e0bc4364417581d616f4346948101d603cc33580390ace1bcc0ba84ba8d931a3458d44bb8b7a00e42dc803504a227e2166c68d284a0be4ac84251820e0b3426d914d025103ae2dc868d0d9212ecb1e868d290200d401c80f30b7212ecb1e83090cd617f413e8acb138e164c437865b0cc618d4ad6931b0d5222049ff8535084234c40068251229603ac27b49c786122b2c13e91a12432271c23784750255271e90c94b10f262d8423989c71be20e525b0c9c721fe3a741de927095970ce49a494a71102224438ad45705c912ee2dc868d09761b2613c85cc897712ec3469481159612ec0ba8b610b72468401c866b0d1a17f4ada82750b26076432d86630caa57acad688b9245613941ca8e1f021a13dc93844bb91e605d45b08035159616e48d080f3007219ac2fe95b504ea164c0ec86630caa15ac38a93e705d60ebc09d874107da1b24088811509751b262ac852517d6387c08684f717762f245ec8bef0d922b4a5f5c94b12aa553c4ac4b6196c21a34a40817516c200d463b85b900721a3413e921909f12d8647981752a4200d463b85b904fa09d490c81d90bfa03cc01c866b0e82534486983470cd617f43a082cd02420b74171858919812c6e3559425290a26844c24acb8b7203cc01c868d2692538ca90856d1ba52a562de809c94771a74105943e942f145c2ab855b09a64c024fcc68d0d56509474592dd2b2231cc5d5828523891d4e57382f913fd129614a9288843b1a1c0e28891043a086c37b9273032602ac3a982ef094a481a379c68705260ce49a494a70de622448118d7105dd27de00585cc93e358f4a4049e1a96214444de49c7a1c223de35688f6937f0be452349bd887e135c34481072aa1266698880689023046c50b480b86723f423ddc51b2cea355a38ac10709b653fa310c50f1de116e60ba834c89770144013825111c2202a166c4db0b7103ce01c87bb1d8a03cc1c08f2b07123fac2b48699206e0b341b4c6ad24e2131463242cd859a16f425d42cd8d1a03cc2e68beb006a1eec01c868d1d8a03cc2e685690d320e0479583891fd640dc9fa83690fae1ccc31085f71432002c38a921d0c6a22bc40883092bfe07ec4cc8d2105f20b3495b8a13025e244a4ccc535221643fc74e83bd0d2d204631a95ff1d8a0e041c48339042a55e4a0e47158d1a3b1407985cd007218841c483810ad23cac2fb86990cd61c5467c834d102242dc964471580721a3476280f30b9a00d400585690d320e0479583891fd640dc9fa85f70c4251fc2f893970e2a05d48fc88a903f61eec1a5833506d21f5c4cc873308e643846ca82cd12820be440043698d1a0da24ccc0350fae1ccc8708d95059a0be4875471580720ce41a446219d8a03cc1c08f2b00720e247f5869908824d84288868d107a17321b4c6910d5a0a3e47b879481e71eec76280390d1a0a3c079921d05ab12e41b4941481e71a3416a800b051e00e425c8ec52a4245f42e683092c361c5419c80f30c4113f625c941518ee0c24b3542d58d1a00d401c87bb05aa0a3a1b4c3092c490b5625c8ec5282a31dc18485b8851f1eec7628f2b0bee00e4346952122fa05d41b495db05aa173427e828f1c2a54842b48f2b0bee1a64335899909ca041c090804d1a8e4c24b428536933304ac0949625298636dc1a3428fa8860a3c272812b01da2c6a38ac5f728863b14795824f26424b5c97944fd80721a3401a83690bee3b14aed81750f7631dc27cc12b09ca041c09043698d1a0da400584bb8f760272079c66b0bee15a425d961b09f2340c07680f286d317dc34c866b06d21aa227cc66b0bee15a425d8ec5069604ac681804301e512ee343869905260ce4a5390df0cce16c428185ea86d312ec4548ec5006a31dc0ba95210f7615a42fb80390d1a549c2918369243a35dc2f895ff28c613e49a2930902550da62fb85690b7a549c762917d2a420d1468185f12bfe03cca3184f9268a16c402193091d060da225dcec5006a31dc3dd817522fa54842b485f70cd61a342e684bb210e38146a18715008651fc09581210f36139225dc68d0b9a3b14a9087bb0ad217dc01c8523097618d46a185eb09fa529a25dc68d0b9a00e42fb85691d8a5484aba8a1902ea45f43dd83450672381438a804328c613e4984899886d30da425d49999a860da4af848f38d1a17323ddd63d0f751f8617883468f7700e43dd80350d1a05d42fb8ec50d3219ac8c6834d04ee15a43a08f2b05aa359c63b85cd2bb61a1c70a834725ae16ec912812085ab15a476286990cd602dc02488ed25924e0c16782d50fc51eee0ba87bb0bee19ac01c87412a4e1a3476286218ad217dc2e695211a72187c31093b7042e17c23ddd5b5007205d41a695271a8505d61848039806a00e40ba8e32807300e40ba8b608e47548447942cd938e) (ReplayFast.packedGroup 6 0x28fc41181a50d1a2ace3fe9484947f25545ff8c1f01ba1584a784823834a1ff462a96970a522cf23fec29f06ea16143d38721296a2acc72882ae8c7f11e43b282090072289431f847f27b51b9e28d93e08c7f00e44bb86e70cda145c3558ca5113a1e5a104c76508f21a642fd863f04121ff430892010b431684af8882315711ff6104868d2902082431f876508f209e4a0b87fd03f628fc47a8ab92be22e060d291af0d5a0e540978c7895731ab45cb4a3f8b4221a4af888238d1a06947088375292d082631f876508f2130c4118a3f041234f455c960484134a9c3268279282e51b41048c08947f208c23c84c30c7e1d9451f960510d22ae6ac88a598d1a06947088375290928fe3b2882308f2130c31f803904f21cd44f6895516fe2ffc0d295d50ff62ae239ac86914b2069451f89ff1342132c901873494b3313c7084869853e273c63d8b89034a0dd475e482388f21ff413c8a588c7f00e49ed863f08f118462fd87fd1046510c03580890c223fbc7d6866310d204cc97b4b619ede4e1c0564a79839e3eb41f3452986120ce42944a598072593a43fc34125911d9601a868d0eca1e523d7d19f0c161eba3b2c76508f11e5e3008279282e02dc904941b120221fc66947658eca00e4581868d284a2c2c56d8279282e4b2490181fb04b60d04300869d24122b9c8cf83750c163522261c66d09851d9634694250c7f09e4a0b92c90ffa480c10483408c2322b4af3841920a513261e68ce089871a642fd933088ff146c7b786012592155ca218db1233d11e601c84c32ada18443b2879718e211fc53c8df50fae1ab4b028c1109921e9c39082a7055e18fc06b84790d211326784933d183e306c2fa8687099111fe3088797098655b43b2866d0d1a11fcb5f86ad2902296428f805510422e5c7a08c9894b31e5c30884c318e211fcb5f86ad2be225c403a8b610f4e1c2c390927724b629625b0ce5524e111fe261956d0c2258f43b244798a2e12e423c844308fe0e3c02196488f2f130cab6868d0f2a130cab686110eca46b401c84c32ada18444d595bd15b6291c3468b810f2e1e9c3858231284a07ec9a48ac703fa2c2c564cffd0b951e5e72a8ad28ecb1d94638879717fe2ae43d3872124b654a45bf4ab9a90e16123cbc76518e21e5cb1086ad06ea3844438d529172d1e5e3cb876518e22ae46fa87d710e21e9c39082a70c7e4c3c3484ab9950a0dd4708952914bd1e5e3b2879717fe25544d084cb17751e5e638879715661c743d188718b0a21c41ba89fe9567496c157952918f521c6627888e8f2f2a1448f837501ba3af23b2c9ab15ce291c56d95bd06ea1ab44478afb0f4a1d943bd81d715e21e5c31ed30f06ea18f42a0479795ce2b6c3568afb06ea291c5c083f90796485c57a8d7f2a61184601c84c32ada2a745818a25033e1e5c34683091b0a360c12292030c2246323cbc039098655b43cb868d048a522c54e956d160628940cf8871142f0c2479048719c065a2c04b8f11142d1e5e4bb8b030dcf31245fc89a0899319b49f18517210e21d468c8fe719e1130e01a84c32be200e455c84c30992054cb5f86ad0d1a2bec6088b55288a5204b4b871d19321c2434c8ffd0bea07ec900927700ea25c2264c035098657c4261803902a65afcb1086e718222cb42648ada8dcf0dd4356888f15f62d54aab87a6898700d426180392c7a27fc4cb8a2513da26ec4d5837516c218c63fd88708c2318dc2e744c3ac7a00d401c84c3156656f455c85951592051429e80390d1a0e2c6608c4f1b12361c81d918d0b9e05ec31b86310dce423c85387970c212b265298a79150a19dc2a084cb14d92ace5818b59153a4c3c55944c3806a00e460a8c3f2b7a2b243eb8cc1189e130c25c84db09161a42660cb2d15b62ffc5dd84cb1565313e1ba9428898700e41c58c3f2b7a428c81d92b309863c8c5c0814d2615130e8d089010132130c008839695931e7c6fa8ac90b0930fe48f8a5314f2291c54280dd06ea53c43208e7c982b2c0c5ac8a9d18922acc5fcc4cb17cd2b265fc8ac915a92fe672a8e5a97d71a3435696170f2a32546389264970324b403a8ada96db3e34b458f2096c3265c512944713552c6e4d08b029597132ca424ab98d1a00e42e5450980da01c4284455589b6155251dd3f70b6e47224fccb81097e2db24e3c1072cf64c1c26d9170910f1a24084844b2aa11e6e0848ed88e2b19cc8ab4045808a381a379cf2b1d8a55dc4fb4621887e135c89245b98ad217dc2f895612bfd13f621d95e888d71a2428786210f364fe21cfc887189e399a16ac6610cb630520bad349294e4e5c38a40f38d565a02075c2cd0d9100e607584b901e600e434685b9073e002c37084fd0c0a09dc6d3921905aa2ae41c4838102ea01ac11b8f4b004211aa27ec0eb09720e7c346800b0dc200e44e38e24873f16e407580f3007200d4346839f0c0a09e413b8da7250a4864379817509f927de1c48381187d268e3c994d108410e7e379809d01d61bcc01c80f309720e7c18485fd1596268c1b446f3ac7a0e7e01a80eb0b7212e401c868d13ee505408394ff0d560e7c2fe827d0de527de07580390b7259f41848250938f0c24078936d146e04aa4d1d3f7137a522498a46f38b26486427e446b9346009c25285cc82eb18146d38277243211ac2e640eb8d1a03ac00581752901))) (q (ReplayFast.packedGroup 6 0x18fe23c911284b704fc041863f0d1a096ca40808f0a42058413c92c9253e3902383c5ff231518fe12d8bf88b43194ca1a4207a5ae081a2bbc0ed2a75081e2fc8e3b0bd6081c622448d8bf214dc9278de288ab151c372425b827e020c22a808f0c0e096c7d58a7b0a42023c0b086070a02456212dc521011e181c8c581612cea3dbc42d825b239641a41a44455827e4c3c22a848d08aa509a246c5a10fae37d4745425b8682096c1318e3a88ab04fc041857b23e651a425c8577091a16843eb879f238637d422a808b18e23c2492d8a5a8b431a4433b88d914a515de04792c900ae467a246c13f010647cc25c940f0d221f5c3cf94690bfe3dbc290857b08aa2c2c3838fbf0c160dac31c88bb231111568f985ff231651a47b785210d1a438c22a96d5091a14ecb4285ca891b123431f44559ede21cc99a8b612586436c588408381061a34a40845509721b8409f445581061a3422a948088f30094a3a44558af6269404184550d561ff442884c31a8111560419426848f4984925925e843f11547f9420d843e091c8e54083827e15ec041866d0a3e08244d2903d11ea22748e5967281072e04106808308f23482041cb8104f204fc1a482090af65a9428d95b30ec2020c8cf8db11f5508362bd813f17025a9413c8209069208342bb919f0c2e3fbc2d08d208aef1804439820f1855083681e86992d4a09e428d86252b661934929876128da00942bb820d010618643198b6107cd2e062bd89a5837a082209fc0351cbe04fa31fc5130bfe421c327863f068d1cd62fc861525751c9e2af93d888ab085482a413f806a04fc22a87270d5a585cb4b8a1c8e4f348422ac7352c6a1c9c09f868d134a525c61f84550729269669087278e4e302409f8b3d2d2e27fa393cc09027e26943938936934b306c22ac2830cee1584b1389a10e3a1c5c3d184550d751c9eb4b8912827f1cd43468b810c0e269428e8727130604fca5588f8827f19b43468ba724d21aa43a0813f025e321a393c9a50e4e1cd24d2cb81182a269492a87350a3231544c18e311341216e34c86070a32216c35486510c9a28fa4d2cc1f0e6a2fac34694c7134930fe49b965913422cf260acb811616509c39a868d0f2a2fae3f985191042467c328864d0c3228fc43f4b819702313c04e4b81982a30fc62792550e6a52ac39a8beb0d5a15bc30a8ffd172e57c443681fb1701313e39a9635182923660d388d8987f3054b1e8d20983f1aac4288e36982b30545fccbf91a4130566048c15123e2a1423f8a6c982b1cd428c8df50fae305460d86771c621a4260dcb3d08fe2c8a60acdf50fae24dc33b92b30d21302639a8519281e38c457386910fae3c9c5694bf9ac2e5afc33b8df50fae53043484ab38c2a172a3d7c2790f5d2ab639f92c694b3200c28c85ff24d618e43ae83d71fa922b61ef81cf115a198431f4a3f841e4afc7d6935d1fdd22ee20b8fd48e6b15ec39a47d386e6370a39ac0350fa61cd4b0247d38e6a22ec3e948859dbe3c223e9c8850fa61cd40eb8199165a0a0c47d8c1e910b075c4428615233e06f2442c73511761f4c39a81d703322cb414193f118351f4e56d87359cbe075c51f873503321ab4b0b94b50e3a1e8ca3085848e6b075c39a81bd09861f4c3fec6ab0d1a56445b2969711f11f4e0de84c30a2e09e447a86012412197444294f48e6b075c0cc868d037a2acc13c87fd167a27fc141969727e2315462887d30e6928fe3568afb03ae066434681bd147e130c5858f090f461f74a1284c303ae09e4a07860111ea1a4490484b90cba22149974a3fa81e2b9c2a08ad309962b9a4d6c2f505f22412022c0452ba511861ba84609327139c8a148bb93260be417a89ac83af08240eb88bb2ada23de47b8d20936b267c51e8ffb15d5269634686ad25a6525c71489a083af082445d956d059a082401c963d03ae0be4512803911760824178963d03ae0be4476899b2a52246448989cf18e259f4afa89fe83af22ecab68039160622ecab6820905e2266c47689ab15e2291c56d8ae715a6075ca328e54933709441a6446ba42e3d9423548dd936a23724c9caad133523764d282f7156922ee10480351cbd213641682f91099225e0f189188de71a64379429194820a422e9c4410ba5224e288959c8ae70bccb6244a583d23bfa221c57309490df6221837c90d3199471c48238d3234ea3d2c51b02bd1e5e04d95b88ecb1a6446e4329a4b20ca2373c2791e1918fe45d8897112518f60378fef038914a60b280c5239511fe26589a088f3168429495f0841311fc104876508f200e4af8863d02a606943468ab9050a23ec934463d8072054c294c68d0d5a520493496970a522d5223fc47900721e5c4c9879708f218f4355847f146118f631e87970c7e1d9423c847f2c0a296469e463d8f2e18fc10486e713da27fc51794930f4a1dec31e46e78f2e18fc104876508f21b9c34686ab11f25a5c74346e7a82e23b496483270dcd1e5e31f82090eca11e441188690f2e273cac889130c0202dc90488f5120259340978a128f2f1d9423c82090c7e208c434868d034a1e5c69e828511f623e2434c5170cda2274ac885170cda421c44e868d0d5623e4b4b8b6526920ce411c961a904718fc104876508f22fe40d28a3f104621a43fe828511f631525fcc9ed122627fc51780dd29263644a0887a69047) (q (ReplayFast.packedGroup 6 0x71416e811102060b84915819710ca01441c38985129a252a283c5690a0d1ed629c83b10d0619a409382f123f21f7c16a81210f6a47bc39b8b7110b6471c2c9869f0c8206e40d586970602218e0f181f690b7180c20787550d42031a3efc11105c21cdc43281b92dd625c2283c5f71d8a218ca9085068f6b19a434182d50d3217dc03286411d4e59721d0cacf14cd06e66a083a10371190632081d88aff25dc2bf8b028e77225c3a889768c8323a43ef418f978a1abc54c8b97192a067c0c7462986fe0e1c7f5457f81ba312225dc127063f32443578ca484df06145f54127806a049a128c3cd1ea5049e2bf812711ee23fa093c8f70afe049c5874195a9361612093c1270afe23dc178819511da58f41a68a33290a069496e825128b631d20cac1270afe23dc1788c33032a15ec0de9529069a146c1a391ad04ca0cd418f855704fa34c46d8852d0836105c3dd820d23121b142ff87070c52331c8c685a10b96008c2dd91cb05c2216a0cac99b2a5209bc25d868710ea30cca94963d032a15f63da857c832b3c243d381950c821cec5e18b868e7715848d28885171d19064b1895112ad15f65d2898118de586462944bb8af6172a1eec2851ad909be6199529175a28cc55489872c7a521406e8edb0e3a1e8c447837325b9065639d87210e1625245358bed04de2dd2093c57f0f2a2f2c2bf88f70af60bc4093920311da54a413a827d1faa06f425d8c3304ca327c554857b175a10b493485f50f9a06541f1841707b23e741ee44bba40609f4a9488ed0a3e03c49b684bb02be17fcadd93932949049e5e5857f11ee0bc4476857d2a522a5c4b78a1b18662e54093949701ba3b6c38e87a3203e223a093c57b024e2a5c4b78b95110a49a42bd8a850b9515f661992d30afa525406e9529175a3b6c8d2871f0c821dec9fe8bf48afb54a4619857b037a321c0938bad0cda15ec5fa857d088221b672b869907be21b4b1693e30cc619549158ed88afb1a6433692d319160a3429a812f2022172cadd857d13b105d619c81750d0e502a5e5c57f29012efe06e89fc971f2a0c06e891c950b1a1c43a457f881a00d42bf90911a96230c5428a1d29062f8457d8c6516df0694a2d4a859afe520c3578b0d17e6069454247378e6e28c21e4d43107921de2393c43f26ca446a2bfc6830cd246f425c9403269e15fc90195291b122dbc2e086372d321c9c6208b8f17c11c9e01a8727171e2b4c5bb8bd317d20a1461f4b8f86e6516c2c294c518bd1c9e5c48c5115ce30c45e4872718692dbe132940316de2e3c5f0945b18c92e3e5c18c3d14fa2efc2168c3b17ca10945fb4b6fa806520cb778a85a8b61abc639457f9b1254a48de80350d064d3ca0184b91b2215fc6ca894717962b345b79619177d15fe2e091bd2a521a0c9a79403097200d42bf8bc915a630ac5e9457f8afe0dcca2d8965171e57d4578457f8af62e244ac8c5115ce342c5428c31050a157c76f84230cf215fc9ec8c5517fe182c61a85f524d6144c1ef875c9b2336445f08d9598ca516c6204d91806a5064a4186af185631ca6c4c0352b8935fe3578a309aaf1a0c334802103b24eb26a2c12f202135061d08e6c9a4f349c6a04d43a06a07ac7244d419bfe398472e4d3ba9a64292693c1ed03c607c47394897871620645d888971c6934667c58e131f2212947c347378d5e287218fc51b284a2aa45d681a7050a346476d80d7248e057c039812d04661cdc18f4d198e3a1c5c3849235046658c492f4c9b8a6a326a67cc2972b8d33069f58e1c99370a347d44c978bea02b43e682050329321e5548cb5130e2c3c4428bac95ab0dcc56a4c718f3e4cf2627c56f0c3e16ec625841b1c193116287852d0aad22160d3888492a310d425e8950987f10d470c4bc3a8b62e322bac575192d2e7e84f83bd1ced0ac628882b096e717fc05693590eb922264448c9b173e2fc2393c2850e4d21b6978886d0396551c8c94a7b978632ba158c441056123de01a82f116e623dcb1e899b14f530aea2d8b772c32252a53dca7b15ce2bc44d58ad32b7a516a53dc2f918e2277c4ff945b141526fe4df8996897754a444084bb0a3e03c40af936d0aee46dc362812123d60ce410f864693b31a1c4ec49d58bfe021453d49d3852a07548e444bf93a612fc26589d490eb4f8c6788874983f112c8734b6196c21eea60dc66d26da03c4b3980890476578c92b93492b764d9260ac6c52296010c2094c09820e5894898812485cf1a1c7f582e705d207549b34bf98d8a104a5f5d571272a18e25b9c68d0af60bc45b94a3b84f2173a093c10709ae4fdc2e58a3b074e0a547f5862121de049a52dc06d00de01acb3f824c91b35a742f8861f2b61216e6a2816f1a4d1ff6006801f07225732314c39103a654ea298c6290bd5101e076802681df04fc04180ef0521096e047926725cd03be2bd813f010603bc18795070aee4d1c90840e586fa3d2a041ce5f027e020c12d92b904b604fc8d680e4840f0eac20d8faa81cb096c09f866d0106148444d80e504b6020c09f809d0bfe3764440913700d203c49b680a71069039612d813f2a0a020c29080f126da15dc0af808501ca101c85081330a62081a072c13f0106148412d80f102be4a7c2bb8407214252ac099833b0a620392203c13f0106096c3468341251e5abc29080f126da057c20395bb1069) (ReplayFast.packedGroup 6 0x17f490183d904ea58f41c98fd504de549c1b28f5518ee47bc62283470b263b141d783350c6a57ac9ff810d0222108427b852517a225245688b7507ba2f5a1b2c3a105e2019414785fd091a480c1ec82752c7a0e4c7ea80972a4e09bc269850f23f213c436d914b243213740098ec5075e18d49ff83650a0e22144b18957097a2522283ce1f12ae2524aa7895289e3549cb1e850f068e1a847ea866b025604842a8810305c60b7445c84f127fe287a278c66b0bce33ca1c9c5fd2c660e4c0ec44d38aae4c8c2ad82f10bfa480cb1e80972a4e3f5420b841f0a5a13748fc84d289bb1b6c08a921907d657ac2c944d384ea17f433584d32b6a076486986a889a74bcc178859127160d941d1894912a63adc4154365932a24445148a2d06ca28447a78e3485af15a42fe95b52706164c01182d687b30a3c1d085fd00ca1464a34848d0eba22ec1ec448d85e20e840508d3087d351a42fe866b108e45641bf84171746498a1ecc5192c360cf45b943d3a3420d321d0c26f0b990d96488807513d50ac614b8c1e851f0194178899b051e1a1c09382f104de2c0454d8a23033e549c5cd85cf10ea32842cf834d068e099419a9384851f172c137c40d00c909ae52c8c450c6a569c1a5422d89a609aa0f8caf31256291456c8ac516162c2427841ed8bee17aa0f1c60d161e31d46578c5b175a32d453d8d2b086a0a142b192bc82eb067cb0c406582ea019435681e283cf277c17c8ad283c7275c17c8acc80cb05d40328bf4832f253c50e417582ea065c032828e832f1ab40ba418d944a0be4581417580ca327c032879507d20e842de806507d20e8400583d302ea065c0c682f1088e1a242fe866b0d36041c76382d51db24464140875503c649cc0f3819f130e561c62d80dd055a3e2438e92e30e12385c0f9822c83cf019455441e38d121a6c22381071db20a5416a8ec7104655d41f283e32a163f5479e833d192e019c27c419780ca0f4c1f483a1032e505400585fd0cd605d4554819f1cae144c843898718ea316cb0c8bac832f0fa403283a1001617f40ba81971cae19ac2889087003240fc158419780ca0e841f4800b02ea11042fe866b0a22421c178886c831b1a6c336851106c905d6032879500ca47341e9806507d20e8428381e300160bc408385fd0b7a079c0ba818d23aa164413791c91d4e3fac741804713b5063617881070cd61a242de82d50016065a0bac00b03ce041c33586890b7a0b540ba91f90bfa55dc18c89910eaa063474141e78b7a041c8b881e71eaa1b6c09041e783ce15a424641e78cd61a2408382d5032f17f42c983870c520dfc6fd906f0fb647220c6c6650bba3a9cad6818d23b621bc6d683ff1552065c4c341e38b7a079c032800b0a6a1394a0a82f102ea0a342fe81e303da179c85641e780ca002c29a84e5282a0bc40ba828d0bfa079c2de81ed85e205d4a0a84e50a6a0a340f184dd215a15f47aa826d193643940fe8c7a83c714d414681ed03e2078c8788eb921b24874b1941e7950a15a42fe8641030a568486c83d903ce3f5487846418bfa42b40f681e321e2271486c4507937a0bc41f480650742002c0ba828d0a6a141c32092d3191649a46128c75175a561c14287388c830bc41f480650742002c0ba83a107a60fa4032800b051a14d428385e71552322c4c38bad23f2067c6a245e78ad217f48ea95a107ce02ac05093731621141e2fe83830a3a2fe46738c5c89bb2a0c545891d2c32297220ac6f70bce259c84643e980ca52021d0c06507410f4e0328a328743049c12243658e4e52c2180c62d290106ae20a908a830b0614aba4197833e1d42032c0650b8216fc25d418f8ade34043744065832e01942e181bc80cb065c0de85910b1e162c81591d505e246f43419527269e500c33487e123b60cf49b9806503560d34a72827f0162376c1f490d3031e5a64ac484512225063e8ea83af205604ec72c873706ca063c75b882b12a906ae02081152435063e5f9818f15a5065e8de86830cd2049c17881970b8606aca01934f2a4e480c3cc827d04ea18dcb4c84dd06020e849f383d30d8a046cac443d38a0e28921d0d5ab0c82004492b86a1012a0582180d5730aee452c66183d319cd06ae1788683032e170c8de812728064d3ca93885b07160d1c1a686351faa46840d5811b022a0fac17595590e7506ae0938a250d060bc44bb87db27ce04ec43291ef03560ebc18087b503ee0e8242dc2f1032e170c0938683269e46f4a938669068e0d3413e8fd512ee216c34d85132441216e0938a2509ba47e442d8ca902360fac442c75103c638d242dc127144a0bc428387dbab560b8400880211119141e0e281b907a7151c648419785e246f425c86830cd2065ca01934f2a4e480c3cc85c90a0e539419e853904fe4b7c05887df07a64f2c06b87372832520c0c78c23154e2eac5f986ed86de067c60743d38b921cdc37695ab0fb61904a9083d28ddb07140dc85471c4e1bb23efc5210c0653ba3dac1e303d60c02391c5211245141e33485f717ca3b142b496990e4507166a181e303e2392a0cbc2f1237a1a0c33485c928064d3ca938df329ca451429c8347067a09fc96f80b10f6a1a6c283819705aa04846ab91ef0eaa1a9c30183e91ec1065e17894030d064d3c8de95271be653941a386690b920cf48a292df04fe02c43da85070e6e)))) (q (q (ReplayFast.packedGroup 6 0x5d4083940313360144753828f04e214dc94687490fe606ec9c141758052049c795806d294e01ac006806f003a06343f985c3037605d47b7880300722254435884911e220a4403883900ea07f40cf8f1c82eb049c01480a50136028c844800d003a1fcc0dd81c50b8601b4a53800b0b5621344358849105222f440388ab02ea20e20e2c5c30052029404d800d1e723d6c01c853b229620a414681b8831b00a40c6840d059a23fa0c6c029024e026c038806b001a452c0c686050f7a164420582fc824f00a405280a30136007c0068127108a20747fb82f911d61a0c8dc9403118623441c8887b22960eac0e285c10d5e239a0e2d08903890a3e7ad89bc84e3007c00d800d003a4f04741418d813602940519089001a0074416827f0376349a014c0350051032660284bd1771014632a82d4805301440c68605005219ac3a082f1068e0d3413b82712a5203245b0918d254e0ba4362823f262234348698c7f05c225d2064c2f100a200a40c683470c0a19ac3a0952923f20e8c1e985670d0e0d3413b828f11da58f44cd840d07ba09ac6d381b7058e08fc11a83e30192040c1708027074a16ec87d8111059a0e82064c5670cd604848f78755019249f483343e38c3e57fa1eec6870c0a1644a90921d250a31dcae9812105c2313a1e9c34d04ee54a428c83d30b8a452c1eaca0719850e8e476840d0b990636014840d024e063217fc33500d100a601482f100a223b4a4041e38cd61c8a014c05103c619ac01485c305d20bf6aa48c1117c2109464e42e98c0e023c29094ee85b323b42e442b197620ed447241d99762387c1db88e482e318149cb81d92c66027cb22402980a20bc4476805103c60bf416c80cf02e20b6401482fd03c6014417885bf0c0a0ba46d393b1020e16fc15891ef09f10ac60db85670cd6009c1589119018a5022174cc770b2216fc30295db09f105c60b8802885633fac013912723f60ac216cc02905fa0bc402881e302e2274c08381710ace50b4174837f05b2009c760888685d33b1c0b88567285a16fc3028da705d211241d391ef27aa271c8a584f885d318142b38107285a19ac7f5906f239222d4350920f047e104a16cc567285a19ac31488b523b225d4b264171a8061732067d52104d500a601481e30b7e5202014c5cd05fa00a48f781e30ad6008c012805105e218143359527019e05c41a3813b05b216449d89527004604ec1a3801305d258e499183b106c2143405085230126512c6a942e980260094174869b200e0f72174c5350a46354c6738ed30d2d0b662b58013004a1814493859310160d641ad8ba10a6258aa0b8c8152b1d033e178805103c61814014856b06fe164c1a6828f047e0f5420540298b9a0ebc17e805105e2078c3419527019e0ba400881b702e231dc01441718c0a563c76295d30d8a018c0e28bf302e2389a0e2c8630df105c62138bba80c70b644ef402985e2549c0078605002206dcac7813b00521a3415e8049008616240b895d3049a093c6a982771fc6148c1f1853105fe0bc403183a3038a151c4a3894d12d90bfe0dc806385fe1cbc36382d900c621dc48342e99fd60e3417440cf85e21a0c8de952700a2078c1e980cf01fa570c01095ab27cd0f4e3028011036e0e1c04683d2819f1a0c17880511fd6033c174c26b004e040c9f395ab05d1033e0bd85350c0a0bc42c895db019e32f46738731198d033e2c485910d0619ac5b580cf067a355a1e9cec52ba50d963448feb0f36009a17ec8c329010b9e3f883bd0786445a147d053069909ae302856d035e164a0f1c4bb05e223b4028418d831a329a0bdc69b0a263c620a1c68919f1033e0678666818f0e644c740658a2e137cabf8fa3070211da028c06505e2266c0bd805104d600e4032868d03c6002c178963d1eaa16f48ea83af137e079c3a980c70796480c16393950256050c7ea883d0aa2287a063c28f05f22bc456d80c712590a3e5058913018e27b2135c2f100ca05ec0f185bd00a21a3400583e9051e51a42fe8b5f00260e1c8c4826b22bd0a3e03281e302f61464137c66b1041078e166805082f70144093818c818f46041b78e3e80a30a3c33580650a7a0bc415e826f00a2051428d86e1069a0d1ca9384b9067a3eac063800b09be539413f83d30a7602c434d9699279659d40b087df00ae17dc06b80ed0a0213fc82f81e30d0e4d849b2969505b606ec9438a33038a05ec371923b0e5a0bf41738aa518ae2fc45d486ed18410b9e612882b084a07acaf0964b1e5d031e295852f0f7602c4056405180ca0bc44cd8065051e0d942b3826f0cd60bc42de963d018e480c17380510d4e1a846d3834723aa40ac1638f5509220f766db812080a30194147826f06ca0bc42de963d018e480c17394e50ab6155c1e9805123de04441d58bf507b323040b4872a87a74bac96f81152b2501462de853b07a6549c090922b00a247541d583a1a5ba23844c340518d36549c2b386870cd60144762821d068e110c16e913a85cf16f4178952718ee487409584b906d628cca128aa9290a2eb44c3819f2be9031e1788065051e0d942de963d04de180c90180c71b4e34a442540c78b7a539430185190ace19ac1bf83870756031c8a782e6818f1a1cb5894cd27ce031c966915885cf1a1c095812105ce0b8435492c10b750d9603282f113360e841788065051e) (q (ReplayFast.packedGroup 6 0x3cb4821862f07ee10b42a394ea8f171d3c6b290bd07861d2473a4753a0861d460b48fc88e9f0acc3a4d0430e7705a439cc1151f911cc60b69042885b4e3c08d8f9486ff235c8574345828a052480a80c526a10c769c78f9483a33a0492d4083803e020c46e4163850a069c78481fd085a23ec3ce826505e248d418e83448263058c0fd81d0820301a4a2591df242a007c66b40a78d42181439880a70b2208ec20940a78d3a1a64398941b0e5e197c32d86530cba181437a837f2bb6593466380a7049e434c0b98100814f1a7434c941b199601bc34d80a7010e08dc0348cd303c204c46758db102e6339a098c60b0c5e18e4507813113951cc632d942d0e5e1814398824d26b6242490e83d48e631a84302859108261cbc69491fb1a460f54089834c8e5f1484335808f0c0a53ba396c4372aa5132636284c8827304e458f472784ce51140cf8b508e4b160c391c77b2a311c1e0fd8bfb09e51be628d80b72b661d8237bd5451f551bd633585930d3e199a376c59107151ba633d8b6684c316c4130938a8dc748ecb2544d1926a037459d448389061342363c2f915611ae617982f715dd1ade50482f5133d13461db93c90e9e1e2c26846838a02588a02bcdb100d6015a320c4e70a6918ce00f82fb85f64162314cb8f1489187e30f96688c4f56cc0dd461f8c3e599c6198a448c3f288cb338a9a8c1b04fc61987248bbb36046648d7b152634622d5d3ed22b245c22cfc01307aa162634e86c5229602848f086268afb1a3461780388ae34bcc5854531806a2b4c29882f313bd14c600f8b228a0f0c2ca9341cb8c0a15a4a00820f1d8a22dc0e58d6689e30a0c0e487d1288912863eb819911c5062e2fa820f04f2505c3f29291207a11e4023818b053245ec3198fad147e4f5a236c64321690c460cf8f0683cf170c0f341718b8605c40f3c03917e905c60f385c3001616f42fe866b0182421c0b8850f09e208aca53962882e316442e1800b0b7a17f433581af02e21d0427893cd03ed079e0cc85c30016079c188445f803e141a188c5c317e9079e0f38bbb12960b1438e8709259229b403a8dbb04650b16569925b16ed0afe964822b83ee053c1f6962307ce0c24050856900e217f458880ab0b86002c34c801f0cd653241729457279a4dcc10b965d00723b14ada86892432504c519828d062107de2e1800b0b7a3d9403885fd09f211b40cc85910b16128496491d5296e0fb41f380ab0142106436d8b1103f649fc9b9804b065a0a04162822b14da204c0fb8831057e262417c8a3484573d9422f81e7129608ac132820484572eec03a822b15a5117e72f8812858b5404005857b0a62117c162883088bf252c5d88e3511ca21dc1a8924108be166c1fb8f0302ce41aa162c2f103ee13dc47084b9022e1a4439587d7058a470c48294d9124114c629888e1123d14c65248a69122e1bd44c644af8c6a08d4aff44a1894202841f392c9029d1286236858b0b22066427c85c3001616f47b280710bfa1b6ca3384a123aa0fb41f380ab08322c440fd927f26e6012c1968281068e0bc431c8265095e06340fb893512fa07244884507964227741798ad0895f29ac5688bb9129201d411544a18b86002c2fe93ff0dce09e42f4863888db170c00585fd26223b149db80a1250a02dc2fe93111d8a170c00593b7014248642dc85690d3200e427c85bd0cd6141c20a81932b6a0d64b2b8f65094211b4b47847308ea1a2c257967714662c3c5fa857116cd12869db80a1250a3d94298843f094114c66fe85308ae30bcc2b84531ab2a219496945078bfa4c4476285c300164edc050928524320d64b2b869909f216f47b290ed009a0e2419686650cb200e42e185bd107a148ca2e84a089f3170c00585bd1eca17f433591fb28ae13c498885691d8a4edcb2b83590b7202ac27c813d19fa45f4194868b10fa12d2278c58b09e213e4011813c89ff17f4aae820f0c6a092a27cc3ed14f247e2278d02b0279137600f915716ed134e0db81af004d0cce7f483328977143c28085568943128451489dd122238f450444a190ca24d448e892b12c625244be819f0732072483e448d8bfa12342c9921d0c7112361638638884f1394450853485a3030c3f19112843b05fc8c781e10399086e6938e90832329fc4fa8ae081cb03bc34380e501de50140c8857b003e306c10441d5809e0124ae9419181de007c5c040f98c8e086a072c5ff11021c1c10e80f90bfe109c28f857b1ed603bc00f81d501ca37642468069032247640df8cd722da0b44869448da94a029c9b641d58cda00949b281d5091a2dc48ba861b0b75123600f851f0bfe01a40c8840f23da1b1422191f119ad08762ff84270a3e19b42bd865d0cca52bc7b580ef1f46075410e955b1ac508762ff94af0a3e3dac7d1865d0cda0644aee821d0886383c0de4427884e19b42fa933e884f03bc34c92f90d0e46c443a4415882a34e21f4ce9b1d3e13ac72143e38d6e31aa1eec4a10f950f4e678879308110e9690583aa838b19ac0e243a38abe168a1d0c5af26f50bf61f992ce85d312a49aa42e1801e228a16ac13d1abd09c67d1847a838b180c896418d90ee0ef44724175875e43fa093cfdd0071014620f86b88053597c4c3401f806a00a4093801f0b7e213447f401f824e19ac014806d014a028c04d8071003e003400e82f12112) (ReplayFast.packedGroup 6 0x5dc7e4921905a10436b4883c7218502ae2548cf080f301e41ab8cf1218204341d5841b0a7a02ac217876b0d9e06cc0aa8f2c836700dc18e40ab80f21fa41ab8cf121820434a6a90c70f260eac20d80ab000618b431790b302aa06cc1c580390b7e30920d9c519264e181c13f415586ae0124a34838c821b0fc41fa838d00923cb203cc079217a14f4821873b1cea1f2c078d5e1254a0bf203cc7530dc2156482190bd21860f0401b8f9508b204ac4a280371f2a000c0a681471e5a405401e8093247e580c1a94037806e42f40d98fc9021a03c201bc3bf00620cfc03c80372182518c2ac407980f242fc1df83bb218501e6018833f0a3211d41ab91c6806f00dc2558e74806f00dc001833f1f663cb4b2586cb0ee200c429e815500f210aa19fc3bf0ab600c2174d2191ce9055601b80030fb20efc86180310a7a0f1c06140f19cea00dc018853d01e2578495292ce806f00dc0aa8f2c81870fc421540378062051401b90bd018639d482182e9005700ac3da42e98a36156c7d58d6505650b4673a83c70566127486140c38062046c3704037806e430c08d814522c239d201bc54f03663f240a280c3217e0edc1fb803722ba0fca061d04300da06cc7e480c30006366c6ce816d02d6431485d84a908360ba406682e3067e03b4a9c8363122a48b203cc3f51e5900ae015964b0d861b3c03c936902ce0fc440e42b5883646ec86082d10a6503c600183f107ee1f647964031a08610b401890bd218612ac73a83c5018200c485e800301e24e74898853509ce39d4af086c10e7e22c4a8190c081e343149ce868d2186410c01890bd0a86120c85f8cf1218203c473a83c50d2e139c7d340f1806242f40868fc9090a0f045e94031877e00c415a90c3282a03c485f83bb17a6121c42a8f00885b04443a842b5856a0efe0888752856b120407890bf21860ad473a842d07e2410c1df8de911161db2216c0f1217e00c400191c706b243042168f2d250a05560aa854f8fca410a15ac04d0006452a078c031056a4054078854f018605bc7e4454f806a5ac215ac031009a1f9c1ab838d0c06366c6ce80c5056a44d407e42b580da0d5c7f68fd3056903c6018804d0fce0d5c1c686031b36367489a4031806203c409484ab800644c2078c031218603c41e383f3821a39d2078c03121860fcc85f85df218a14fc078854f095633c22efcd9f108645ba2a7d0c1218a4b945ea94572c2512ae1f990bf09521e2a1f9c03121860eec821854b17c10d4e205864b195100c601883f109ae0fca018c473217a12ac22984d7023639d401895e10d861d0c4138379217e0d4c3e544ab8786046c73a43f388e642f4229854f217e046c6788e7521820f0c01895e107e60d4c255454f88e642f42298003076a0d44078811b0fb239d479680312bc20fdc255d3ef0d85128e1148d68885b0efcb56964a87bb3fdc31f4345ad3601e216ec3f70e8d0b4627388b0815f05ac0b490bb019a3f22001c0af0006410c0d98fc905ba059c80a832523c106ce0b49042815f200c8214003a086200c1ee80af1e5a0d1485e80490366430c0018e752086152c05890b30f1610b46cd8d9d05a2017cb5186cb0c5a18bc3b890c7085636f41f893891ffd0b461ee8345217a410c0018e750f16026c6cd8d9d005a00bc7ca907902d23f2425584a305a10f760d9878b01424c0478a8538868b06cc86180031cea02bc79690430a9602c4859878b0fe2578436587710fa102be82180031cea00ac0d990c30f1610b42a5805f0d961dc40b39015015e42f41a283f107ea202a1a2c42d085502be0018e750366430c015842d00be1b2c3b886c30d9e152c3c583f712360bf49c7874e800706cc861878b085a02bc79690430a96000c85e83f707ba05140a681491f2a40541a288cd2182139c55688b087bb02bc7968003217a0fdc0d990c32086152c216891b2dba1b52001c003217e1e2c0508d9b1b3a0d5c1ee83aa800702bc79690430366430c3c5854f217a20ac82180af1e5a06cc861878b085a37a43b6876b0e9a1d64367938f1f2a177c001839b090f121c0868fc88bbf02bc7969043271e3e5403c87e1028a052427388cd2029153e82180af1e5a0fdc6f4876d0e9a1d14b0385df1f9204347ca41b38e921e2c0d990431e5a39d421686e30eda1f6c85e854f085620ae0b383f107ea207680a880bacb643023f0d38f00f221e43a747db87ee215a0d9c7e1217e1e2c21680af016239d43f890bd0092202c3ed805f005a3e5423986ed010e06ca405c6c110162072411c4990ea1207621680a1013634c45f9480ba3fa1e2c3f080af0fe242f405890b31cea42fc6cd8d9d0c5a18bc863880b217636f42ca8fff256a119c99090c090170cd41a547f1a08602c485980af1cea42fc21680312482017c2ca86c10d961dc43f8862d0c5e431c6de880382d642ea3f8d1fd1bba1204821842d2d5610c4860853d23761f960b390148fc31e2c0508d9b1b3a125473793228dc710b437147db9cea086c5bd9078863b0c7482147d1885a10c4af6862d218e16bc3df47cb99e24302216d043085a1ed60b690c4885b10b486183bb217e0f0485e90431b3e1d423a7cf95068a4302216c74f085a0e843cec4950f171cc4862442d8e9e0284863878b218a10b485e92870f3712742a3c1771f9110b63c590c5078639d405980af2166))) (q (ReplayFast.packedGroup 6 0x529c2ee861f0c1a054a0cec69b0a021aa43378014830317fc0c08513210d06062ff93ed0c9e207c946817d064e144c2ff875d01620d220bec5ff030209e40be824f0492021c8c9863882fb05f42ff85130d361aa441e944d0302067411d93ec833b09e432896a50bfe092c1958087135d05f60c085ff0a261a6c28083d7033a1aa43288279065a0cc47f0808702f906760c083db07ae140403885ff0042003c14d906106623f847ef8087049e144c34d883d289a40f20c0c5130a120604289869b0bfe50dc2824181915a513400a417d8bfe092c127953d041641c20bdc01f006a2af20b3c01f0d5e2d920aac50319f904c68998682821b0cd46dd40e18ad2073c0d781b7241a0f9401340df8612266a067c0dd12d5030e290808f026223f205fc01d00de003403881c30bf617c205ed39d2296003c01f810b024902be0578c372a96525a057c57b292e02bc05cc5c1290502bea4b80b9015e29f418582d881774e5c10d40b993e62cc401a8adf05e60a0c05e8c39017257dc61b40b981722cc44f982f3166202f481280af14fa525c05d83150006076c67790b11212033a05ed4830b82525a05dc9f3166240948029497062a000c17980b9806a2b7a057d483292e02bc4f98221006a2b7c05c8b31003e141c2e08b831872562c3fd943c817302bc61b89f3006a2b7c0d094450e3a1e8c2e0933d187102be2e194968157267c0d08a3c80f3146428d81d680db265451689cd0c3e4de44d4405fa8f2187a02ec605049901661a68789068d00f657c8a1b05e62d4a01dc55b2901000e0019042806f120429a402b883e569a002c3271fa1000e0b688030076430c8628005218200dc7ca80030056152c796806b1b62431c01e8e75005a03c41e3805f2d4642f436086cb0c5e012437e87712166030c04a9381182e0884857907903021c3a01ec02b00b100ee862803b007a00ac15980598d8a3cb201ec751218a00f40158f2d009201ac4118bd3007642fc00290c106aa00dc7ca80591cea00b402f86c123fa0e7433c84b90006366c6ce8167015e05ac80a90bb01964d546d882e3218e1f8c2cb802702fa1ac405e80bf0f0e10f202cc2fd007b208c85e805d007a1b0caf0805880bb42f400290c10a7a03c402cc73b1ce900f600290c10eb21904458403b806e12546b2841b07560d8401d96d300f100ee24a841b0a7100168218005082e1ed2002d043000a1e2c411878b2086059c6ac9014806724043128a36800b410c3f287530e6243140028f2d2c0656a40028f2d0e624314b0190430a0247ac0658417277242f40018071015a430c01e803307e2100c01d8eab0426087c6d887c280770f0401b8f9508b200ec1a7835f06f242fc3a2876d1bd100ce0028f2d007a430c39890c52086152c28091eb0196105c9dc90bd078200dc7ca845900e228dcb1193a725b60d3c85f8fb5099e1204af94005806e3e540029042805700dc7ca8005829a00ac85981551cea0014055804f006e3e5401980bb202a02e47e4859100b249d4110822506fd016673a804f00da366c6ce82b3078e0b441ab87e921860ebc9aa846709d100ae0aa80371f2a00cc05c8fc9000a016402e822100560acc168835729ca0eaa015c155005639d2055c15500b205ec02ece75006e3e5401980b91f9202ec80a800500e649d415982d106ae0ebc9aa868729b6560c6b84033800a016401b8f950066017486180ab021a055473a915d2c9649d41f886c304421b5c07080df08a60a7c03e817b844201cc00182c3179e07fa0aac2fd000904361dd810d217d02ae02e8005006e3e5401990c321820fd405582fd1ce902ae1e3915c80bb001402c80371f2a00cc3a48e75015643041fa936922ba1b44159923b0db20d5c6b2805d01c2037c86284530f3601e43f483af0756139483c82c30b7e0694a7283e302f60e2a055c7491cea00140d98cf1056600ae821802b000b42f48b08e75000a0f040aa4005a17a246c366873f0da21b648b08e7507ee00dc7ca803300e602ac861800508a6115c10180df033a42fc3ce807919e22f4c860840b11622ecc4a1852702ba0ad4862419d92361b443a2874d0d9a0fdc1a88ddd1a5e0dec3588679033a0a1c9134203806e3e5405c8738800b246c36886d900660b7400280e08157246c36886d908b2354400282dc80b300dc7ca803300b2430c05590bd0782116448d82dd0da2001410140ab80b2430c31680371f2a00cc00180ab21820fd41a283c705d102ae18e835700b2430c31680371f2a00cc08680ab218a14fc1a296a307e239d48a18043062d02ae18e8059006e02ac092431d80b2430c31680371f2a00cc85f83bb068a0fd48608359208600dc7ca803307760d141fa90c107e2059c0b690150d06431202cc74900b10bf6001921880b318b401b8f95006639d48b090bd00b2592c8ae86cb07ea1dc486081b3086214f417e90c52376153a17ed2932085016673a9161217a18b46cd8d9d056604346b290c1218a4da41fa86d50ee210bc29e879b0f2616cc2d485c106ae139423380590ccd0b0e73a90792166086c16141b383665a4424e8547218906ce0d98e7509ae0bf20d9c1b3208600dc7ca814d00550bf69908f2d06b242fc01b8f9500860e341f887492186410c9c78d7d1bd106ce85f83bb056605563a490c2821b000c0aa810d05d105568628cf10006) (q (ReplayFast.packedGroup 6 0x1ac03393010016025c36d817d03ce57cc183421980d627942de80670bfa0d240158638842330746428ba513022a8403a812f1e0501ae03380fd2a8a170c005809b00de1b9c035800d003a00d40dd80391192225447888291092201c3f6883883c3078430585fd0c72170c006801d01fa23fc01c81ff806a4f7a0fbc253072507862e181e113ca019c305803503c207dc2fe8b0f0cd607fc8c6827901fa0674101c5fd0cd6421c28b827904ea03f403382030366465c3098680840717f42de827d04f209d4033866b0d520d0c28b855106721a2ca6f82191e02452c246800f0cc624a20cec19d175907fe30580fd00ce1a742e18fd500162eb401a919f0a5e067458741f781fa019caa2803903ee305c163810083ef09e42de81e781fa00e401a866b0bfa463413e8275058e305c2c8883d00724754ad2855109ee145c7aa902b015a04f4297894b2cfa387a0f0c60b060d07365198c8b130e2aa4ac3812f2b1906761428c25196a31d46458987258a2aa207ec5c3001651a428c80670bfa19ac07e85bd0e821aa42d0865d0cb6197c05386f50dfe06720dac4d1157903f628c80670bfa19ac35480a701f906ce195832f053657020bec69b27fe04020b8c67522ad053e05385c482634c4421089a32636164a06ac67918e9031e2b5859280cf019c049c66b0a32226a033c067018e024c02080471e5641cc0a740c7812615a403385fd0b26010c31c80490369019e04980670d3219ac06a914b018e06cc0e69300818f0354049963d0b86002c2b4866b0d3200cc2de806728da0ec40b881e10072164401a93f5007205f493f8f550a1e3c546d68557097204c429282b112ca25fc4aa80c712b107860b880d50126452cb1e85c3001615a4871866b0d3200cc2de806728da0ec42fe8035016a1d540f093011e2a047c08a81e702760b5c2c8834b05620d044ab895306de18ca0f3c0d52296019c0f093010a1e53da0f0c0d5012606ce2ac811f069905c606a963d0b86002c3358699006615a40b88035177229ac4a48075178e17f405a88bf15a105c62e180930b7a019c5e98d2b0ad2438ca3685fd0cd600e40cc803502fa49fc2878f151b5a421c25c81710682137456940d581aa170c049800b036506d6795907281ab035433586990c4a019c5e985c30bfa079c0cc81b503c24b2499888ed066a0bc40fb81ff12962ddc5e48f9315a507fe4a48b7515a248dc5eb41f7812617f433586992662079c0da81990c4a019c5e9856928da33d4140853b0ab212e45e4894b16962b4a0f0c6990cd60736287919881ab024c2b485fd04de146c06a85930366072c1278fb30692480c8f041b38bfa18e479588a920e5035604980d504de019c2a885bd0ad251b41d88591030323040b682e682fb475493f8fcc829f024c18340d58ab6143c04980670ad251b429d8558812700d406a80670ad21a642fe866b04f2053c2e185bd0c6a22bc04995ff0022003c6bb9529210e3c4c248822b064652ca049c0d5006a09e40a785690d3217f4335809326624e0a049c6352bfe12bc93f406780ce024c06ac63525e5024e04984bb2651024e0338035012614bc3e040938ad217f41f393b7029e12bc2c940678cd617f40be951b006a15a4a36806701aa06041f38013029e024c27f41818cd63c4a06ac5bd00ce3d942b4946d030219ac2fe817d2a3600d42e1809f0c7258a42f487a903ee0f9c9db84f9066a2294011814f0b263da447682811cb213fc0cc82f11202136c09184f701fe03546578ad116421ba49d040d5aa022c8c9d08ad280cf4bcc79580670f9902d6007802320564e0a033c66b1e5615a42e1803502fa17f4a8d946d242e17c410a81cf115202d40d984810c5a14f41a48d31106e0c8caec81190226047c03380d50ab249fc01384a700720d3c4c388e51c3e0eec2189149073506ce32b844900ce415a0c0d52902fb15a42fe817d0b26060438895fe830316f40c085fd0ad21a64335863503662644394954306920b3c47641b38bfa15a40be86350c2e170c00585bd030211acabb86890b26061401a86990cd606ccb418667057e0b3c1a641b38ad217f42c98f2b2b42567c26941818f5215a487185690bfa05f42c985bd030a00d4795834103ee4bccad086170f2e1f320bec5d50ad217f42c887a921c616e42de8a191e5656d420a87c10a5e3f7c056824f00924e0c1ad89c710fd04e63358edc802f05f400b85ff0d36144c9d7948f037903f62ff85910b7a54f40238b5e802f144c2ff948f002d0206ae28a25153a067c58140178a2617fc00b808102721a6c9d7801507b63aac07e908682ff187c6c141398bfe144c20784090092005c0be808103021d740588639033a16c42ca934506d632a434d862d0d5204e40bf8dbf1b5e365c66a81e5077a3204b65417f82fe364c6d18ccd04460ef4b67417f83c205fc94d81cc827333246c08d8b094a35ea040c5ff0a260f7c44f8da510ce44fc2f781390cc21f3428280810b5506762ff840f293e1d720c0c1372bba03f63288330802f1a6c6ec85130bfe4ebc0c083df02fa067435486511abe00440108211002e03f403783d72ade22441ed862d03662964a538fd5069a1bbc8f982f10b2a16bc25c811f0bba206430f860d163606420d9c651065a3f8493586511abe004401080fd112218b431a86ef0b2a16bc1c8953d1952) (ReplayFast.packedGroup 6 0x34344843f0cda4c0c23b80f50d4e1a843de8927020a4e34877408d80364fdc26b8107008a356cb20947706ae43bc01380430245006e26b8107087e181cb6b8d73070a1ef4022800d0d1210fc23984b32bca0d5c20d95a5071e006c34d91f30a6d006e21f866d00364d8a027cb9f078639da022c00d008a40dc08384d729fd011626b86a10cb635ac053869b001a02fc00f843f0cda11dca688069008a013471182d3075257942ad8536809b3a3466b40458d4252c2006cd4b0cc600340228d6b1ed24fdc26b804d0b7a2782026c5cd074e3fac04d8309181101168d8800d052e0a54149828b0cbe02fc344843f0cda135cb6b8cb108ee0f743538044801b037c0068295052e0a3c6478026801b0a5414980bf278e0234026804f0092075400682730d4e13540b281d71111023621f8607011a1ee402595d2801b004c006843f281a1a9c0ea8620817f042414a8297028602fc038802706be4fda05fc0bf0cda039c23a94ac81cf04242fd86630be201bc2f580bf05261a247b491b125da039c927414381ea02fe2fd888127ee17ec0848663087e02fc3dc91430bd6004c44c41398bda4cb42f840bf82120a5414b85fb017e1ef40138c8f196102fe08486632ac604e479580be827332c40848295052e558c34c89f70381042634c9037020e135c11d401b861204e408481430046003c010801b0d1258745d7841b2c1d04e614b80210036008c225800f003e42a408d866b19ae04e41b243d78bb231d21e4c13d22f50b6616c8970877f072486a43ab833e069450a898b2bfa29fa1cfc631288d02f618a80bc873b0e2c1c880491dd90e6e0d2819f14e50e4e33d84f0855706941ba82ab0e3a1c7c3d1872481570b8c0558ae885c70694171437f9132467a1bdc24f00824c921bcd33b18b10d865278b370846590c59341b9897a4eaa018c1b9006242740f28e9e86ab4c048a5435398da2d6c6288be9145610d425e82f328650d461338f5c86570494095935506550d164bf80dd18a10cfe21a85c315a62c0c97086d327f907760e481dc817b4e748de8f01069a02cc05e432b8d8a387a18ec37307910c5e56485ce860f59f4b1e836885fb4f1423d8665088a4a74269886885d30c2447642e3833e2a1a16ed261172d0b66293896880a7014c46581ef03d23e1a16bd375134e0ae216ac6af16ad0b463578b44859f03bc5a942c38d4e1eda15fc01f0d8e2d1a15dc2832941007600e800d03750ad62af8573034a1ffa159c01f0616335a158c0dd050f0694157875b0e461c7a137d4bf0071039e07a80e70ba63fac53040e19e56038211dc56f0ae9035633980d484570c24763410588920412112c1192761087e04d887284334dc403392708423019c06040bb84f202dca0b86c50175080e6498b5283ff16447d980b683ef11fc05741f58c5a50620e5c12f0dba05ac97d40e181c2072a0f8c1a518e1079e17981c9000507761798003039b42c40ee834a82e72f6c4b1413186920d1c13282f103e903f697e803881971464909406baa5203ba033c66b0bfa1d0403381cd02e60674035803501fa007c06540fd80ce07340b9819d00d600d458589b70197260c5858c5508fe2fba035c0fd02e607342de806b006a032c09881e1007206640f38ad3160e2bd45738adb0ce60dbc35f41e793422ffc6288c350ce6158c1e686910fae470c3d893d10bc252f459e4131806a01ac07e8173007206640e685bd019604c40f0c01f1cbd04c60988adb15a62b1c57a8ae7025e547a098c9a118a21c545c4406b80d604c20cec5c30015032e0e685c3001625642e1800b01fa05cc01c8591019607340ce806703c21de43b1895503ce252c4b483cd07f20ef401a93ff13cd07860f0895503cf0dbc4a541e1a56638aa0b9c5c3019616f403587c114f504c625c8558819701ac06581e10ab203f42de817300ce17f426d83af0762009400981ff02610786183817380d61f041d040cb8b8616f40f381cd033a01ac07e806702e618d40f08a2113c607c406582e683e31644a909571073d07860b9863501fa17f4033959b00d6032c88e417380d603f4033862d0a7a05cc0f080cb223a5344101911682e701ac0ce817301963ad20b9c06701fa170c0f389e3144207342de85fd0c7207dc0ce806b01960b9c86a859103ca42aa065c5fd0cd605b40b9817720063ee406591cb2a36515a0f3c1e703c203f401c859100d618b429e81f1040605b48324203abc20f0c8a341f1a22e03c488e41e781fa00e403385fd2b360fb4012801303fd07860ce8e5300d605b475a41cd80d6504a0cec0670bfa16f40ce86db058e55ea0cec06b0ab2047c0ce81b3a43a0d320cec06b0ab2046c08f82bb09b603f4b1e95b51f5616f42e1803900ce17f498886c50b26198c98d80b7069a02cc0ce800f2295067616a8141033a382c22f82b1130d06760ce8ad880d7086403595f3233d05f62c8885d09a50326af9863880d701ac10c81e101fa019caa285fd0cd605f42e185bd001637bc99181b31af218e41a186a924121544064801f04064a3a064d1091e8a440c88683f501922f020d9c5c300d616f465781e100ce03f410c85fd001637bc0be80350cd60d1c17881cd0692421c13a9197027a06cc01094e2839b14948fc81f10422158c0e68b8d17223ddc5be417d843257ca035c0350b7a03f401c868d0432))))) (q (q (q (ReplayFast.packedGroup 6 0x172c03385cc85ab51a46d8874a837f22d42b381be85570dd40d280370556190c322858328ca1182169d2350f1a04bc38392b6859b067c9bc42a196a62d1c2608b20807f28cc01bc2a102ce00d401f80370a1e468ca1242a182ce00d401f941885130e3c05e41eb8c0a1a64053899882f70c9cac1403f806a05ec0b381eb007e172c05e94030252138c57d8b0715e20cfc57341f386e22b5201fc5c1007d07ae2e18035007f00fc0bd419781de2d620c9c0ef27b5062e0338d2082cf0be40b3417b806a007c55f81e102cf0c34179801f02ce500c09485c316b22cf45918b6f1691059e0bd82f302cd05ee05e82f3003e138c5aa412b833e0d42094c4e1017900de0c580bd006e00fe17b82f3161d00de0c580bd003e2d9c0c580bd006e1ab40cb4037831602f401b829705e24aa429885590a5e00fc09581292a1212a4b1e96b109ed00fe1a3834d04aa02cc6e84037831600dc2ac817b006e019c0c582f10512120400f86e1017a0b3449a832b1e0200fc1aa4037831602f40cb86ad02ea062c05e819702f60a2422f80370a4e02f400f842908462d8c59581eb1d721b1429384810b7a32bc1cc8193223e0f2c3c9840a83d7007c0f981eb21e243642de90b0851302f400f828916320b4c01e4289817a007c29884c5097a58f459d417b831602f4041817b031602f41b2418b82ea007c25c831d28061384271837b05122d5400f818b0a620b441be82d517fa069435783730e5a50c47668b5d0ef22ca45f287a3126616043218b4a8317007c2e083ad0a4e062c5578ab71556203c55a418b803e2c8c00f85c1075a149c21d83dd10a62cd4599855f084647040d293d9164a1e0414282a10bfe1e7c5898c131e121a743b38a4b03160d821eec01f0b820eb45b78b58875b2f4c5a08b4315622cbc0d283730abe10dc420858085130dec18e84e309c2500c25c817505e62bec1d685c107ba2f4c5748aeb15ba20fc1b9872d0abe19ec21b845b0f8e2c2c3bc82890bea1e8c56089b503161d9a1eec5c105e62bec569867d0a4e10ec17983dd07c62bf40e48399032647048cd83cb0f0a0dbc3d68ad70b4a168c2ff860b0aba158c2f58b0a87c719f4179837323360e6458343dd95c22b8c970931d23810eb618e82f3071f138ca0c437b863a138ca0184b902ea170c298837b05e62bec1c786af15d90e3e17985bf071e1abc582438f8cfa149c21d81c90732064c8e083cb0f0a1eb42d285a30c16158c2b8437b863a170c271837a86fb1abc55d437b803e059c5aa431d863a0d96179801f05f22d9a18ec795063a020c03382cc863b1e5426d829709be0c741788ae506ca019ca1243658b9e2c04476861f28b50c7600f8aab05ee117a186c01f05e62d9a0cbc01f032e2d4a0f8c6c506f504c619a813082eb2f641b28a1302ea322c0f886710fae470c1868c7d006a2bd40d2925b00d62e4a186c17519160d940f886710fae470c186831d033200d49e88af4863b0c34509817519160d940f886710fae470c01a803915ea5114548872f06f90c360f8817519160d9401a8af5061a00e418e837d92d226844628c34863b05d4645800b07dd0c3601a8af5169a05d4645836503e219c43eb91c30332496ca948b9283e305d46458a13003e0bdc5a6417582ea17041c78c8882eb0d9464183ad18fa07c45a6801f081a0c3463c939918be108c1cc8c0b063a13841be8174863b0e6433c8a1306ca0c7461a41f194260eb463e8c83006a2bd40f887ab25c2500c62f43ad871e170c644438f8d5e042463c4385807203a6a1080e901f90d961c28c8b099613342628c3518f2317cb3887eb1ed246c457a81e101ae0dac1b2813f261600345484385897202f21b3c5e908150d9663e806707dd0d7e1af83670b750d2e04189b8867b203405142dd977e26a216bd5f9055d0b4e260845e859f09f41a542bf803e2b644f582f316550a5e14b86b90d6d0a5e00f82bf13610a3e047924684e717d47fd8caf1ffa18540fd954d0c71030e06b80c2847b067ca88423b95b224ac03a8a4483ab002c49641a1a692529c3b7830311ae0b5c3d0823d252d064e2939123087619e41cc84c10f0505c60c98d76828b40cc80d859b205d050e79a8f590b363d42084c4e3017903960728105803e03ba072c10901de041407d868d01ca050c3ca4105820a0e52072c1090d1a1ab4a4080e51929050e34681a727e21ab4141828510e20b3a084c0ef2a5204245de814301de007c34686ad0f2a2e5c63281a702e1050e0778105280a0e52084c2210af603bc084956d0ede10e2084c0ef003e1a3469081a71bea1f5ca6380f4820b00d43568a1d028a04fc0828c991e3e1e9c39085610d1a520400f82210af62bec0de958b29e2075c5cb80dd2956525a082c6ad143a06840a2813f003e01ac5cb8105192a3fec3d3872124b600d457d41058d5a1a340358b97143a0684a408145027e007c110857b1ffa07ec01a8afb037a38448d781d706d604bc8c18c7881eb007c34896bd0c761ffa073c0ef02a502fe19e80ac81470b7457d406f80de01c405180a51ecd026e1ab93f2811b4a84124401b804e3fa4b46400d8036011400693f709ae4bb4ab1841b011a0e9c04d869b0a6e47cc631409ba7ee0e9c344843f0cda45947fb903d0eae1882046d2ed27ee106c33694b1075a1a849e9401b811a006c26b91b1020e) (q (ReplayFast.packedGroup 6 0x172c110805b00e6013c336866f09ca063c1ce804f0d4a1934324801f2c76155c1a3827d05f2014431e418f8cd219b402784e50d4a19ac337811d0aae05940c7838b03ae187c4418d86831f19ac33485cf0c6a172c02786a50c9a1924328866d0d464c9c209840f0b760b849a88891031e20ec196405b8d4a013c35180730cd619b402d838b264e0bac10c921d077a33441138cc880b701cc02786a50d46016c1db932705de0baa1dbc66b0cd219b444182210cde0b62177c05b00e61a94351841304320edc1dc82210d4a19ac334866d1106075c17782271b1a204466442ef8d4a36e44088cd085d7362c1138db480b7361c1138db2809f013c3358669006e19bc0418a32809f013c083805b009e0e1c324865105d60d0c177405b809e041c027805b07b20f741848cd887bb1a9433586690cde487451d85cf0d8a187ca9e82d887b3013c1848d83058e336202dc04f0cd619a4337805b07b20c240908d83147649e21ecc66b0cd219bc51d808082ff19ac334866f037a05fa1d6c6a50d46305213ac3730431013e6cc83870c9a09e413a827d15ee18d40279139075202b2027c2190cd619bc0de83870cda349430785b7002200941c88081009d0e760408d82871f0ef46e743878cd60df633485ca858b046c3628800843308640848219058a17042d342c597d2086416285c306fa2fca162c03515a6277c5f381a517ce08644ef8037291a0ad43d387211646141c16241dd8b2a07721bec219017a1abc2718be085e7070c179421997ea08649b8437b99e2422c2b7931a843308645f38bf501de08645fa837b05d229b21bdc0070fae00d400f8be71bea2b4a10cc21917e90da614c8ee281e7132c079436588de13921a9c6770ce6545c716893108fe2c7218ec6ad0fae2bec4718b9685b3020c4d2427b847e0822138c52902c109ae57d925b172d09763af839c83d7035c0f54211977a348455c821122ae19d4356895c8423007c4d641ffa3aa40ac09d889283d71ab4051418185b2259200ac01727660052070c27b2d51030646284e48057496c7bd402384f2480c8cf80230056097447680c10b22038441e924503d503860608591016e06742de860503fe1014a4f92c91ace4782060c8ed0c0a09e401185bd018209740ce802b0fe6019c335826b01c2047c08c86c5016e1acc20581b70d5209c429140e191da038401185bd04ba0674033802b030210749648e6b0c55060627b811725921cac41b924f1f7905f636280b681c3170c10840c184ba0814b6d402380ce00ac13c8605282e092c36285bd0b8606742c8802328ce45c4a4f8dad141a060406040238c0a09e49ae863900461bc496440a7ac2e2d9a011c02b0c0a09e4335824b014e18e43548401033a008c09e94170fe64b240be82631149008e3028279049618e4033802b282e16440ce85c30d8a008c1bf92c904c60d0414d833128ae0f64060402ba7ca1814335869b0d524b2435a8c4704f21fcc0159417278623b437381b7035e162c2de949f200e03846d6834107ca42da015c8ed0612467c302803527ca23d4033831506a616f405b802b0d8a1984223844f0b26042c18e4353a33e1fcc0db81af200e16f4015d2c9253e1814335869b0d6a311c13c802b0a1a08142f495a6805700ac0708340868b0d141a943618db648640c143558702031a1a8c4f7023a204a17fcd2122ae2ae20e1d529060e070a123d1c324c2035c2908733038a491c1ff82ff048d070e1b086030ace070c00f80070fae470c1b2925b0332164c1b583550e5e16f41a8877506d21aac5448a8086d3067cac8436583860d541b0872f0b7a180c1a88567000e1f5c3ba83650332164c1b5837b033e0da44e8437b94ae29521b4c3610c06159c1b281990b260dac0e183510cd6001c3eb8775033e1d044e043658b7a0d445ef80070fae470c00f81c30eea0d541b0872f0b7a0a9c32286030cd61a3422d836b2d8e2ae429080070fae470c00f82af01ae0a7c19f43618386001c3eb91c3003e0d8401c819924b616f4b0543618386007c00387d7238600e40cc925b06aa0d443ba868d00161aac5c28b8b23022fca1aac35103860a7c00387d70eea470c00f83550072066492d89f906c20a9c157864506ca1aac49e80672c410d964d0845b06de24e21b0cb79134224ea1aac35103861a341aa8361282a12fc0cf814f14c50d860e1835106aa16f41b083650d5627ec0cf8a81029f14640a743658d1a16f41b0835125e90d86301856706aa06642c9838706d616f42be81c3000e1f5c3ba801f1342159c335845b22fe10cc4ad87f90d36419a1aac35103860a7c00f80070fae470c92d85bd055e1aac49e4351838616f42b380fd003e001c3eb91c30332496c69e41c3806a348401a80f580ce509a079c4cd015d001e34680072902001c355801f2c7a037c54780f30d21001e174835101ea136c07a835100ce0c248f996250dc2075c00380410e2647240c481c286a303d4356868d11be0ba454c80e5048a0d4425c94c7061200d43b4826e86a31a34356801f05d22a6407282450d2219cca9740f58d5a007c07a8c650cea0da434840f585d2007c1a883070d2219d454680f5006a2bc207ac1a701e90d460338c6b0cea1a442628be6867f46340af92570c4d0cae3019472863b5ac4a0f430d96d22e5a17cc56f10350bdeaff831685e7) (ReplayFast.packedGroup 6 0x3fe484341af802e16f42fe827d2af5065e32c816a832700bc288908703fd05ae09e95ae81cf008c00b408f806a078200bc1e5011e03bc10c801701e61ea45e64017811e00d407781b7035e05ac0cb867705ea064c00b923305ea15fc58a408f81ce06bcb6a81af036e03bc0f28035011e2f342bf851902ea03bc0c985ff28d21494980875d07964ba462441e5835e58d407341b7805e06bc2908577011e00d40de81930bfe1aa42c48081198d06be047818f806a0b62047c0ef0d1a063c122407d805e146c953860700fa0a3c381808f25de5a7c92b81c12ba5063e0c780ef27b600bc9538ca30a363dbc13c86010e821894a8d92c902ea087c1388bdd05aa4b6c2648c18831f00bc0b580ef043206bc5ac8ca305ea4f6c13c86010e8205d40db81d71832566c0cc83cd031e48240348ce123c61b6a0dbc02f0c021d040ba897700fa498c5ce91fb025e59346a7811f23e506be017816b01de086426194ad0a3201e40cc818f96b225dc6248c1905ea132cb17416b806a03bc581414d817a0accb0a91d88233180440b40ff86e20862065c34d06920c0c8f0820c819300bc8ce4083884a086203ec02f0195019679595770ad210fc28e847d2229017e2b48309059e438c64b405b836e06bc3029209118e0192027c3752ca61182021c02300f900be021802f0d4618e46cc4043809e00bc351805b00861b14127405bad66013a021c04f0d8a013c02d81190226047c10c805f0d4a19a433681650086020c0648d6119fe36340a689e90595032602f866b0cd219bc30f4083805e344468a82290001010e10c804f0cd61924334866d0cde193c54d8a830c520dcc68f8d1b097a010c3f384b31515017e02f82190106016c027802f0cd619a408f8dc70b961b14b5985950b6234246c6821d1b51020e26282ca80bf016c02786a50cda086408f81191a3e156c079405b805e0d32027c04f04320f1c02782191b3200bc351863907760f04671934519bd013e10c804f19d20324671805b076a337a02dc04f19d2020c335866d05c2016c65f84990216045c07f405b80be013e041802f0cd619b4027841b016603246e38de10716539c1ab8d3307e234243af805b09463632064c0831b3200bc3518495074218e2059c3c30431013e10c804f07860864335866d0716063a027c219009e0f0c0c78218809f0bac6f5866d010619a402784e5093234dc0b48d6e809f00bc6e0866d0cd608646b780b31bce0d64b5381d30ebe341c68e8de5029a07bc02740b3810635bc29e8d99005e1a8c31c866b0cda0b8435287fd07e218b41e5842f23a61dac1a7875902d60f3c1e88dd709ce17446d880c913aa04f424c8d5502de34da02dc5b700b5020e059808303ca12040f48cbf19d2088466c8777022232ea110c1e9010632fc059811719d107a610c802f1b321a8c31c808303ca07a424080b30c92193c1de83c304424d1411784ad1a3a045c3bb838e8443378424e818e83d320cc10c9345078634d20f2c0b31b3200bc35186390d4a19a433683a103d2079467441e984321a94334866d1aea07962ab84e4831f377c1de8cde81ff007c66c408381fe366401786a30c7219ac3348083106605fe2d785ca8107366401786a30c7219ac337817f037a11e4130822129aa020c0bb86690cde0a5c059802f1b3218b4335866d19da37246f68dab077a07a4252960d140628244f7859d0a81020e0178d990d4618e4337866b02fe11e4a6a81bd04420984059862d0cd219b40bb8ced1b9237b46d583bd03d21294b0680830b3207941bb89fc810719ac336866f010619d434887d70f3e27fc7688a2482ff366401786a30c7219ac337817f031e016c2d89397076609240408d8f0912362a0c7c66b031e0df20f2c66b1449063e01786a30c7219ac30a8219144a19a4336818f13fa2544516418f8cda27fc9288a2e82ff366401786a30c720e1c2d8805b141502ce35286490cd219b432784b90aa602cc07f84b1282902ce35284b90aa601dc65f817f016632ea0bfc6690cda0b2c2409414816700bc087834c80ef0f1c10c405f82d2331202dc05b00be33240f48d7a80bf07bc189405b805e33546c081e51b2d013e0178dc10f9e341a017c02f0cd619a467b402f8cd619a42e5802f009e19ac32486690d4619bc2e78279037a017c62582270cd619bc0de80b3243a1b141d6805a80bf19ac33485cf04f219bc02f80b3075a183c00f82d9061205fa02fc66b0cde06f4113802f809e00bc67886a50cd619a433686a30cde173c2e5827927c606f402f93270716016e02d80812d85016e02d8219009e19ac334866d14de29dc5398a7524a229c2017c05b0432013c33586690cda19bc175936b078e0e2c6f583f10b9e139431682790a7a06f46c5818f005e01da175c3bd0431016e335866f044206f402d822104321a9433586690cda0bac059921d0d8a0eb468288830782075c4088d0885d7088402d818f0cd619bc113c0811991063e10c804f0d4a19ac33686a300be0ef41e18d071a0a4c9c1c5405f8cd619a42e786350b960864335864d0c9219a4336866f077a0f0c1e3805f26d6362c2dd80490c3e0e4404180251b9e0d0c3cc839680bf02c402786a50cd219b43518cf129ce10246f080951f0a1394009820680b7016c110804f0d4a19ac334866d0cde156ca0a805f1b19016e33586690b9e))) (q (ReplayFast.packedGroup 6 0x1e7c7848ba6870f0dac7df89c886fb03bc00387d70eea08640ba87d317110dde07780070fae0d8c1bb8199184d0dde34c80790af61a341bb80b704b610046ea43778d320dc603c833f01390d8e01a83630d3201e419f8d2086c703bc00387dd00f2181c58587af284d0bbe4968ac72bde2bc2072c2ef02e901e607780070fae470c00f857b00f201ac52f80e50102496c52340e586c60dc403c8aa30bea03bc00387d70f3e15ecab6876f03321bac30a933d153d01e601a80e501de0dc400f80070fae37d41b187050f3e15ec0de8081134a2c2c03c933d0b0a2c1c1b5953d2a3a3ff21b8c0ef000e1f5c3cf857b1e120664ab6808086c70d8c745436f8a0a05d21b1c0ef003e001c3eb8df501ca1dd43cf86ab161a55b47bf8a310332035c78f8cb31012308c3fa804f18b10d66469817486af19d427e427b81e60862120c36f043108fe1ea823f0d8a1a8434f86990d3a574c92b8160847f1a8432f9337048208fc655816084830f5435092032b66162203ec51b234e46b41ac807d06ae24644418037002e0824901827b048207821abc359235a01f41c58035234e0d5c2e74359843246b428d86050b8a1cbc9f281d50f76022436283590b3e0e348a08ed309b6081a1acc01f061201321abc2710df21b1466d435386a600dc65386e109720a3c311435385e2007c99a41b98e3e1dec0dc821886a312f410c425b8bfe065a03ec25b00f90d3e0119480867f181c28c81968677001c0744333a1f243d42759026865f069c15742239cca088c744432d9c8a13ac75440c3a4b649840cc80c2805f00bc19f41bf805e06fa046c02f011900ce0178032865300bc1d24313805e1f7a17fc02f262d0bf601788b885f300bc8b542f5805e1d02177c02f2d310b2e017889a835b00bc0d642b9805e37e2159c02f0af10a76017918c851f00bc7dd4271805e1892137c02f1b6d09860179112849f00bcb6c4249805e484a123c02f1d6508be0179262845300bc4104227805e4b52110c02f2d29087e017963e843b00bcac04213805e4b8a108c02f2d110836017870283ef00bca8d41ef805e550a0f4c02f230d0796017902283c300bca7741d9805e22720eac02f210d06de0178362835f00bc8b24197805e1aa20c9c02f0ccd06360178ec8831300bc8c6815483030e0cb6b8219230a33c41a8417781ce39c2074c017007205dc074801702ee039c0478035043200e429086030d1a1aaca129481290a513c0f185a1231644dc42884cb1756197c37a8691048e1f5a0bbc0170072039c04780350d1a05dc1378fdd246212e406b95010d221f5c8e186ab284a1fbc5b2417781ce023c01a816b843205563468acb0d91039e0478035002e1a3410c806701ce002c079c68d0d5a1e540fb8394816b144c0ba4043802e16f401a80431d8a1a34073800b0332086403380f3011e0d4c34887d723861ab457d93d103ee24ba021c219002e019c07380f3011e16f4346800b006a0d4c34887d70eea0dac05a80170eca010a05ac17507fa525a021c01701ce00d401c8043005e005c01c8f2b0d1a039c00585fd00ce00d401180b50a46421c2f340b5802e16f401c803501ce008c8ea89910d1a019c05a84e502d600bc34680170b7a039c345806709ca00e401a802323aa264400594b71eaa066479586990432186427b804125c649fc3328dad02aa07644528333042105ae10c82f724fe010427b40b5805e005c2de8039006a039c01191d513221a3400594b70d32019c0478219088e02d4971816b095a3824409416b805e3cac0b592f309ea20820b5c63520e502d600b85bd007200d401191d51322086405a927f008205ac24f8497027905ae93f80410b7a47544c8811389ee086205ac02f002e36b410c806701ce03cc047868d001600d42de83530d221f5c8e180390ad2008c8ea8991296e02d47aa81990bfa05dc27b816b022612d427a9351210e076401581d482ef005c2de8039006a008c8ea89910432127c24b813d023e05ae00b83e12bfd04f6395817705cd039e00b85fd006a1a3410c80e7001616f409e856901fa47542c8899102d606049d1955f24fe062409c94591086135c3454181805e52dc2c891d50ad23cac2de85fd00ce3c4409c85e724fe084c02084f709ae421c345853508ca0b9c194818d030105ae00b813d0b7a039c01a856901fa47544c8859103325404346800b0bfa019c04782190a3a06a45fc96d70d1605ac67d8835097210cc34887d723861e3c0c9928108220f2c0cb86ad15f64f44497419782ea13cc09688e08327019c29a81751b5a0f2c1738cc1118206040a384f282d700bc81591d51e561a64889846909ed04f600b80e70d1a002c0d7813d0a3a0064054832a827b005c34680e7001617f4033808f006a086401c801d23aa16440c98175027a12e4266830715f64c0c31080d7030e06245138b97039625c209ec01701ce00e409e82b922ee0d2209ec0170bfa00d4047806701ce1a3400585bd2a0200e40cc819305fe40ac09e832f067600d4047801700ce039c346800b0b7a540401c81990bfa064c17f93ff0b22475400e81af0db6162c1978d4d1fde4e8c0b582fd0c6a08640cb88130842135c213419789ae0eba0b5c02f002e1a34073800b006a00e481585fd032606bc36d94b70b7a40149ff957d0b22475400e819702d619940c4829d2226) (q (ReplayFast.packedGroup 6 0xd410c8067011e03ca00bc035011e0054581857f01020aba004c0390012005a022c51903a90026004828b0072030c16c80c300b600bc34c85fb01263ff430a8271008a075a061c039002a00bc0048293052a030c9ed40cb8322037440c40c38e6a3ff430a8d770e95011611a8638801300e4b278009008a00bc343952910e9024e01c964e801300bc34c805b067e00240228039002a030c5e64009806a00bc2b786870126030c00440938d32064c7d681cf012656c2061c05b098600ba004c02f008a15bc3438699032610cc00380090fad024e0e7820f044d002601c80150eea470c2ca802f0ba201ac0478c4918322e746358b0308ba116c14281a30cea036492d836d0f92066c2b28008808b011402dc03902090116017804500b615bc3438699225e064a02dc02f008a15bc34c88b30d5a00bc2fc80390d3200546488805000e1f5c8e1808f002a0204581925b055e2e740fb857e808b00e400a868d048a00bc2b781e50d3207bc3438193008a17ec53c88d900fa00e4017801503ae4dd49ed93e3040a56c2022c03505b200e6017856f0d323cac2fb8035008a070cabb8a95012600e406188b303de07946e684d30272385493f804100b5030e02281c3005e2a5479580350b7a19940618feb074e136cb3d40c3843200bc2fb8699011e4f1c0c44093805e024c54a405b89b6044a022c5bd0d1a520410c8177005e17dc01a85bd0d32023c0c4402f811e030c065805b01d600d41c28199005e001c3eb91c301d20112075c0c32a5200bc065868d069e03ac02d80ef0186001c3eb91c3005e032c04780f503d6049a07ac05b019605e40ff40ef81d203ac01780c3000e1f5c8e180cb011e03bc01c8199008903be01781750186001c3eb878f2386016c065808f00322314a8680d70332028c15782ee81d71fd402d40e9aa52030e01780e70139016e017868d290200d4065802f011e067413d40458d5a09aa017c035008a032c075942101de037c10c8045019603ac061805b0a32180c03380e9226e0a74017822523aa49fc3d484db0aaa16846678ce52a2a0cdc2658ce10bae3152077c0eb00b6011428c80cb0c060c1c07780e9053a0754017822503764cd46729257258503be34682f3019503ae02280cb0d1a055411682f302ed016e022814f0195011606580450a1e1a6c2e280350196019c346942500b6001c3eb91c3008a032c01c819900ce023c92d87a9060e03ac0778d3c81d7016c02280cb0072019c07581df03fe49fc9a4405b8196019c01a9605008a143c065869b0b8a00e40cc806700d6023c02d80f50f520c1c24586910fae1c148e194b5126e294c0958b6481eb011428780cb0d36171401c819900ce023c07787a9060e122c8ab8d3c80b703d40654045819600e4080804500b601f40aac0350196019c047816a808b032c01a81750072066403380070fae1ec402281c32c0a05545868b0b1c9a2c1a0aac175000e1f5c3c791c3011e496c3558cb32cda2eaca51912a808b032c01c81010332032c02280070fae470c01a8067011e1a3403e86ab284a5214b7089848203032c033868d0202063c502410182aa146c06580392b661bdc0d0858f03aa065c034810123c202520d0c51b10221b820c7c06b0196019c01c80070fae470c3828199011e1a3435588f92a522eacac5956b161a099416f4155819600e40cc80670d1a055400387d70d56581474588f90e0a261403a823103f607f49a48baa82ab032c033808f043200d40bb81548187030c0bb41798882233c30183830a22023c5fc8180827f58d408240cb819600544bb81791892005410c8035027e2c0a0bcd63d020904fe047847e8197005406593da81f708fc10640cb802a04fc5ce8179002e04fc082808f002a01f407d8209134a53a418187f501960fb4b5c8c19182e382a07dc10500fa05e40ba8017000e1f5c3c787750a3601ac8f99469097214948d580070fae470c0478015153a3124ac580fb160505e6082869b045e09c40c7413f820a032428d81d9002e023c10481a1134904163468015048901ae356806a81df145409b8da11a99030e346822d05e501ae00a8a1d144a019cac84015820a03bc00a820900d6001c3eb879f033203fc2c2406b8d5601aa03ccf1102e901ae03580c300f204fc0bc823f25f105e600a8c22827f005406187f516fe005456d8015027e075c25080068187030c077411980fa5202061c219000e1f5c8e18015006a08240cc806b2bae07cc92d9686802b01e41b1829f04320ddc061869d02f20a8c1178015023203ca151c0c30d3a0dc20bcc0792dbe030e061851300f2181c34d819681870ddc1b180ef000e1f5c3c7873323861f5403c81750546030c1be83570ac2260c097919102f2497a1bec2a306fa0d8c07780070fae470c03c800d24b60694505437d81de001c3eb91c306c60a8c92d81a50eea08640ba87d313fd0a8e1b180ef000e1f5c1c380d711de069403c837d001a270c1c7838701ae03bc1be8363000e1f5c3cf8fbf06d6158447782a3220e1ab426f8b96871f0d8c07780070fae0e1c06b88ef034a0ddc4e4438781de001c3eb836306ee1e7c1c781a5070e0d8c1c781a506fa0ddc41a89c90ac20d8c0d280ef00f200344e182a38cba10cc1b1829f01de001c3eb91c30faa01e433a86bb05461ab419f80a2871f03bc00387d706ee) (ReplayFast.packedGroup 6 0x330c0a391b901b1001628d855701ae491c00280b10692028404f86e10a36057c26d92031d95001606b80050dc2146c0af92472c7a004c8d3812d00fa146c362803300b20d0c26d9203253e01f47b78db105ee00d429280490516062400a802b005e13bc3c8966f0c45012602d80351fde00540158131041e188a019c69924b254d419b8ccf19c2175c02d4013a34e001406b851b02be491c370807d069209fca7292d904ae50e4132834705e2136c187879900260b2c13d80330caa17cc02480150056067c311404980b6005401581d1026100ce03e827f04ae094ca728329006616ec2e64033853a00cc0e285ce806701f424985870c11004e1658136800b146c114806700fa035c923815f1f5601341a6834900d208bc0198f6f2c7a1b8425c80d1012a004400980492b6601fc00295371b6246a402d8205051e0a8413982910342081c0408eaf05d6427a04ac0d7248e01f428d815f1f5601341a48069045e025405080e10972019c1478137040a136416540e181ae491c03e851b02be3eac026834d069201a4117809506124782068cfab01ae146c0af804d069a045c923807d069201a4117822900ce3dbcb1e8021001e03440998135012a02848f082cb06163dfc15981bf01020382034c0670d3e473c92c9535109e51bc4818638809b146c0af8f6f1faa105c181869d239e01a4007834317ba007c02643038a36057c37084b91ede3f54145827d00ce01f4923822f012a003c150828f09c6081202cc34d032e02c41218058831f08140d2818f010104160828527024d0bd603384b682770a5405a87c502ea008409d42f38482525a177cadb00ce03fc10242e9840a02744d5808103f908661da821885cf0eec10c42df8772086216ec3c504310b66214821885ab0e6410c42cd898e0862165c4e70a750b262738450857f139c29b42a389ce0fb2150c4e723950506273814082eb142c0ba429587be05d2149c3e502e90a361ed8174851714b40ba427b8a0205d2139c52b02e904de09b817484e311340ba426b889e05d2131c51502e9097628881748497143c0ba4245888e05d211dc69b02e908d600f826a845b007c1a54227806e176a112c0370e01083e01b82cc807b007c01e420d806e0e4a0fcc037062107ce01b94e083e300dc0fc41d98a3a0caa0e0c03729b1066e29c88590a6d059e0b38f6c831f015ca12417f95b607cc3f7407b81b2531c03d417da0b61a54836413da7265622079c285050603ca070c2190716063c7e18169207502b6a4d95bf0b061df43218548811b108c10c408782aa04e400a82ab0201015e13c87f300ae023419f92c923fe021c16a408da592008c09181a100ae01f430082f5006a09e431c8263069a0234a0b824b008e070481e83c92485023613c86010c72182c011820503f63524559805a80af09e4046834d0c020d240118123047e08341c58039043218e494a817f00ae172c08b85af0279023601c8123006a008c10282790c0202b40d0838b19b6065c291863902fe182c2e584e50c2a16b4223805b29da0232056c0ad024600d413c80230c020974012801308f24a443b080e11f6618e40ec8bb6815b00e410c8023040a02b41b98123292d00e601a80230c0200e40be40ad80461fcc13c86010336021c31c85cb0c3a186c056419b8c02336c0cb8513006a09e4011824b016e11e431c840b06ce46ca0bfc63902fe044a091c2e902465aec964827923fe1b141ea412391ea09e40118601259218e413185cb0b5e048c0ec83408247493c01a81f10a3a0864107819b05ce11bc23a96410216048a107c43f09ae51aa09ac13502e9001e00396a08413001c1a94205800e329a101c0072b2d07fe003823a807f001c01f41fd800e09ca0f9c007057d07be0038bb4836b001c0da41eb800e0b720f2c0070541077e00383d683af001c1014173800e05ca01ec0070079073e003862880db001c03641c3800e32ba0d4c00718d1068e00388888343001c441419b800e0a320c7c00711b5062e00395868313001c51c4179800e454a0bbc007122105ae0038b3a82ab001c5194153800e2a0a09fc007196d04e60038c248263001c5d64127800e31d2082c007193d04060038c5a81fb001c5be40f5800e2972079c007162d03be0038b8681d7001c52840e9800e24fa073c0071399036600389868187001c4f5409d800e2912049c0071371023e00389348117001c4fe406ba61e022a032c0072142513c653405b800e32d2017c00716cd00ae0038aa8802b001c58740098a320b2a003c6ab0012001c0178699002a32942fa829d02a50026003802f0d1a2494005809c800f00ac00380090d1a008c2e640398d8a0b1c020928a800f005401a8039000e2c0a01cc0350d56001c0c58b0c802f019c3ca4007807200d400381bd06761f5c8e180168087257c06e8c28807300d400381bd027e075a015c68d0012172a003c00911e6019c01c806b0056067c0178035011e010c18e8006807354a407380092a5201ac015819f0d56023c5b28cad27a20a0c0e4871d0e320b2437d813080573a2c01c81d7033200d402d80e7011e001ca9487d7238600aa02dc0670072075c0cc8035011e05dc0039529063900e601785690bee023c745806701ce001ca9487d70632470c3c7803901fa14741c180652b4206a4a389513079613b40ba40399d16)))) (q (q (ReplayFast.packedGroup 6 0x4ea03dc0a501b6191a03bc33301660fa202ac3e905d6440481484eb21f901360268e9705d643ca026c21901663a62024c04d1f3d011602b85cc804702d41244007800e015405286470d4e3712003c00700f6008c2ff80448047001c03d8067040a08ac03b829f001a0014011809d165a2ffc0bf84370e3a1c5c3d194bb0092070a04ec00500ce0814006809d02a60aac4cb409d800a081400681a7013a0a0c0b583750159027610281a7000a0034080804f86ea0ab4a4d871f0ef6013a03dc00d292e027403b800d0456029c14196c1096e0adc0cf82f300f5027603b800d0d3a08ac00380a704b602d404e803d292a026e166803f23b900f614f8971015e00f421b87ef23ba39f438e86fb0135027614f8012813709d453282cd04060b74102819f03e216f40eb4007800e04fa04ac0b5052a1022003d52900ee1a74003802b012a00dc41240958c5a00bc01494810fde1c74384809b00b620943f7871d0f4618b43939451012a0714102409b8c5a5204004808f827204ac412400780ee003400286af000d004e009810080ef00d434e800d013a24b457394250f2a019c002822f00462b6c17795bf0ef21e8c384876323ca0f34174805a809316f4102808104ea1612011c24b0091003603b8023001a1fd40de400d81be026c3fa8023040a58f4047809b0fea008c02b963d040a003406382f101a203dca5580c501d2016a063d63d0136015c26b87f50046081400680c701fa034484d80f705ce5b5c2ff9097243a229a07ed63d01f9031eb1e84d7018e03f601b809b096d031e063909a81ef026c15b40d1811a03445aa40e98136008c2e580570bea0c5c46a861502e218e2068c0ff011a2bec1cf8a98818b1e5407988fa811f1e54a4081a700ff015cb6040778046026c09185ce807703440474023813600ec0628035001a00ec3f585fd0b7a58a426b8023013601fc2c896c1014e12dc0e181c90f2a067ca22871d0df607c403b908080ff32c401dc03b00fe1644a5c403b807603a426b807f0bfa10fc1aa85bd0b42572201dc09b09ae01fc01d40e980fe03a4a5c858d03a9037e04d89f0818f01dc731407f801a10fc353847508e201fc06f825f018e198c2b680f7063643ba07bd29d0c41037e28f825d01ee03bc06f851d0a2e026c01181a281ef01fc074c10f001a4cd203fc00d013611c4a7f80e90a3a097428b843f0b9a1a148b984b113260ea4100807e81d311d4353859304ba147c01180e901be03be010965522f503a623a86a70b26147c28e80230332097428b80d701be06c43ca96c1056e4b4c04980750e3e1b7c0a8812f0261037e07b955e81270abc15680370506024a062c7eb2901026e26a80bc80ff0afc12e819a801b4bb49fb841b01be0034a5c82bf04b9003626b807f01be4bb49fb841b236208acaaa8309020e54341c48381024a0034a9b84750335003603f80350d12003421f86990de606bc0dd407f806a352c00681bd00fe026c12e851f0d1210fc1159601028248ac25880c508de32c203fc09b0a3a003428f807f1c065a2c658407f8136147c28b92d30136145c074820500fe069c3ca40e9801a5b0203fc09b0a3a003412e80e9294e007c03f8a1681d3007c0978309201d026e461822b04d20034a5c84d727ee0dac04d91f30f2a5b04102801f034e384409840e18642016a06cc27106dd032600281cb01b1029602885f700a901c607480dd01dd01ae3118037033e0abca4295250e2d015602a869d053a520202ac00b00a301ac02882050266029403880db2a52191c02a85f501fa045c082802f050603241e593e303860ad425b40c9a2f21e4425b871b038102960288a410f2901c606d80510c8e54a42e594810d0a15bc2fa80c91ffa4f8c30a80fd2c760d7c78580a5227101aea408051a55201ac038851b045254a42e3856f01c2196414c83971f56014416540e181b607dc032806b0a3608a42e3856f00e203847d5851b04520b2c810841f29ca4abc2f94147804e08543e185f1026b106478540e18a361a740cb8fab253a0cc434e80db00d601c41b485e30a36057c6e58ef70ab602841658d47092e064a038c51b026e03f4070836900e24a7419885e502ea09ac20387a480e304dc1b4851b01c2199414d817500e2372c013406b840a036c035406581b617e4032413381b62814099851b0d3a0a7406d85fd045201ac102413381b65b0208bc1f7292d01be34e829d285601bc32340fd8d3a03ae131819681c309c4149817481b701f402b948081b308ec1258196814b028405281aa81a303ac03a8b2c816303cc1544095940a01d409c407f81ea01d407e406984ea0652026ce1b05be3e82009c01501ba0362002d63d0212001402680dd00265212026c0350212004ca124005800a04240098028809309cc2aa4013ac7a001401a8109006600dc29e862d00ce015c1028081039e06f400991f3071606848518585212a1e9c184870b0e4206d4a5a892d15ce07fc06d82331e4608c4b5186c503f6088a019c1eb02ed004e26d84b9006a019c0848057037a0014b1e81cf010208140098037045e0e2c0d0909500660c240da4033873e161457392ff15e1004e0198013000a47ec32980d72372343c0144033806a019c009800523f6194cb1e80d72372015c1028d0f039e1a6402d869d01d2058c49640138d8a00148fd8c7f0ca6) (q (ReplayFast.packedGroup 6 0x4c11d825d032d004e00a80090b96000400980172cc2060a00bc013000200342e5800900ce190408285fd002a0d541d78fdd033a070c70184b7006e005c18481c300020034b1480291eae3cd40e481e480530004006817300760b541df4013800200342e5800900ce190408285fd002a0d541d78fdd033a070c0098e0306ca12dc01b8017023e339c0cb4017800200348808f4305aa05ca009c0010b96002403385fd002a0d547ee819d1d8a0a8c6f78012802b001c00485cb000217f403381c3001a06648ea801d205616442c583af00f2005c34c8015295654a40ea81470d16010408987950002003408280d5097211940c98281007e0a9c38b877f024e0b54a874015802e000400685cb0012019c2c880790c82041400391d5075e162c8158199033a17f40a095a10796006428e88cf17f210cc33284ed0f221c6c00a80291c7618640ec8047012200ac00f8309009900ae45280f329ae0b3a014c5cb001217f42c581850002003400391d5075e164400e8199033a070c940818706ce35dc6818143028a017c01580f3012607040a5817680430004006810509da1e4438d80f3038212da00cc1351e16493403040178002172c00480670b2201e400391d5033a006415194b70027016c000800d0c8204140198251056d00460ea80ef04b900264f88000800f1fd4000c035000e508c0004007800e0c040004007800e05e4002801102720714004820500b6158411381548023020c0004007800e00dc4128000800f0004003829f0c5a004408094810052004c50295d50e3a1c24047851901a6049c2aa8525180e09ca008c0010c5a5214003829f000218b4a4080292baa188c38e87a3002200240a7805b040a063c7844011800218b4a408007053e004c0148087040a18140644007800218b408c829f000218b4a408825140a001428d8037033e099c157871d0e1208f4119807302c20784003818b0bee00240438204800f04b4000862d290200140528065026e016c03581388003001c010800100f6005c18480f3027e015cb6084b7033e070438e87170f461c2491a801100b6002c0fe8204802301ec079813103f2043417640018042005c01a813f00ae000406b8309023a3d5400396c1292e004425b968b056e00cc0cf8f051e520aac2a682052b6a16f40ed81d71e35001e01a80210f29000601a80211f3200040038011806a04fc02b801705e200843ca85ff002202d40ea80b10e3e1dec38b9235292e5b0425b803d08c60dac13a8205012a16f402d81c302620c84017816f041900f601094c6802304fc01a80210f2a525c02b80a7013600f2003c309002d0006003804f006a04fc02b8021002e0bc43ca80330022000451b91a1296e0d2419a833903be029c15d81c700a612da003c03500423e6409f8057000e0046010813f00ae5b04a4b82b70066000470191a10132025ca5b8011013e085c120849a809f008401a8f9880675b049698075056d008609f8067006601440104033827e019c01a8057002e06f404080050042146c019825b23e604746894033804204fc28d822900ce00d402b8017037a020400282f10066344c923815f053a28dc096806d0c6e3eac1a48053122a08442da81ac8067008400b811d0dc1008609f8067006a015c00b81bd0102001401085ff0a3200cc6898196806704748f94021827e019c01a8057002e06f40408205000a0bc40d0838b1f1e5a2c79181ef03fe0a1c0d44017806a04fc02b8021037a00cc09f8057002e001c06f80672a52029c0ee85bd038500ce0108035027e015c0278f5500ce005c0cc80330e2e5b04a4b84b71df24b4c01b80692b42022c5cb80db052a22a418282b6811704fc033803500ae013c00b8021033200cc25b8f55292e3be401b80690b7a17f42b481850386079c68b92d32d821c5c8ea80ad024e04c4017868901b6041c1728ea7043a084c04e8cb91b9a0122034c26d03163e5a027c021006a04fc02b800b0379005e09f8035002e04fc01a802100ae06f2010c03500d21e54034804f027e015c010819f2d8100860278037027e361404580210a42096a010c13f011617fc034804f006e00d402b949725a63be47c680211e4202a481c81492656403a054c00703aa02d408286412139008665480a9299a5adc935821b004234fa045c069009e00dc01a813f00ae022cb609497056e4b4c77c807516d9022e09f819d027e01a415b949700f6013c01b8057040a0aac1ba80d7069a425413e870d027901a6045804f00d200d400a4069806a04fc033818f00ce081400280688117013c01a813f00ce063c01b800500ae08145738153065e1c743d1808b1e3e016a045c067040a015c0a98005006e0cbc38e87a30e1207f2027c13f009e0bd425b813f00ae00d4040820501be001c073808b1356001413a8c0e809f037c0458035027e015c25c80c3096e001402740c380ce080a027c9ab000e039c14282050102013c06191f3096d037e01a89ab027e015c0458a0b096e019c002808101c20d4406f40e180ce015c4cb851b069a0144104822904ca039c0e8805a81bf10d44d5817708ba2d2c3be82830e4208b415740dba46a10dc09782d301c1034e00281b924c102762b4809c818f034c16440ad85ae57f407a819f01cd01c622e900d014500ce038801f006e00cc0494071a4b601c4157409d848a) (ReplayFast.packedGroup 6 0xb1c05e804d001e0444ac1815d0a0e4d5a007c00f01660bea007ce4f02d238ba005c0010056002400a8025069a08fc1a380172806003c121823701120164072815902b6048406683310026002c0819334801700040668017017a042c00f804d001600a2009d17d071a0d741ad826f0215003e000940300560054012834d04ee296c11f8347006a005c05e800f005e035c0718013003608e46a980e502ae009c1c595211aba0e3498f95d325e61a4c6d8821f003e0152013c001069a009411c80e50056002400a807d047e0d1c12a8017017a018c01b804d00520e84678869300164924332824e8037002400a802500fa0d1c19a801d049a59fc031812d006e4bec186401380020d1c012802b005e038ca018009002a01f411f80170026093402e967f071604dc1928063006e013400585c8802700040128611002e141c05e8347005600bc08880e3001e500c00a807d14b60d3411f82390d7a4a7c10580e50036190434981e905720bfc0138012805f05940ae812102f60b0a015c001069a009413b8347017a046c362914b00560594a178327058500961a3834d04aa00248e88001002e0054018838b069a0024a72834729f2007401a9403021214e4012801f009a00cc67889191c160e6c017854501e24262012c00100120d1c1a6801529f2003c084940329ca095413f80310076005c1c58f9b23c6478442f86470f6600941d0804d007b00dc0314025800219fc012824719e20c8c2f94025800219fc95582212c763de43328331004a031c09b403b80121722018c009068e0d34a7c803100020d340048015068e095413f85bf29ca34cc01d801722fa3e6c084800f20be4c7c99a86470f7e07b201dc001002a005c8be952124ce002400f85072b123b5c9d4829d01ca500caa382a100a900c600085bf069a0024a728031003e0134a0183b080633b1400081090c8e4cd2017ce9f02da393a014c04d00523d9403b400f8002003ca0180ed02425624283810a804f009c19682eb1fca05bc81640278166086475884eb1c8d00560008347069a095407d8be5021203e40c6857728061484004803529ca09fc7cd8fd70fee02140718313054206f400a85c90a72110c013828d01b100560008109031a4cd2004c00100121484ab9814d002900a69a9804c801300240009403069a18dc0148037141500a600088ed280604242e180e5006a06f400b838b0c8200cc48c80ab0a8a02bc9e78c90801323b400080350b8606f42408017071604241a6827d0c6e00a434e806f0c8e03ac1bd8641005e00dc48c80310012004a018c001003a02f408d81151ebe0a9469d402f8002042432080bd097200d40268033022a08647ed816902f900a6000834d0c6e465408480350b8606f405e86930902005c1c585c1266a007c0a68d5301d61904014803127ce0a84015804d00660bf448c80cd005d00ce0de909520b2115487c4031803e0b6c1f582fd009900be2408641003e4f9c150802b02420134018815b19e2149c7058c1080571b14a9f40298002007c1a6827d232a170405e83b1017e013408d939e803b000401a810915f638840008035003a04240fa401d8002007401a8029029a55cc58640298002007418a834d04ca04240c680fb006a2f945858521002a55cc0f18aff148628c439e8ac2802b000418a869f002900860848000803b000400e803517c6008200ec001006a00a413a80bd097200ac00e8ba11e322c2c11d843712f100760008275003a02f425c803515e245fc3bc87a3148e09d444789aa8057000401a810915f60c540148275003a02d4320802f005653f487c402f800200a405e84b904ea02d41fe87730f1a1de43d18021003a0424320803515f60c542e0857b002e1a3c1fd84050f2602dc4da852724de04b40158055213a0b1440c402b806a00dc4d54029802e2672010c001006a0a2200ed403000100662e18736802f04a4000401580021d9c99a401380263ab410c8eb4802702cc175911680230ebc026400d88da059a005c0010cfe06dc16482f88013149c50e4007946206945cc4001800258f4a408009000e00040068123002216f4a55800b0d0e21d402d8205096e1e541128130801701fc00480010022001ca55801300b64f8c1e58295001610ec0108794802700040918007001200442de8081040a52ac25b80370189004600380110002048c009807b0a3e08a4040805b040a01fc78487a70e16062c118807326d9004e15b8011040a001c00081230102004c03f80ff0b0a1e9c3ca80330e42559c04694bd0469004e00380010246004410284b7006e034415b40118b7a0022005c001001a049a004c0450b96001c000800d0012019c009800b23aa0ebc25b8037002211cc08e811b0099004600385cb0012019c000800b003a004c0ce80150bfa557c0088187009640ac82f800d23aa0ebc00b8361058e027c05095470c724cac3158359003234b200bc5910225005600580070b960004004800d23aa0ebc2fe851d07062fe408985cb00020e0c00485fd0016001c00e80130a3a2fe4815800d23aa0ebc0e18469002a0b5466e82610d16007c0c04015800e000400682970301002e2e5800900ce0004006800b018252fa005c0090b960004005800d0bfa0d541d7801300ce070cb45812705aa001cb6084b70f2a067c0198f24802700042e580090bfa))) (q (q (ReplayFast.packedGroup 5 0x47bc08d8010803700042838037002e0424a0180bd097200d405780a30e3e1dec22e843518c9003e0008507006e005c0849403001202f425c8035001e02bc19e895c801f000401b8507280600240078017001200744a095fd12b100160008005021200244b880030d5e00042e1801a801b079c4bd40058002000c2e180170212001400e400b800e005c626801d03ba2ce2002c0dd2905000e0008003006e500c0038009003a02f425c8035002e1724005800d004200141b5879305c2425cb588f8d004e0b544b98df718850016000800b000e002405e90950052046c7c68219000a425c9a985448043000400e80370212500c01a8017033e1b941718191004257ec1d585071499008600e8035002e032a005c0070b92005c0048035037a40f43478479007239641bf857f0091000e01b80070012007401a8017034a1724005862d004206f481e868f007209e472c8f9f1d2e2054874802d09f6000a010c001006e00740d2800b000e500c84a8793212e0bac0d98e628017000405e836b01fe09d4005802102361b1408a90391f1a3c844178fc0804302cc731400d800e02ea005c0070b9200d40de847900720dfc02640078002002400e80170b8216fc0058a31006e001c08480af12da323413a82b0800f0004a018001001600942df85c1001a28c401b801d000e319c13a8286800f00045188037003a57f4afd82d7034a001c2838b56801b000400b853d0171002e000800b0b82042439b400b800216fc0048035002e0084005857e800b001400e8017019e02ba005c017004200140068009003a00d463d800b28f900860008023006e16fc0048035002e0b64010802f207a1a3c72c8f9f04ea00aa017c0010b7e002401a8017017a3e348f7811b03a600a673180b32129008600085bf0b82008418f4023800216fc2e0801d034a042418f400d800216fc004801d006a005c00681a50afe000400680170d5e00ac000801d034a141c2df802302122d3a011c001006e00740d285bf0d3a02f425c803505061fbc8ee90dd0e3e09043bd845d086a00a43728023181900a6000801d034a218412582e31e323002006c6af0002141c2df8009003a02f425c8017001a500c08480af169e3184b0f896a801b00a401b801d29520004014801d017a12e400b800d005704240574029800216fc004801d017a12e400b80050d5e02bc06e940312d6257413a952d22fd009e000801d002e500c02140258002170400dc009003a005c62c80dd130900560028009003a005c48680ae802745fca1d8275121d003e3578960801709d40f94009802a0084004803d002a002c00b86ed00020d3400a800b182e) (ReplayFast.packedGroup 4 0x19f415e8003002e500c0038009003a02f425c834505aa123c16086af1462170c1d18a24801700040018109143900160008003002e042405e84b9006a00140058015015e26cc21a801f0a0e01c2005c005000626ec000800b0006141c00f8009003a003448995d5139d0036001801713fd002e0048003002e1c7c3bd800b13fe000400e80bd0972004a005c0010006042400c40058002000c00b81092806002400e80bd0972280448589ef1362037400f85071386096493082750e3e280c3bd80108007000408494030006003c002800b001a2cfa005c001000a003c084800b16a90016000801b000a00dc00b81092806001c00e80bd0972079c636800b015e20343f7401b801e001c0e6400d8002500c2e182d080171abc00080050006170c084801700161c7c3bd933b2905002e000800f0006170c00381cd0016001c004801d16ca00dcb13800c801f000400280030b8600dc00e850700360b64007802124c22eaa010c0170e3e1dec1bc400f8002000c002801b05b2170c0078037002e500c05e84b900421c7c3bd8c2d0023004422e40218002000c002801b003a170c28380372806498416c8b8a802300042e19403000e007405e84b90c8a10dca4e836b0482004416c821918063e8430180b507a500460009403000e002401a8017017a)) (q (ReplayFast.packedGroup 1 0xca018a0b0006005c4ff800b0006002400e80052876244a002c0050006002400e877d0e42001cb138912800f00043b9877f0ef21eb421a800b000a) (ReplayFast.packedGroup 0 0x83150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41254 : (runProg 6 (evenMask 217) (s41254,get4 s41254 0) p41254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h15 h40 h63 h64 h76 h80 h84 h94 h96 h100 h104 h116 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s41254 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4108,(R Z7299 u80 80),(R u1 Z6 1)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5158 u84 84),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1959,Z5719,Z1959,Z1959⟩,⟨(R u126 Z2813 126),Z6718,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z286,(R Z4502 u100 100),Z7497,Z286⟩,⟨Z1235,Z5274,Z1235,Z1235⟩,⟨Z2189,Z5829,Z2189,Z2189⟩,⟨(R u121 Z3047 121),Z6817,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z4904 u84 84),Z7751,(R (R Z517 u3 3) u12 12)⟩,⟨(R (R Z1420 u12 12) u32 32),Z5406,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨Z2336,Z6056,Z2336,Z2336⟩,⟨Z3521,Z6928,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),Z5052,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5542,Z1746,Z1746⟩,⟨(R (R Z2584 u52 52) u58 58),Z6358,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3718,(R Z7074 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4172 u84 84),Z7334,(R u65 Z31 65)⟩,⟨Z1076,(R Z5180 u84 84),Z1076,Z1076⟩,⟨(R Z2024 u104 104),Z5750,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2864,Z6744,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z322 71),Z4566,Z7540,(R u71 Z322 71)⟩,⟨Z1291,Z5308,Z1291,Z1291⟩,⟨Z2226,Z5858,Z2226,Z2226⟩,⟨(R u126 Z3198 126),Z6847,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4937,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5452 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6158,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3570,Z6949,Z3570,Z3570⟩⟩,⟨⟨Z877,(R Z5080 u84 84),Z877,Z877⟩,⟨(R (R Z1791 u3 3) u39 39),Z5578,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R Z2635 u52 52),Z6418,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3778,Z7130,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4284,(R Z7411 u80 80),(R u65 Z64 65)⟩,⟨Z1115,Z5202,Z1115,Z1115⟩,⟨(R u121 Z2115 121),(R (R Z5773 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),Z6767,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4622,Z7591,(R u1 Z398 1)⟩,⟨Z1349,Z5331,Z1349,Z1349⟩,⟨Z2247,Z5964,Z2247,Z2247⟩,⟨Z3351,Z6885,Z3351,Z3351⟩⟩,⟨⟨Z650,(R (R Z4978 u63 63) u127 127),Z650,Z650⟩,⟨(R (R Z1605 u79 79) u127 127),Z5475,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u64 Z2460 64),(R Z6234 u80 80),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3632,Z6995,Z3632,Z3632⟩⟩,⟨⟨(R Z914 u84 84),(R Z5105 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 Z1829 40),(R Z5666 u100 100),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u116 Z2697 116),Z6506,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3824,Z7205,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z4364,(R Z7454 u80 80),(R (R Z164 u3 3) u8 8)⟩,⟨(R u71 Z1174 71),(R Z5248 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5796,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6795,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4674,Z7654,(R Z462 u12 12)⟩,⟨Z1384,Z5376,Z1384,Z1384⟩,⟨(R u76 Z2284 76),Z6000,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3458,Z6903,Z3458,Z3458⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5026,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5505 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),(R Z6294 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3674,Z7046,Z3674,Z3674⟩⟩,⟨⟨Z971,(R Z5138 u84 84),Z971,Z971⟩,⟨Z1909,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1909,Z1909⟩,⟨(R (R Z2744 u54 54) u61 61),Z6614,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3864,Z7258,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4118 u63 63) u127 127),Z7307,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1053,(R Z5163 u84 84),Z1053,Z1053⟩,⟨(R Z1971 u104 104),Z5730,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2821,Z6724,Z2821,Z2821⟩⟩,⟨⟨Z290,Z4524,Z7503,Z290⟩,⟨(R u57 Z1248 57),Z5282,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R (R Z5836 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u121 Z3060 121),Z6821,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z535,(R Z4910 u84 84),Z7758,Z535⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5413,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2345,Z6086,Z2345,Z2345⟩,⟨Z3531,(R Z6934 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R Z5058 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R (R Z5550 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u116 Z2589 116),Z6372,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3725,Z7083,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z35,(R Z4184 u84 84),Z7355,Z35⟩,⟨Z1088,(R Z5185 u84 84),Z1088,Z1088⟩,⟨(R u40 Z2047 40),Z5755,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R Z2876 u127 127),Z6751,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4582,Z7548,(R u71 Z329 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5312 u63 63) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2233,Z5863,Z2233,Z2233⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6857,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4948,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1490,Z5461,Z1490,Z1490⟩,⟨(R u15 Z2408 15),Z6180,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3581,Z6955,Z3581,Z3581⟩⟩,⟨⟨Z887,(R Z5086 u84 84),Z887,Z887⟩,⟨Z1808,Z5584,Z1808,Z1808⟩,⟨(R u116 Z2642 116),Z6434,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3784,Z7167,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R Z7417 u80 80),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R Z5210 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z5778 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2949 121),(R Z6779 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4644,Z7605,(R u65 Z422 65)⟩,⟨Z1363,(R Z5352 u100 100),Z1363,Z1363⟩,⟨Z2254,Z5974,Z2254,Z2254⟩,⟨Z3357,Z6889,Z3357,Z3357⟩⟩,⟨⟨Z654,(R Z5000 u100 100),Z654,Z654⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R Z5480 u63 63) u127 127),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u64 (R u40 Z2471 40) 64),Z6244,(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩,⟨Z3642,Z7010,Z3642,Z3642⟩⟩,⟨⟨Z926,(R Z5111 u84 84),Z926,Z926⟩,⟨(R Z1842 u52 52),(R (R (R Z5671 u63 63) u100 100) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6522,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3835,Z7217,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4414,(R Z7465 u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R Z1203 u8 8) u23 23) u32 32),(R Z5253 u100 100),(R (R (R Z1203 u8 8) u23 23) u32 32),(R (R (R Z1203 u8 8) u23 23) u32 32)⟩,⟨Z2166,Z5805,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6800,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,Z4686,Z7689,Z473⟩,⟨Z1390,Z5384,Z1390,Z1390⟩,⟨Z2308,Z6014,Z2308,Z2308⟩,⟨Z3489,Z6910,Z3489,Z3489⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R Z5035 u63 63) u127 127),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1706,(R Z5521 u100 100),Z1706,Z1706⟩,⟨(R u121 Z2538 121),(R Z6316 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3689,Z7055,Z3689,Z3689⟩⟩,⟨⟨Z976,(R Z5145 u84 84),Z976,Z976⟩,⟨Z1920,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1920,Z1920⟩,⟨Z2761,Z6632,Z2761,Z2761⟩,⟨Z3881,Z7268,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4148 u84 84),Z7317,(R u65 Z22 65)⟩,⟨Z1060,(R Z5170 u84 84),Z1060,Z1060⟩,⟨Z1975,(R (R Z5737 u63 63) u127 127),Z1975,Z1975⟩,⟨(R (R (R Z2850 u23 23) u39 39) u63 63),(R Z6733 u80 80),(R (R (R Z2850 u23 23) u39 39) u63 63),(R (R (R Z2850 u23 23) u39 39) u63 63)⟩⟩,⟨⟨Z294,Z4542,Z7515,Z294⟩,⟨(R u121 Z1271 121),(R (R Z5291 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R (R Z5842 u63 63) u127 127),Z2216,Z2216⟩,⟨(R (R Z3095 u52 52) u58 58),Z6829,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4919 u84 84),Z7769,(R u76 Z576 76)⟩,⟨(R u96 Z1433 96),(R Z5419 u100 100),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2380 126),Z6114,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,(R Z6938 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R Z5069 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u100 100),Z5564,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2602 116),Z6392,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3737,Z7088,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4208 u100 100),Z7392,(R u1 Z39 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5191 u63 63) u84 84) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),(R (R Z5760 u63 63) u127 127),(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R u116 Z2905 116),Z6756,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4594,Z7572,(R u71 Z363 71)⟩,⟨Z1322,Z5318,Z1322,Z1322⟩,⟨Z2238,Z5869,Z2238,Z2238⟩,⟨Z3317,Z6863,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z615 15),Z4961,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1498 u94 94),Z5466,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2438,Z6196,Z2438,Z2438⟩,⟨Z3589,Z6964,Z3589,Z3589⟩⟩,⟨⟨Z899,(R Z5093 u84 84),Z899,Z899⟩,⟨(R Z1816 u100 100),(R Z5654 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2646 116),Z6460,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3803,Z7181,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z87,Z4328,(R Z7430 u80 80),Z87⟩,⟨(R u71 Z1158 71),Z5220,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,(R (R Z5782 u63 63) u127 127),Z2131,Z2131⟩,⟨(R u121 Z2953 121),(R Z6785 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4652,Z7612,(R u65 Z430 65)⟩,⟨Z1372,(R Z5361 u100 100),Z1372,Z1372⟩,⟨(R Z2267 u12 12),Z5982,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3375,Z6893,Z3375,Z3375⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5008,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5489,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,Z6260,Z2481,Z2481⟩,⟨Z3649,Z7019,Z3649,Z3649⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R (R Z5127 u84 84) u100 100),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5678 u100 100),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2719,Z6548,Z2719,Z2719⟩,⟨Z3841,Z7232,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4474 u100 100),(R Z7473 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1210 96),Z5259,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2175,(R (R Z5813 u63 63) u127 127),Z2175,Z2175⟩,⟨Z3018,Z6806,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z479 76),Z4716,Z7727,(R u76 Z479 76)⟩,⟨Z1394,(R (R Z5389 u63 63) u127 127),Z1394,Z1394⟩,⟨(R (R Z2319 u46 46) u61 61),Z6028,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3500,Z6918,Z3500,Z3500⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R Z5041 u63 63) u127 127),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1724,(R Z5528 u100 100),Z1724,Z1724⟩,⟨(R u121 Z2547 121),(R Z6324 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7060,Z3696,Z3696⟩⟩,⟨⟨Z984,(R Z5149 u84 84),Z984,Z984⟩,⟨Z1924,(R Z5705 u100 100),Z1924,Z1924⟩,⟨Z2770,Z6652,Z2770,Z2770⟩,⟨(R Z4076 u100 100),Z7275,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4162 u84 84),Z7326,(R u65 Z27 65)⟩,⟨Z1072,(R Z5175 u84 84),Z1072,Z1072⟩,⟨(R u71 Z2019 71),(R (R Z5742 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2855,Z6737,Z2855,Z2855⟩⟩,⟨⟨Z298,Z4554,Z7525,Z298⟩,⟨(R u121 Z1279 121),(R (R Z5297 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R (R Z5849 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6841,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4931,Z7804,(R u76 Z586 76)⟩,⟨Z1458,(R Z5447 u100 100),Z1458,Z1458⟩,⟨(R u126 Z2388 126),Z6136,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3564,(R Z6945 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z864,(R (R Z5076 u84 84) u100 100),Z864,Z864⟩,⟨Z1773,Z5574,Z1773,Z1773⟩,⟨Z2629,Z6408,Z2629,Z2629⟩,⟨Z3763,Z7110,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4248,(R Z7401 u80 80),(R u1 Z43 1)⟩,⟨Z1106,Z5197,Z1106,Z1106⟩,⟨(R u57 Z2093 57),Z5769,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6761,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4610,Z7584,(R u1 Z389 1)⟩,⟨(R Z1339 u94 94),Z5323,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,Z5956,Z2242,Z2242⟩,⟨Z3326,Z6878,Z3326,Z3326⟩⟩,⟨⟨Z644,(R Z4967 u100 100),Z644,Z644⟩,⟨(R u96 Z1580 96),Z5470,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6212,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3595,Z6976,Z3595,Z3595⟩⟩,⟨⟨Z910,(R Z5100 u84 84),Z910,Z910⟩,⟨Z1822,(R Z5661 u100 100),Z1822,Z1822⟩,⟨Z2658,Z6478,Z2658,Z2658⟩,⟨Z3809,(R Z7195 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4344,(R Z7445 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z5229,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R (R Z5787 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2957 121),(R Z6790 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z450,Z4664,Z7627,Z450⟩,⟨Z1376,Z5371,Z1376,Z1376⟩,⟨Z2274,Z5990,Z2274,Z2274⟩,⟨Z3415,Z6898,Z3415,Z3415⟩⟩,⟨⟨Z687,(R (R Z5020 u63 63) u127 127),Z687,Z687⟩,⟨(R u65 Z1692 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6272,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3663,Z7035,Z3663,Z3663⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5132 u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1900,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1900,Z1900⟩,⟨Z2738,Z6576,Z2738,Z2738⟩,⟨Z3860,Z7249,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4490 u100 100),Z7491,(R (R Z269 u5 5) u8 8)⟩,⟨(R u96 Z1223 96),(R (R Z5267 u63 63) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2185,(R (R Z5822 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u57 Z3032 57),Z6811,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z484,(R (R Z4726 u63 63) u127 127),Z7745,Z484⟩,⟨Z1409,Z5401,Z1409,Z1409⟩,⟨Z2326,Z6040,Z2326,Z2326⟩,⟨Z3509,Z6922,Z3509,Z3509⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z5047,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1734,Z5532,Z1734,Z1734⟩,⟨Z2556,(R Z6348 u80 80),Z2556,Z2556⟩,⟨Z3712,(R Z7069 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R Z994 u52 52),(R Z5153 u84 84),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5712,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6714,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z4088,(R Z7294 u80 80),Z4088,Z4088⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4112,(R Z7300 u80 80),(R u1 Z7 1)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5159 u84 84),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1960,Z5722,Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z6719,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z287,(R (R (R Z4510 u63 63) u100 100) u127 127),Z7498,Z287⟩,⟨(R u57 Z1239 57),Z5275,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2194,(R (R Z5831 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u121 Z3048 121),Z6818,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4905 u84 84),Z7753,(R u76 Z522 76)⟩,⟨(R u96 Z1421 96),(R (R Z5407 u63 63) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2339,Z6068,Z2339,Z2339⟩,⟨Z3527,Z6931,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5053 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z5544,Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),Z6362,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3719,(R Z7075 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4176 u84 84),Z7337,(R u65 Z32 65)⟩,⟨Z1077,(R Z5181 u84 84),Z1077,Z1077⟩,⟨(R u40 Z2041 40),(R (R Z5751 u63 63) u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2872 u127 127),Z6748,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4570,Z7542,(R u71 Z325 71)⟩,⟨Z1296,(R (R Z5309 u63 63) u127 127),Z1296,Z1296⟩,⟨Z2228,(R (R Z5859 u63 63) u127 127),Z2228,Z2228⟩,⟨(R u126 Z3204 126),Z6848,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4941,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1484,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1484,Z1484⟩,⟨Z2396,Z6172,Z2396,Z2396⟩,⟨Z3572,Z6951,Z3572,Z3572⟩⟩,⟨⟨Z878,(R Z5081 u84 84),Z878,Z878⟩,⟨Z1802,(R (R Z5580 u63 63) u127 127),Z1802,Z1802⟩,⟨(R Z2637 u52 52),Z6422,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,Z7145,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4288,(R Z7413 u80 80),(R u65 Z65 65)⟩,⟨Z1118,Z5205,Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z5774,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),Z6769,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4628,Z7593,(R u65 Z415 65)⟩,⟨Z1352,Z5337,Z1352,Z1352⟩,⟨Z2248,Z5968,Z2248,Z2248⟩,⟨Z3352,(R Z6886 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z651 u79 79),(R Z4991 u100 100),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1637 96),Z5476,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2461,(R Z6236 u80 80),Z2461,Z2461⟩,⟨Z3633,Z6998,Z3633,Z3633⟩⟩,⟨⟨Z915,(R Z5106 u84 84),Z915,Z915⟩,⟨(R u40 Z1831 40),(R Z5668 u100 100),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 Z2703 116),Z6508,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3825,Z7207,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z4366 u63 63) u127 127),(R Z7457 u80 80),(R (R Z165 u3 3) u12 12)⟩,⟨(R u71 Z1175 71),(R Z5249 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5800,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6796,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4680,Z7661,(R u76 Z467 76)⟩,⟨Z1386,Z5377,Z1386,Z1386⟩,⟨(R u76 Z2287 76),Z6002,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3471,Z6906,Z3471,Z3471⟩⟩,⟨⟨(R Z703 u94 94),Z5027,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1701 65),Z5506,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z6300 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,Z7049,Z3675,Z3675⟩⟩,⟨⟨Z972,(R Z5139 u84 84),Z972,Z972⟩,⟨Z1911,(R Z5694 u100 100),Z1911,Z1911⟩,⟨Z2752,Z6618,Z2752,Z2752⟩,⟨Z3866,Z7261,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4120 u63 63) u127 127),Z7308,(R u65 Z19 65)⟩,⟨Z1054,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1054,Z1054⟩,⟨(R Z1972 u104 104),(R (R Z5731 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2825,Z6725,Z2825,Z2825⟩⟩,⟨⟨Z291,Z4526,Z7508,Z291⟩,⟨(R u121 Z1265 121),Z5283,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,(R (R Z5837 u63 63) u127 127),Z2210,Z2210⟩,⟨(R Z3069 u127 127),Z6822,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4912 u84 84),Z7763,(R Z545 u79 79)⟩,⟨(R u96 Z1427 96),(R (R Z5414 u63 63) u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2346,Z6106,Z2346,Z2346⟩,⟨Z3534,(R Z6935 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z847 65),(R Z5059 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u100 100),Z5556,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2590 116),Z6374,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3729,Z7084,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4186 u63 63) u84 84) u127 127),Z7366,(R u1 Z36 1)⟩,⟨(R Z1097 u30 30),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z5757,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R Z2877 u127 127),Z6752,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4584,Z7549,(R u71 Z332 71)⟩,⟨(R Z1312 u58 58),(R Z5315 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2234,(R (R Z5865 u63 63) u127 127),Z2234,Z2234⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6859,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4950,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1495 u94 94),Z5462,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2428,Z6184,Z2428,Z2428⟩,⟨Z3582,Z6956,Z3582,Z3582⟩⟩,⟨⟨Z888,(R (R (R Z5087 u63 63) u84 84) u127 127),Z888,Z888⟩,⟨(R Z1813 u100 100),(R (R Z5585 u63 63) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2643 116),Z6438,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3786,(R Z7173 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4310 u63 63) u127 127),(R Z7419 u80 80),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),Z5212,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),Z5779,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2950 121),(R Z6780 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4646 u63 63) u127 127),Z7606,(R u65 Z424 65)⟩,⟨Z1364,(R Z5353 u100 100),Z1364,Z1364⟩,⟨Z2256,Z5976,Z2256,Z2256⟩,⟨Z3359,Z6890,Z3359,Z3359⟩⟩,⟨⟨Z657,(R (R (R Z5001 u63 63) u100 100) u127 127),Z657,Z657⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5486,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u40 Z2472 40),Z6248,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3644,Z7012,Z3644,Z3644⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5112 u84 84),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z1871,(R Z5673 u100 100),Z1871,Z1871⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6524,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3837,Z7219,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4416,(R Z7467 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1205 u8 8) u23 23),(R Z5256 u100 100),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z2167,(R (R Z5806 u63 63) u127 127),Z2167,Z2167⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6802,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z476,Z4688,Z7693,Z476⟩,⟨Z1391,Z5385,Z1391,Z1391⟩,⟨Z2310,Z6016,Z2310,Z2310⟩,⟨Z3493,Z6911,Z3493,Z3493⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z5036,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1712,(R Z5522 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z6318 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,Z7056,Z3690,Z3690⟩⟩,⟨⟨Z978,(R Z5146 u84 84),Z978,Z978⟩,⟨Z1921,(R Z5702 u100 100),Z1921,Z1921⟩,⟨Z2766,Z6638,Z2766,Z2766⟩,⟨(R Z4052 u84 84),Z7269,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4150 u84 84),Z7320,(R u65 Z23 65)⟩,⟨Z1064,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1064,Z1064⟩,⟨(R Z1976 u104 104),Z5739,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2851 u23 23) u39 39) u63 63),Z6734,(R (R (R Z2851 u23 23) u39 39) u63 63),(R (R (R Z2851 u23 23) u39 39) u63 63)⟩⟩,⟨⟨Z295,Z4546,Z7518,Z295⟩,⟨(R u121 Z1274 121),Z5292,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,Z5845,Z2217,Z2217⟩,⟨(R u116 Z3105 116),Z6832,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4920 u63 63) u84 84) u127 127),Z7778,(R u76 Z580 76)⟩,⟨(R u76 Z1436 76),Z5421,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2382 126),Z6116,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,(R Z6939 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R Z5070 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R (R Z5565 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2611,Z6402,Z2611,Z2611⟩,⟨Z3738,Z7096,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4214,Z7396,(R u1 Z40 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2083,Z5766,Z2083,Z2083⟩,⟨Z2908,Z6757,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z366 71),Z4596,Z7578,(R u71 Z366 71)⟩,⟨Z1328,Z5320,Z1328,Z1328⟩,⟨Z2239,(R (R Z5870 u63 63) u127 127),Z2239,Z2239⟩,⟨Z3318,Z6865,Z3318,Z3318⟩⟩,⟨⟨Z631,Z4963,Z631,Z631⟩,⟨Z1499,Z5467,Z1499,Z1499⟩,⟨(R Z2449 u79 79),Z6200,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3591,Z6967,Z3591,Z3591⟩⟩,⟨⟨Z907,(R Z5095 u84 84),Z907,Z907⟩,⟨Z1817,(R Z5656 u100 100),Z1817,Z1817⟩,⟨(R u116 Z2647 116),Z6462,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3805,(R Z7189 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4332,(R Z7436 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5221 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z5784,Z2136,Z2136⟩,⟨(R u121 Z2954 121),(R Z6786 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4654,Z7614,(R u65 Z431 65)⟩,⟨Z1373,(R (R (R Z5362 u63 63) u100 100) u127 127),Z1373,Z1373⟩,⟨Z2269,Z5984,Z2269,Z2269⟩,⟨Z3378,Z6894,Z3378,Z3378⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5010,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5492,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6264,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3651,Z7024,Z3651,Z3651⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5128 u84 84) u100 100),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R (R Z5679 u63 63) u100 100) u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2731,Z6556,Z2731,Z2731⟩,⟨Z3854,Z7240,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,(R Z4478 u100 100),(R Z7483 u80 80),Z247⟩,⟨Z1212,Z5262,Z1212,Z1212⟩,⟨Z2177,(R (R Z5815 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u57 Z3020 57),Z6807,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4718 u63 63) u127 127),Z7741,(R u76 Z480 76)⟩,⟨Z1396,Z5395,Z1396,Z1396⟩,⟨(R (R Z2320 u46 46) u61 61),Z6030,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,Z6919,Z3501,Z3501⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z5042,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1726,(R Z5529 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R Z6328 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z7061,Z3707,Z3707⟩⟩,⟨⟨Z987,(R Z5150 u84 84),Z987,Z987⟩,⟨(R u40 Z1925 40),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2771,Z6658,Z2771,Z2771⟩,⟨Z4080,Z7277,Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4164 u84 84),Z7329,(R u65 Z28 65)⟩,⟨Z1073,(R Z5176 u84 84),Z1073,Z1073⟩,⟨(R u71 Z2021 71),(R (R Z5746 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2857,Z6738,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z318 71),Z4556,Z7527,(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),Z5301,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z5850,Z2223,Z2223⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6842,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4933,Z7812,(R u76 Z587 76)⟩,⟨Z1461,(R Z5448 u100 100),Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z6138,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3566,Z6946,Z3566,Z3566⟩⟩,⟨⟨Z866,(R Z5077 u84 84),Z866,Z866⟩,⟨(R (R Z1787 u3 3) u39 39),Z5575,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2632,Z6410,Z2632,Z2632⟩,⟨Z3774,Z7114,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4250 u63 63) u127 127),(R Z7403 u80 80),(R u1 Z44 1)⟩,⟨Z1108,Z5198,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z5770,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),Z6763,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4614,Z7588,(R u1 Z392 1)⟩,⟨(R Z1340 u94 94),Z5324,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2243,Z5958,Z2243,Z2243⟩,⟨Z3327,Z6880,Z3327,Z3327⟩⟩,⟨⟨(R Z646 u79 79),Z4968,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u96 Z1581 96),Z5471,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6220,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3596,Z6978,Z3596,Z3596⟩⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u40 Z1823 40),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2665,Z6496,Z2665,Z2665⟩,⟨Z3818,(R Z7198 u80 80),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z141,Z4356,(R Z7446 u80 80),Z141⟩,⟨(R u71 Z1169 71),Z5231,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5788 u63 63) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2958 121),(R Z6792 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z458,Z4668,Z7639,Z458⟩,⟨Z1378,(R (R Z5372 u63 63) u127 127),Z1378,Z1378⟩,⟨(R u76 Z2275 76),Z5992,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3427,Z6900,Z3427,Z3427⟩⟩,⟨⟨Z696,Z5021,Z696,Z696⟩,⟨(R u65 Z1694 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6280,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3665,Z7037,Z3665,Z3665⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5134 u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,(R Z5689 u100 100),Z1902,Z1902⟩,⟨(R (R Z2740 u54 54) u61 61),Z6580,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3861,Z7250,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4492 u100 100),Z7493,(R (R Z270 u5 5) u8 8)⟩,⟨Z1224,Z5268,Z1224,Z1224⟩,⟨Z2186,Z5826,Z2186,Z2186⟩,⟨(R u57 Z3033 57),Z6812,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z485,(R (R Z4728 u63 63) u127 127),Z7747,Z485⟩,⟨(R (R Z1415 u12 12) u32 32),(R (R Z5402 u63 63) u127 127),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2328,(R Z6042 u80 80),Z2328,Z2328⟩,⟨Z3512,Z6923,Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),Z5048,(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨Z1735,Z5539,Z1735,Z1735⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3713,(R Z7070 u80 80),Z3713,Z3713⟩⟩,⟨⟨Z1023,(R Z5154 u84 84),Z1023,Z1023⟩,⟨Z1955,Z5713,Z1955,Z1955⟩,⟨(R u126 Z2807 126),Z6715,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4092,(R Z7295 u80 80),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R Z7303 u80 80),(R u1 Z16 1)⟩,⟨Z1050,(R Z5161 u84 84),Z1050,Z1050⟩,⟨Z1968,Z5723,Z1968,Z1968⟩,⟨(R u126 Z2816 126),Z6721,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,(R (R (R Z4512 u63 63) u100 100) u127 127),Z7500,Z288⟩,⟨(R u57 Z1242 57),(R (R Z5276 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z5833,Z2196,Z2196⟩,⟨(R u121 Z3058 121),Z6819,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4906 u84 84),Z7755,(R u76 Z523 76)⟩,⟨(R u76 Z1423 76),Z5409,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2342,Z6070,Z2342,Z2342⟩,⟨Z3528,(R Z6932 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5055 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5548,Z1756,Z1756⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6364,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3721,(R Z7078 u80 80),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4178 u84 84),Z7339,(R u65 Z33 65)⟩,⟨Z1079,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨(R u40 Z2042 40),(R (R Z5752 u63 63) u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2873 u127 127),(R Z6749 u80 80),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4578,Z7543,(R u71 Z326 71)⟩,⟨Z1302,Z5310,Z1302,Z1302⟩,⟨Z2230,(R (R Z5861 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u126 Z3205 126),Z6849,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4942,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1485,Z5454,Z1485,Z1485⟩,⟨Z2401,(R Z6176 u80 80),Z2401,Z2401⟩,⟨Z3574,Z6952,Z3574,Z3574⟩⟩,⟨⟨Z879,(R Z5082 u84 84),Z879,Z879⟩,⟨Z1803,Z5582,Z1803,Z1803⟩,⟨(R Z2638 u52 52),Z6424,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3782,Z7149,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4292,(R Z7415 u80 80),(R u65 Z66 65)⟩,⟨Z1121,Z5206,Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z5776,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z6771,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4636,Z7594,(R u65 Z418 65)⟩,⟨Z1358,Z5338,Z1358,Z1358⟩,⟨Z2250,(R Z5970 u80 80),Z2250,Z2250⟩,⟨Z3353,Z6887,Z3353,Z3353⟩⟩,⟨⟨Z652,(R Z4992 u100 100),Z652,Z652⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5478,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6238,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3635,Z7000,Z3635,Z3635⟩⟩,⟨⟨(R Z916 u84 84),(R Z5107 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1833,(R Z5669 u100 100),Z1833,Z1833⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6512,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3830,Z7208,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R Z4376 u100 100),(R Z7461 u80 80),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨Z1182,(R Z5251 u100 100),Z1182,Z1182⟩,⟨Z2163,(R (R Z5801 u63 63) u127 127),Z2163,Z2163⟩,⟨(R u121 Z2963 121),Z6798,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4682,Z7682,(R u76 Z469 76)⟩,⟨Z1388,Z5380,Z1388,Z1388⟩,⟨(R Z2289 u100 100),Z6004,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3472,Z6907,Z3472,Z3472⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5028 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),(R (R Z5507 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2530,(R Z6304 u80 80),Z2530,Z2530⟩,⟨Z3677,Z7050,Z3677,Z3677⟩⟩,⟨⟨Z973,(R Z5141 u84 84),Z973,Z973⟩,⟨Z1914,(R Z5696 u100 100),Z1914,Z1914⟩,⟨Z2755,Z6626,Z2755,Z2755⟩,⟨Z3868,Z7265,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4128 u84 84),Z7309,(R u65 Z20 65)⟩,⟨Z1056,(R Z5168 u84 84),Z1056,Z1056⟩,⟨(R Z1973 u104 104),Z5732,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2826,Z6731,Z2826,Z2826⟩⟩,⟨⟨Z292,Z4534,Z7512,Z292⟩,⟨(R u121 Z1268 121),(R (R Z5284 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z5840,Z2212,Z2212⟩,⟨Z3071,Z6825,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z574 76),(R Z4914 u84 84),Z7765,(R u76 Z574 76)⟩,⟨(R u76 Z1430 76),(R (R Z5416 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2347,Z6108,Z2347,Z2347⟩,⟨Z3545,(R Z6936 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5061 u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u100 100),Z5557,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2598 116),Z6386,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3733,Z7085,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7370,(R u1 Z37 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5188 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),Z5758,(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨Z2878,Z6753,Z2878,Z2878⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4586 u63 63) u127 127),Z7561,(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5316,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2236,(R (R Z5867 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6860,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z599,(R (R Z4951 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1496 u94 94),(R (R Z5463 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2429,Z6188,Z2429,Z2429⟩,⟨Z3583,Z6961,Z3583,Z3583⟩⟩,⟨⟨Z895,(R Z5091 u84 84),Z895,Z895⟩,⟨(R Z1814 u100 100),(R (R Z5586 u63 63) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2644 116),Z6440,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3789,Z7175,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4312 u63 63) u127 127),(R Z7422 u80 80),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),Z5216,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),Z5780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),(R Z6781 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4648 u63 63) u127 127),Z7608,(R u65 Z427 65)⟩,⟨Z1365,(R Z5356 u100 100),Z1365,Z1365⟩,⟨Z2259,Z5978,Z2259,Z2259⟩,⟨Z3372,Z6891,Z3372,Z3372⟩⟩,⟨⟨Z663,Z5005,Z663,Z663⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R Z5487 u63 63) u127 127),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u64 Z2473 64),Z6252,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3645,Z7015,Z3645,Z3645⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5113 u84 84),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1879,(R Z5674 u100 100),Z1879,Z1879⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6536,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3839,Z7220,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4420 u63 63) u127 127),(R Z7470 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u32 32),(R (R (R Z5257 u63 63) u100 100) u127 127),(R (R (R Z1206 u8 8) u23 23) u32 32),(R (R (R Z1206 u8 8) u23 23) u32 32)⟩,⟨Z2171,(R (R Z5810 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6803,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4694,Z7698,(R u76 Z477 76)⟩,⟨Z1392,Z5387,Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),Z6018,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3495,Z6916,Z3495,Z3495⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5039,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1717,(R Z5523 u100 100),Z1717,Z1717⟩,⟨(R u121 Z2542 121),(R Z6320 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,Z7058,Z3691,Z3691⟩⟩,⟨⟨Z981,(R (R (R Z5147 u63 63) u84 84) u127 127),Z981,Z981⟩,⟨Z1922,(R Z5703 u100 100),Z1922,Z1922⟩,⟨Z2767,Z6642,Z2767,Z2767⟩,⟨Z4060,Z7271,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4154 u84 84),Z7322,(R u65 Z25 65)⟩,⟨Z1067,(R Z5172 u84 84),Z1067,Z1067⟩,⟨(R u71 Z2016 71),Z5740,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2852,Z6735,Z2852,Z2852⟩⟩,⟨⟨Z296,Z4548,Z7523,Z296⟩,⟨(R u121 Z1276 121),Z5295,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,(R (R Z5846 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u116 Z3117 116),Z6835,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z581 76),Z4921,Z7799,(R u76 Z581 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5425,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u126 Z2384 126),Z6126,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3551,(R Z6942 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z856 65),(R Z5071 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),Z5570,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2613,Z6404,Z2613,Z2613⟩,⟨Z3739,Z7097,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4242,(R Z7398 u80 80),(R u1 Z41 1)⟩,⟨Z1103,Z5193,Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R (R Z5767 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z2911 116),Z6758,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4598,Z7581,(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1336 u94 94),Z5321,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2240,(R (R Z5871 u63 63) u127 127),Z2240,Z2240⟩,⟨Z3319,Z6866,Z3319,Z3319⟩⟩,⟨⟨Z632,Z4964,Z632,Z632⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,⟨(R (R Z2450 u79 79) u127 127),Z6202,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3593,Z6968,Z3593,Z3593⟩⟩,⟨⟨Z908,(R Z5096 u84 84),Z908,Z908⟩,⟨(R u40 Z1819 40),(R Z5659 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 Z2648 116),Z6466,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3806,(R Z7191 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4334,(R Z7437 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),Z5225,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2138,(R (R Z5785 u63 63) u127 127),Z2138,Z2138⟩,⟨(R u121 Z2955 121),(R Z6787 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,Z4660,Z7615,Z436⟩,⟨Z1374,Z5363,Z1374,Z1374⟩,⟨Z2271,Z5986,Z2271,Z2271⟩,⟨Z3380,Z6895,Z3380,Z3380⟩⟩,⟨⟨Z683,(R (R Z5011 u63 63) u127 127),Z683,Z683⟩,⟨(R u1 Z1672 1),(R (R Z5493 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6266,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3656,Z7026,Z3656,Z3656⟩⟩,⟨⟨Z958,(R (R Z5129 u84 84) u100 100),Z958,Z958⟩,⟨Z1898,(R Z5680 u100 100),Z1898,Z1898⟩,⟨Z2732,Z6560,Z2732,Z2732⟩,⟨Z3858,Z7241,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z267,(R Z4484 u100 100),Z7489,Z267⟩,⟨(R u96 Z1217 96),Z5264,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2180,(R (R Z5816 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u57 Z3021 57),Z6808,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4720 u63 63) u127 127),Z7742,(R u76 Z481 76)⟩,⟨Z1398,(R (R Z5396 u63 63) u127 127),Z1398,Z1398⟩,⟨Z2323,Z6032,Z2323,Z2323⟩,⟨Z3503,Z6920,Z3503,Z3503⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z5043,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1729,(R Z5530 u100 100),Z1729,Z1729⟩,⟨(R u121 Z2550 121),(R Z6338 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3708,Z7064,Z3708,Z3708⟩⟩,⟨⟨(R Z992 u52 52),(R Z5151 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u40 Z1928 40),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z2800 126),Z6698,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4082,Z7289,Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4168 u84 84),Z7331,(R u65 Z29 65)⟩,⟨Z1074,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1074,Z1074⟩,⟨(R u71 Z2022 71),Z5748,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2858,Z6740,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z319 71),Z4562,Z7528,(R u71 Z319 71)⟩,⟨Z1282,(R (R Z5302 u63 63) u127 127),Z1282,Z1282⟩,⟨Z2224,(R (R Z5851 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6844,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4935,Z7820,(R u76 Z588 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5449 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6142,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3568,Z6947,Z3568,Z3568⟩⟩,⟨⟨Z873,(R Z5078 u84 84),Z873,Z873⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z5576 u63 63) u127 127),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2633,Z6412,Z2633,Z2633⟩,⟨Z3775,Z7120,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4252 u63 63) u127 127),(R Z7404 u80 80),(R u65 Z62 65)⟩,⟨Z1109,Z5199,Z1109,Z1109⟩,⟨(R u57 Z2099 57),Z5771,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2940 57),(R Z6764 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4616,Z7589,(R u1 Z395 1)⟩,⟨Z1341,Z5325,Z1341,Z1341⟩,⟨Z2244,Z5960,Z2244,Z2244⟩,⟨Z3333,Z6882,Z3333,Z3333⟩⟩,⟨⟨(R Z647 u79 79),Z4976,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u96 Z1584 96),(R (R Z5472 u63 63) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2454,Z6224,Z2454,Z2454⟩,⟨Z3613,Z6988,Z3613,Z3613⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z5103 u84 84) u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u40 Z1825 40),(R Z5663 u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 Z2693 116),Z6500,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3821,(R Z7199 u80 80),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z4358,(R Z7449 u80 80),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R u71 Z1171 71),Z5233,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5794,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),Z6793,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z459,(R (R Z4670 u63 63) u127 127),Z7646,Z459⟩,⟨Z1379,Z5373,Z1379,Z1379⟩,⟨(R u76 Z2278 76),Z5996,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3454,Z6901,Z3454,Z3454⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5022,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1695 65),Z5503,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6284,Z2507,Z2507⟩,⟨Z3670,Z7042,Z3670,Z3670⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5136 u84 84) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1903,(R Z5690 u100 100),Z1903,Z1903⟩,⟨(R (R Z2741 u54 54) u61 61),Z6592,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3862,Z7254,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R Z4494 u100 100),Z7494,(R (R Z271 u5 5) u8 8)⟩,⟨(R u96 Z1228 96),Z5270,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2187,(R (R Z5827 u63 63) u127 127),Z2187,Z2187⟩,⟨(R u57 Z3034 57),Z6814,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z491,(R (R Z4730 u63 63) u127 127),Z7748,Z491⟩,⟨(R (R Z1417 u12 12) u32 32),Z5403,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨Z2330,(R Z6044 u80 80),Z2330,Z2330⟩,⟨Z3517,Z6924,Z3517,Z3517⟩⟩,⟨⟨Z811,Z5049,Z811,Z811⟩,⟨Z1743,Z5540,Z1743,Z1743⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6352,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3715,(R Z7072 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z1032,(R Z5155 u84 84),Z1032,Z1032⟩,⟨Z1956,Z5715,Z1956,Z1956⟩,⟨(R u126 Z2809 126),(R Z6716 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4094,(R Z7297 u80 80),Z4094,Z4094⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R Z7304 u80 80),(R u1 Z17 1)⟩,⟨Z1051,(R Z5162 u84 84),Z1051,Z1051⟩,⟨Z1969,(R (R Z5724 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u126 Z2818 126),Z6723,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z289,Z4518,Z7501,Z289⟩,⟨(R u57 Z1244 57),Z5279,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,(R (R Z5834 u63 63) u127 127),Z2198,Z2198⟩,⟨(R u121 Z3059 121),Z6820,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4909 u84 84) u100 100),Z7756,(R u76 Z529 76)⟩,⟨Z1424,(R (R Z5411 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2344,Z6074,Z2344,Z2344⟩,⟨Z3530,(R Z6933 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5056 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5549,Z1757,Z1757⟩,⟨(R u116 Z2587 116),Z6370,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3722,Z7082,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4182 u84 84),Z7354,(R u65 Z34 65)⟩,⟨Z1082,(R Z5183 u84 84),Z1082,Z1082⟩,⟨(R u40 Z2044 40),Z5754,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2875 u127 127),Z6750,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4580,Z7545,(R u71 Z328 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5311 u63 63) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2232,(R (R Z5862 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u126 Z3207 126),Z6856,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4946,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1487,Z5460,Z1487,Z1487⟩,⟨Z2402,Z6178,Z2402,Z2402⟩,⟨Z3575,Z6953,Z3575,Z3575⟩⟩,⟨⟨Z882,(R Z5084 u84 84),Z882,Z882⟩,⟨Z1805,(R (R Z5583 u63 63) u127 127),Z1805,Z1805⟩,⟨(R u116 Z2640 116),Z6428,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3783,Z7154,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4306,(R Z7416 u80 80),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R (R Z5207 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2121 121),Z5777,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6772,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4640,Z7596,(R u65 Z421 65)⟩,⟨Z1359,(R (R Z5339 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2253,(R Z5972 u80 80),Z2253,Z2253⟩,⟨Z3355,Z6888,Z3355,Z3355⟩⟩,⟨⟨Z653,(R Z4995 u100 100),Z653,Z653⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5479,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u40 Z2463 40),Z6240,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3641,Z7009,Z3641,Z3641⟩⟩,⟨⟨Z917,(R Z5108 u84 84),Z917,Z917⟩,⟨(R u40 Z1836 40),(R Z5670 u100 100),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6518,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3833,Z7212,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4408,(R Z7464 u80 80),(R u76 Z178 76)⟩,⟨Z1195,(R Z5252 u100 100),Z1195,Z1195⟩,⟨Z2164,Z5804,Z2164,Z2164⟩,⟨(R u121 Z2964 121),Z6799,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4684,Z7686,(R u76 Z470 76)⟩,⟨Z1389,(R (R Z5381 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2295,Z6008,Z2295,Z2295⟩,⟨Z3473,Z6909,Z3473,Z3473⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),Z5031,(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u65 Z1704 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z6312 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3679,Z7054,Z3679,Z3679⟩⟩,⟨⟨Z975,(R Z5142 u84 84),Z975,Z975⟩,⟨Z1919,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1919,Z1919⟩,⟨Z2758,Z6630,Z2758,Z2758⟩,⟨Z3875,Z7266,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4142 u84 84) u100 100),Z7310,(R u65 Z21 65)⟩,⟨Z1058,(R Z5169 u84 84),Z1058,Z1058⟩,⟨(R Z1974 u104 104),Z5736,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2848 u23 23) u39 39),Z6732,(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩⟩,⟨⟨Z293,Z4540,Z7514,Z293⟩,⟨(R u121 Z1270 121),Z5290,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z5841,Z2213,Z2213⟩,⟨(R u64 Z3077 64),Z6828,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4915 u84 84),Z7767,(R u76 Z575 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R (R Z5417 u63 63) u127 127),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u126 Z2377 126),(R Z6112 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3546,(R Z6937 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R Z5066 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u100 100),(R (R Z5558 u63 63) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2599 116),Z6390,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3735,Z7087,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4206 u100 100),Z7380,(R u1 Z38 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5189 u63 63) u84 84) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),Z5759,(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨(R u40 Z2888 40),Z6754,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4588 u63 63) u127 127),Z7568,(R u71 Z361 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5317,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2237,(R (R Z5868 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6862,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z609,Z4959,Z609,Z609⟩,⟨(R Z1497 u94 94),Z5464,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2432,Z6192,Z2432,Z2432⟩,⟨Z3585,Z6963,Z3585,Z3585⟩⟩,⟨⟨Z897,(R Z5092 u84 84),Z897,Z897⟩,⟨(R Z1815 u100 100),(R Z5653 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2645 116),Z6450,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3801,Z7176,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4322 u100 100),(R Z7427 u80 80),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),Z5218,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),Z5781,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),(R Z6783 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4650,Z7609,(R u65 Z428 65)⟩,⟨Z1368,(R Z5357 u100 100),Z1368,Z1368⟩,⟨(R Z2264 u12 12),Z5980,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3373,Z6892,Z3373,Z3373⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5007,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6256,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3647,Z7016,Z3647,Z3647⟩⟩,⟨⟨(R Z941 u3 3),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5676 u100 100),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6542,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3840,Z7228,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4472 u100 100),(R Z7471 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1207 u8 8) u23 23) u32 32),Z5258,(R (R (R Z1207 u8 8) u23 23) u32 32),(R (R (R Z1207 u8 8) u23 23) u32 32)⟩,⟨Z2173,Z5812,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6805,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4698,Z7714,(R u76 Z478 76)⟩,⟨Z1393,Z5388,Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),Z6020,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3498,(R Z6917 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5040,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z1723,(R Z5525 u100 100),Z1723,Z1723⟩,⟨(R u121 Z2544 121),(R Z6322 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3694,Z7059,Z3694,Z3694⟩⟩,⟨⟨Z982,(R Z5148 u84 84),Z982,Z982⟩,⟨Z1923,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1923,Z1923⟩,⟨Z2769,Z6644,Z2769,Z2769⟩,⟨Z4064,Z7274,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4160 u84 84),Z7324,(R u65 Z26 65)⟩,⟨Z1070,(R Z5174 u84 84),Z1070,Z1070⟩,⟨(R u71 Z2018 71),Z5741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2854,Z6736,Z2854,Z2854⟩⟩,⟨⟨Z297,(R (R Z4550 u63 63) u127 127),Z7524,Z297⟩,⟨(R u121 Z1277 121),Z5296,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,Z5848,Z2221,Z2221⟩,⟨(R Z3120 u128 128),Z6840,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4925 u100 100),Z7800,(R u76 Z582 76)⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨(R u126 Z2386 126),Z6132,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3563,(R Z6943 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z859,(R (R (R Z5072 u63 63) u84 84) u127 127),Z859,Z859⟩,⟨Z1765,(R (R Z5571 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2625,Z6406,Z2625,Z2625⟩,⟨Z3756,Z7108,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4246,(R Z7399 u80 80),(R u1 Z42 1)⟩,⟨Z1105,Z5194,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z2917 116),Z6760,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z387,Z4602,Z7582,Z387⟩,⟨(R Z1337 u94 94),Z5322,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2241,(R (R Z5872 u63 63) u127 127),Z2241,Z2241⟩,⟨Z3321,Z6870,Z3321,Z3321⟩⟩,⟨⟨Z635,(R (R Z4965 u63 63) u127 127),Z635,Z635⟩,⟨(R u15 Z1565 15),Z5469,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6206,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3594,Z6974,Z3594,Z3594⟩⟩,⟨⟨Z909,(R Z5098 u84 84),Z909,Z909⟩,⟨Z1820,(R Z5660 u100 100),Z1820,Z1820⟩,⟨(R u116 Z2649 116),Z6468,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3808,(R Z7194 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4342,(R Z7440 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),Z5226,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z5786,Z2145,Z2145⟩,⟨(R u121 Z2956 121),(R Z6789 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,Z4662,Z7619,Z440⟩,⟨Z1375,Z5367,Z1375,Z1375⟩,⟨(R u76 Z2272 76),Z5988,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3413,Z6897,Z3413,Z3413⟩⟩,⟨⟨Z685,Z5019,Z685,Z685⟩,⟨(R u65 Z1689 65),Z5496,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6268,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3661,Z7031,Z3661,Z3661⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5131 u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1899,(R Z5685 u100 100),Z1899,Z1899⟩,⟨Z2735,Z6574,Z2735,Z2735⟩,⟨Z3859,Z7244,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4486 u100 100),Z7490,(R (R Z268 u5 5) u8 8)⟩,⟨(R u96 Z1222 96),Z5266,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2183,Z5821,Z2183,Z2183⟩,⟨(R u57 Z3022 57),Z6810,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4722,Z7744,(R u76 Z482 76)⟩,⟨Z1403,Z5397,Z1403,Z1403⟩,⟨Z2325,Z6038,Z2325,Z2325⟩,⟨Z3505,Z6921,Z3505,Z3505⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R (R Z5046 u63 63) u127 127),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1730,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1730,Z1730⟩,⟨(R u121 Z2551 121),(R Z6340 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3710,(R Z7068 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R Z993 u52 52),(R Z5152 u84 84),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u40 Z1937 40),Z5710,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z2803 126),Z6713,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z4086,(R Z7293 u80 80),Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4170 u84 84),Z7332,(R u65 Z30 65)⟩,⟨Z1075,(R Z5179 u84 84),Z1075,Z1075⟩,⟨(R u71 Z2023 71),(R (R Z5749 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2863,Z6741,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z321 71),Z4564,Z7539,(R u71 Z321 71)⟩,⟨Z1288,(R (R Z5306 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2225,(R (R Z5852 u63 63) u127 127),Z2225,Z2225⟩,⟨(R u126 Z3197 126),Z6845,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4936 u63 63) u127 127),Z7827,(R u76 Z592 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5451 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6154,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3569,Z6948,Z3569,Z3569⟩⟩,⟨⟨Z875,(R Z5079 u84 84),Z875,Z875⟩,⟨(R (R Z1790 u3 3) u39 39),Z5577,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R Z2634 u52 52),Z6416,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3776,Z7129,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4280,(R Z7408 u80 80),(R u65 Z63 65)⟩,⟨Z1114,Z5201,Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z5772,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),Z6766,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4618 u63 63) u127 127),Z7590,(R u1 Z396 1)⟩,⟨Z1346,(R (R Z5326 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2245,Z5962,Z2245,Z2245⟩,⟨Z3337,Z6884,Z3337,Z3337⟩⟩,⟨⟨(R Z649 u79 79),Z4977,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1590,Z5474,Z1590,Z1590⟩,⟨(R u40 Z2459 40),Z6232,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3620,Z6993,Z3620,Z3620⟩⟩,⟨⟨(R Z913 u84 84),(R Z5104 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,(R Z5665 u100 100),Z1827,Z1827⟩,⟨(R u116 Z2694 116),Z6502,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3823,Z7203,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4362,(R Z7453 u80 80),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u71 Z1172 71),(R (R Z5234 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2160 u58 58),(R (R Z5795 u63 63) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2960 121),Z6794,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4672 u63 63) u127 127),Z7649,(R Z461 u12 12)⟩,⟨Z1381,Z5375,Z1381,Z1381⟩,⟨(R u76 Z2281 76),Z5998,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3456,(R Z6902 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5023,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1698 65),Z5504,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z6292,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3671,Z7045,Z3671,Z3671⟩⟩,⟨⟨Z969,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),Z969,Z969⟩,⟨Z1905,(R Z5691 u100 100),Z1905,Z1905⟩,⟨(R (R Z2743 u54 54) u61 61),Z6602,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3863,Z7257,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z284,(R Z4500 u100 100),Z7495,Z284⟩,⟨(R Z1231 u84 84),Z5271,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2188,Z5828,Z2188,Z2188⟩,⟨(R u121 Z3046 121),Z6815,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R (R Z4732 u63 63) u127 127),Z7750,Z493⟩,⟨(R (R Z1419 u12 12) u32 32),Z5405,(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2334,Z6046,Z2334,Z2334⟩,⟨Z3519,Z6925,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5050 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R (R Z5541 u63 63) u127 127),Z1744,Z1744⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6354,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3716,(R Z7073 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1957,(R (R Z5716 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u126 Z2812 126),Z6717,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4096,(R Z7298 u80 80),Z4096,Z4096⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41254 ok41254)
