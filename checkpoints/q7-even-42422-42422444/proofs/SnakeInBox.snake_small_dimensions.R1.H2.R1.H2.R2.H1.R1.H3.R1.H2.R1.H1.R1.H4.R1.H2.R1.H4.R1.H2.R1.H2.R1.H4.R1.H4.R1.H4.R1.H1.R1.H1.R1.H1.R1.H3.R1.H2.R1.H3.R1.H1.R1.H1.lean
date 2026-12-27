import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s25778 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131948911853575) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 125351036895284) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448525) (lf 936838887815643172) (lf 14027448525) (lf 14027448525)) (lf 62129856716849)) (node (node (lf 1269899) (lf 17046683702) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 8486511200076538052698) (lf 12550824083) (lf 12550824083)) (lf 9076798001593970114710) (lf 1720444884563640414)) (node (node (lf 14161240211) (lf 102258474123292) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 5534689831825006821388) (lf 4765294659) (lf 4765294659)) (lf 140202699612367) (lf 3162411)) (node (node (lf 12819095707) (lf 1080990361923141660) (lf 12819095707) (lf 12819095707)) (node (lf 15638143113) (lf 765693303735009300) (lf 15638143113) (lf 15638143113)) (lf 128108608643271) (lf 3473761))) (node (node (node (lf 1597573) (lf 442396) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 1080969471201902644) (lf 12550774955) (lf 12550774955)) (node (lf 14295916739) (lf 909828290939273254) (lf 14295916739) (lf 14295916739)) (lf 2023669)) (node (node (lf 253969) (lf 136353669906516) (lf 253969) (lf 253969)) (node (lf 105015911211163) (lf 5903588682303826657288) (lf 105015911211163) (lf 105015911211163)) (lf 136904298930389) (lf 3383707)) (node (node (lf 47832447049751) (lf 117653515976732) (lf 47832447049751) (lf 47832447049751)) (node (lf 55531042086981) (lf 666609718046916620) (lf 55531042086981) (lf 55531042086981)) (lf 123710025212113) (lf 3350935)) (node (node (lf 1008911880453079184) (lf 136347495333928) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1679437) (lf 8191048005539336503318) (lf 1679437) (lf 1679437)) (lf 66528037642343) (lf 3244399))) (node (node (node (lf 4630618117) (lf 15033172008) (lf 4630618117) (lf 4630618117)) (node (lf 129753983303820) (lf 1117024657037197364) (lf 129753983303820) (lf 129753983303820)) (node (lf 119311307415701) (lf 936842186350526506) (lf 119311307415701) (lf 119311307415701)) (lf 8121147479)) (node (node (lf 1695919) (lf 126459138850916) (lf 1695919) (lf 1695919)) (node (lf 368669) (lf 675614714117668872) (lf 368669) (lf 368669)) (lf 999920078253867162) (lf 3326223)) (node (node (lf 85232590957989897410068490) (lf 954868679756480540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377247941) (lf 8560027917512914272268) (lf 125908377247941) (lf 125908377247941)) (lf 1876195) (lf 3342667)) (node (node (lf 12013887651) (lf 1144039658134208552) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301325) (lf 6125057707475405668378) (lf 121510062301325) (lf 121510062301325)) (lf 16175145189) (lf 3375481))) (node (node (node (lf 1122439) (lf 14227767348) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 8855464078357723643962) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748167) (lf 7969930297422576746566) (lf 119311441748167) (lf 119311441748167)) (lf 206716307161192)) (node (node (lf 10805715081) (lf 136347495235612) (lf 10805715081) (lf 10805715081)) (node (lf 140200551866543) (lf 747672308155727880) (lf 140200551866543) (lf 140200551866543)) (lf 69825498701903) (lf 3326235)) (node (node (lf 1302559) (lf 1080980466318344220) (lf 1302559) (lf 1302559)) (node (lf 13356277897) (lf 6051225691885624573972) (lf 13356277897) (lf 13356277897)) (lf 9003074085041039229092) (lf 3211609)) (node (node (lf 125355869642884) (lf 1144008871808237612) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 7674593220167616217120) (lf 7449731143) (lf 7449731143)) (lf 16175177933) (lf 1105948)))) (node (node (node (node (lf 548869) (lf 837764098019508268) (lf 548869) (lf 548869)) (node (lf 57727649128485) (lf 963872580610506804) (lf 57727649128485) (lf 57727649128485)) (node (lf 16174948557) (lf 855785095276511268) (lf 16174948557) (lf 16174948557)) (lf 1657386792259289136)) (node (node (lf 42334217805837) (lf 123158187999296) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307581975) (lf 9150612004428334268512) (lf 34638307581975) (lf 34638307581975)) (lf 66526963769431) (lf 17114775774)) (node (node (lf 46732801187861) (lf 117653515960348) (lf 46732801187861) (lf 46732801187861)) (node (lf 6644359235) (lf 6124985642184786214924) (lf 6644359235) (lf 6644359235)) (lf 9371954918371161194654) (lf 3178801)) (node (node (lf 14966841503) (lf 94561490010152) (lf 14966841503) (lf 14966841503)) (node (lf 1044953874766020744) (lf 999900282278887444) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 128108608413863) (lf 3391845))) (node (node (node (lf 1335435) (lf 14227767324) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1080976068271767604) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1044936279760633894) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 647199) (lf 125358687682646) (lf 647199) (lf 647199)) (node (lf 104466155389082) (lf 7674476113383164837896) (lf 104466155389082) (lf 104466155389082)) (lf 52232909840411) (lf 3260681)) (node (node (lf 10256777044239291965446) (lf 131948911968284) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11953940561512599404548) (lf 6051225687487578062860) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 123709890896033) (lf 3227973)) (node (node (lf 2617548835) (lf 125351036895272) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 747680004737122326) (lf 44535388872717) (lf 44535388872717)) (lf 62129454227497) (lf 3342703))) (node (node (node (lf 11074084997) (lf 116559775957036) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 1026932871938015286) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 999907975236206640) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523800631)) (node (node (lf 2214731789) (lf 139653412798566) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956063) (lf 7231817306008113594376) (lf 69823350956063) (lf 69823350956063)) (lf 15101305051) (lf 3277077)) (node (node (lf 981886983952621706) (lf 1026926274868150300) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12027664488512300269574) (lf 999876089398820876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15504007363) (lf 3244369)) (node (node (lf 29140078370853) (lf 94561624293420) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707800064226900869260) (lf 7674584209669826576410) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906463915) (lf 3473785))) (node (node (node (lf 1122313) (lf 15301640244) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 8412724220483030745172) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441649815) (lf 999907976310145094) (lf 119311441649815) (lf 119311441649815)) (lf 136905775325369)) (node (node (lf 1204243) (lf 837764092583575580) (lf 1204243) (lf 1204243)) (node (lf 1144019871287689374) (lf 8560036922513145774088) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 105785658228184424664186958) (lf 3277089)) (node (node (lf 6375612447) (lf 1026938369496236060) (lf 6375612447) (lf 6375612447)) (node (lf 15638143175) (lf 7969714097152671875092) (lf 15638143175) (lf 15638143175)) (lf 1892455) (lf 3359067)) (node (node (lf 88858040197222780681601030) (lf 9150422824656682041388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966989007) (lf 747687701318516772) (lf 14966989007) (lf 14966989007)) (lf 15906480301) (lf 425995)))) (node (node (node (node (lf 548875) (lf 1008922871206674443) (lf 548875) (lf 548875)) (node (lf 10920940888539839889416) (lf 1035930175722176564) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15101206673) (lf 828755801064947750) (lf 15101206673) (lf 15101206673)) (lf 16175136976)) (node (node (lf 81000834017453136398098442) (lf 126457528238156) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11437512784544503480342) (lf 9150621013826612281444) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1549304248956297302) (lf 3162371)) (node (node (lf 83418980840616371454885892) (lf 126450682724380) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15235326147) (lf 7010429357724455305228) (lf 15235326147) (lf 15235326147)) (lf 1843297) (lf 3309873)) (node (node (lf 10625612834976808796176) (lf 1026915279751708712) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12175202411205714526218) (lf 8191246162823429537812) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1108013067185963174) (lf 3539301))) (node (node (node (lf 7158066364012550996100) (lf 15301640220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288703013) (lf 1035947767908483124) (lf 3288703013) (lf 3288703013)) (node (lf 48933972254741) (lf 8191246172719034187814) (lf 48933972254741) (lf 48933972254741)) (lf 1728691)) (node (node (lf 1187975) (lf 123159932829786) (lf 1187975) (lf 1187975)) (node (lf 483381) (lf 6124985639985762959368) (lf 483381) (lf 483381)) (lf 122610379350219) (lf 3195149)) (node (node (lf 117657878806662) (lf 954865381221548060) (lf 117657878806662) (lf 117657878806662)) (node (lf 117111747289283) (lf 6125039685380314759180) (lf 117111747289283) (lf 117111747289283)) (lf 1013431976446263456) (lf 3211591)) (node (node (lf 6644097059) (lf 1080966172666970152) (lf 6644097059) (lf 6644097059)) (node (lf 130306155323595) (lf 891795194289455126) (lf 130306155323595) (lf 130306155323595)) (lf 13282196222757368004648) (lf 3457393))) (node (node (node (lf 13221601413) (lf 126455380754476) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 1144034160575987766) (lf 3154468903) (lf 3154468903)) (node (lf 48934106587207) (lf 118754638495792) (lf 48934106587207) (lf 48934106587207)) (lf 17114800375)) (node (node (lf 3288473609) (lf 3489988636) (lf 3288473609) (lf 3288473609)) (node (lf 69823216672799) (lf 6125057697579801018376) (lf 69823216672799) (lf 69823216672799)) (lf 15101305037) (lf 3227927)) (node (node (lf 2214830107) (lf 1144019866924613660) (lf 2214830107) (lf 2214830107)) (node (lf 98531217821735768159698950) (lf 936849886958714892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731139018789) (lf 3375445)) (node (node (lf 88255274414891845003001860) (lf 954857684640104492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436465227) (lf 6125057710773940551712) (lf 5436465227) (lf 5436465227)) (lf 15839346858) (lf 3416479))) (node (node (node (lf 1188972292462395396) (lf 17046683700) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 91880723694654925561987088) (lf 8486484176279750525014) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976533143) (lf 8560289168072744091736) (lf 122609976533143) (lf 122609976533143)) (lf 1121531563521802424)) (node (node (lf 10134659219) (lf 963864884028997660) (lf 10134659219) (lf 10134659219)) (node (lf 35738356162593) (lf 1044909887320358920) (lf 35738356162593) (lf 35738356162593)) (lf 105785658223678075989245982) (lf 3211559)) (node (node (lf 4228112407) (lf 1035947767908483100) (lf 4228112407) (lf 4228112407)) (node (lf 15638077637) (lf 7674584206371291693076) (lf 15638077637) (lf 15638077637)) (lf 57731273252903) (lf 3211615)) (node (node (lf 95668720124038) (lf 8486529189186280128556) (lf 95668720124038) (lf 95668720124038)) (node (lf 1712209) (lf 8560036937906308562980) (lf 1712209) (lf 1712209)) (lf 13503584177088541540398) (lf 14227767307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117024658312331376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 981890277923356724) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107603027) (lf 1044926379994775590) (lf 6107603027) (lf 6107603027)) (lf 974899)) (node (node (lf 918813498284261508) (lf 123159530176596) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1531963) (lf 1103463281961631756) (lf 1531963) (lf 1531963)) (lf 136903762043093) (lf 3252619)) (node (node (lf 116558232961156) (lf 102258474139676) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161633475) (lf 7674512144379207122956) (lf 14161633475) (lf 14161633475)) (lf 53332287299617) (lf 3359031)) (node (node (lf 123708011454609) (lf 3624304680) (lf 123708011454609) (lf 123708011454609)) (node (lf 14698520779) (lf 8191327227616722354196) (lf 14698520779) (lf 14698520779)) (lf 1908841) (lf 3457383))) (node (node (node (lf 2483101701) (lf 17046683676) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 1080989262411497524) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531272257522401300) (lf 8560289140584953397286) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007253)) (node (node (lf 1302667) (lf 126458870415456) (lf 1302667) (lf 1302667)) (node (lf 532525) (lf 8559955857719852957704) (lf 532525) (lf 532525)) (lf 122610245066955) (lf 3211535)) (node (node (lf 50031738724379) (lf 1026922976333217820) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758931077) (lf 7231862344203410636812) (lf 13758931077) (lf 13758931077)) (lf 6778806339) (lf 3342663)) (node (node (lf 15235063971) (lf 1026943867054456872) (lf 15235063971) (lf 15235063971)) (node (lf 121509793849485) (lf 8560226081394077073430) (lf 121509793849485) (lf 121509793849485)) (lf 136905372803303) (lf 3391859))) (node (node (node (lf 73735) (lf 442420) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 1144040757645852726) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 936859785516154954) (lf 47834326425623) (lf 47834326425623)) (lf 17114783959)) (node (node (lf 5436219409) (lf 123151745089564) (lf 5436219409) (lf 5436219409)) (node (lf 106115691405471) (lf 7305649318299359805448) (lf 106115691405471) (lf 106115691405471)) (lf 53332690034775) (lf 3162395)) (node (node (lf 18143888187405) (lf 963886874261880860) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 8560262104693537964044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1603338648727093284) (lf 3490133)) (node (node (lf 125355869642914) (lf 1026915279751774252) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 747685502295261216) (lf 5302214727) (lf 5302214727)) (lf 1941733) (lf 3441023))) (node (node (node (lf 221195) (lf 15033172022) (lf 221195) (lf 221195)) (node (lf 3959857203) (lf 9150611998930776129622) (lf 3959857203) (lf 3959857203)) (lf 8191327264458147414166) (lf 1941725)) (node (node (lf 10403111059) (lf 1035922479140667420) (lf 10403111059) (lf 10403111059)) (node (lf 106115624272032) (lf 7969885227341442498568) (lf 106115624272032) (lf 106115624272032)) (lf 140202833862871) (lf 3326247)) (node (node (lf 10805829783) (lf 1080987063388209180) (lf 10805829783) (lf 10805829783)) (node (lf 15637979273) (lf 747678905225494548) (lf 15637979273) (lf 15637979273)) (lf 108203214782563847118798918) (lf 3318163)) (node (node (lf 1035923583015338118) (lf 105557411676212) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502292496) (lf 8560054952304818077732) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 13503584176538181550126) (lf 3489890315))))) (node (node (node (node (node (lf 90117) (lf 131948911853579) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 139646432886836) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101206735) (lf 972867685371478052) (lf 15101206735) (lf 15101206735)) (lf 62129454063665)) (node (node (lf 1400971) (lf 116560715481146) (lf 1400971) (lf 1400971)) (node (lf 102266595197074) (lf 9371972930014716657754) (lf 102266595197074) (lf 102266595197074)) (lf 1777753) (lf 1720444884563640382)) (node (node (lf 7748434236364146507923) (lf 105557411659804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 5682263784414951669772) (lf 5033730115) (lf 5033730115)) (lf 140202699612319) (lf 3195179)) (node (node (lf 14966579355) (lf 1117019159478976540) (lf 14966579355) (lf 14966579355)) (node (lf 1044953874766020804) (lf 7674611227969055965204) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 128108608643239) (lf 3490145))) (node (node (node (lf 1204359) (lf 12482723868) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 1116998268757737524) (lf 12550791339) (lf 12550791339)) (node (lf 14295916691) (lf 936849888703545382) (lf 14295916691) (lf 14295916691)) (lf 2007267)) (node (node (lf 647185) (lf 139652204838996) (lf 647185) (lf 647185)) (node (lf 102816351084699) (lf 6051162634893771505672) (lf 102816351084699) (lf 102816351084699)) (lf 16711885013) (lf 3178761)) (node (node (lf 10256632915856606773254) (lf 123151745204252) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55530505150469) (lf 6051207673089068548108) (lf 55530505150469) (lf 55530505150469)) (lf 123710025212065) (lf 3547567)) (node (node (lf 1008911880453079184) (lf 139646432870440) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388921925) (lf 6125057705276382412822) (lf 44535388921925) (lf 44535388921925)) (lf 62129454243881) (lf 3260783))) (node (node (node (lf 4630683653) (lf 15301640232) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 1026922976333217846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 999892582073237546) (lf 121510330671253) (lf 121510330671253)) (lf 8121147447)) (node (node (lf 7600842271574581133446) (lf 131956697071716) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1564735) (lf 7969669054559328321544) (lf 1564735) (lf 1564735)) (lf 999920078253801626) (lf 3178773)) (node (node (lf 120409073901723) (lf 963875879145439260) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377182341) (lf 828753600296828940) (lf 125908377182341) (lf 125908377182341)) (lf 15369789635) (lf 3490125)) (node (node (lf 15235113123) (lf 1080990361923141672) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 738675004505620506) (lf 121509793800333) (lf 121509793800333)) (lf 16712016101) (lf 3408249))) (node (node (node (lf 1237127) (lf 14362001460) (lf 1237127) (lf 1237127)) (node (lf 35737416622125) (lf 9371972912422530613306) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610110881991) (lf 8560226107782356140102) (lf 122610110881991) (lf 122610110881991)) (lf 206716307161176)) (node (node (lf 14026940553) (lf 139646432772124) (lf 14026940553) (lf 14026940553)) (node (lf 140200551866527) (lf 828753600028393480) (lf 140200551866527) (lf 140200551866527)) (lf 69825498701855) (lf 3178785)) (node (node (lf 2214846491) (lf 1144030862041055260) (lf 2214846491) (lf 2214846491)) (node (lf 14564335815) (lf 6125012668180596998164) (lf 14564335815) (lf 14564335815)) (lf 9003056068993060733092) (lf 3227993)) (node (node (lf 56628003282983) (lf 1026915279751790636) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449862223) (lf 8560226086891635212320) (lf 7449862223) (lf 7449862223)) (lf 16175177901) (lf 229387)))) (node (node (node (node (lf 155655) (lf 1026915282369413164) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 981886979388424244) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432081) (lf 999900283352629284) (lf 14027432081) (lf 14027432081)) (lf 132506990739664)) (node (node (lf 80999653353768227677749252) (lf 116561923440716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437260579116744491030) (lf 9371972933313251541088) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 66526963769429) (lf 17114775742)) (node (node (lf 10182836931262867980292) (lf 119852807651356) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 13356277955) (lf 6272559594774731063308) (lf 13356277955) (lf 13356277955)) (lf 9371954918371161129118) (lf 3211569)) (node (node (lf 1318945) (lf 94561624227880) (lf 1318945) (lf 1318945)) (node (lf 1044953874766004360) (lf 7453367392674450538516) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 127008828350631) (lf 3424613))) (node (node (node (lf 1335443) (lf 14362001436) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 1035944469373550644) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 101166210727974) (lf 14698569875) (lf 14698569875)) (lf 2023603)) (node (node (lf 647215) (lf 126458199326806) (lf 647215) (lf 647215)) (node (lf 102816283967642) (lf 5682263782215928414216) (lf 102816283967642) (lf 102816283967642)) (lf 1558297154224275530) (lf 3293449)) (node (node (lf 84023517546408279781031942) (lf 139646432886812) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953940565910645915652) (lf 6125012663782550487052) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 123709622460577) (lf 3260741)) (node (node (lf 2885984291) (lf 131948911968296) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920055308) (lf 828753600967917590) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 66527500738601) (lf 3375473))) (node (node (node (lf 13221568645) (lf 117659287601196) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 1144030862041055286) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 972891874627551280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986798679)) (node (node (lf 3288473613) (lf 136355548954736) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705591) (lf 6051252706886319079432) (lf 69823216705591) (lf 69823216705591)) (lf 14832853205) (lf 3326229)) (node (node (lf 8043618172539877081226) (lf 1035933474257109020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12027736546106338197510) (lf 1044912086343614476) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1859779) (lf 3260753)) (node (node (lf 55528357437477) (lf 837764092583641132) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854107422429315212) (lf 828753601236353050) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15235375275) (lf 3506553))) (node (node (node (lf 9740061023700435124228) (lf 15435874356) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695672361) (lf 8855464092651374805076) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 8560262142076933308496) (lf 122609976631495) (lf 122609976631495)) (lf 136904835801273)) (node (node (lf 1543675923) (lf 864785690750451740) (lf 1543675923) (lf 1543675923)) (node (lf 1144019871287591070) (lf 101164196954120) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 105784551419033653416149022) (lf 3326241)) (node (node (lf 2080595991) (lf 1035945568885194780) (lf 2080595991) (lf 2080595991)) (node (lf 14564253833) (lf 6125057704176870785044) (lf 14564253833) (lf 14564253833)) (lf 61029942616163) (lf 3391835)) (node (node (lf 88859811084653856798556166) (lf 8486457131592242069548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 828753601907441700) (lf 13893198023) (lf 13893198023)) (lf 69826572574823) (lf 1138740)))) (node (node (node (node (lf 286739) (lf 1117015860944044043) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1080966172666970164) (lf 1400875) (lf 1400875)) (node (lf 16174948497) (lf 101166210220070) (lf 16174948497) (lf 16174948497)) (lf 132506990739664)) (node (node (lf 112711552868493) (lf 131955086458956) (lf 112711552868493) (lf 112711552868493)) (node (lf 1573049) (lf 9150666049822886068324) (lf 1573049) (lf 1573049)) (lf 1549304248956297300) (lf 3187075)) (node (node (lf 10000416900) (lf 131948911951900) (lf 10000416900) (lf 10000416900)) (node (lf 13624729795) (lf 7231790286609372577804) (lf 13624729795) (lf 13624729795)) (lf 53332690018385) (lf 3391797)) (node (node (lf 10625756950164884652048) (lf 1035922479140667432) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12175256455500754599946) (lf 7674755343157132083220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1044962122311188646) (lf 3359079))) (node (node (node (lf 1089541) (lf 15435874332) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1080983764853276724) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 7969930279830390702118) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1108019663920054450)) (node (node (lf 1302673) (lf 125358956118106) (lf 1302673) (lf 1302673)) (node (lf 483373) (lf 666607514862911496) (lf 483373) (lf 483373)) (lf 122610379350171) (lf 3244301)) (node (node (lf 117658348609670) (lf 963872580610506780) (lf 117658348609670) (lf 117658348609670)) (node (lf 125907840311491) (lf 7231844329804901122060) (lf 125907840311491) (lf 125907840311491)) (lf 1013430876934635680) (lf 3227975)) (node (node (lf 11208532131) (lf 1080980466318344232) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 999881586956959766) (lf 114912724082829) (lf 114912724082829)) (lf 13282196226605860044840) (lf 3482023))) (node (node (node (lf 11074183301) (lf 131952938975276) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 1026943867054456886) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 909834889216999492) (lf 52232775721031) (lf 52232775721031)) (lf 16712130791)) (node (node (lf 5435957257) (lf 112155286634524) (lf 5435957257) (lf 5435957257)) (node (lf 96111964126363120197550110) (lf 738665108900970504) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14832804045) (lf 3277079)) (node (node (lf 15944730714125) (lf 1026932871938015260) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430101703) (lf 7969903243938975268876) (lf 14430101703) (lf 14430101703)) (lf 1603338648727339076) (lf 3391829)) (node (node (lf 125905692565667) (lf 963864884029063212) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 738678303040503840) (lf 5436465223) (lf 5436465223)) (lf 129757540335786) (lf 3359103))) (node (node (node (lf 1188972292932182022) (lf 13690830902) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 91882494582086001678942224) (lf 8412724221582542372950) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653068439) (lf 1044957166723465310) (lf 135804653068439) (lf 135804653068439)) (lf 9187586568371679461560)) (node (node (lf 10403094675) (lf 981879282806915100) (lf 10403094675) (lf 10403094675)) (node (lf 106115691389089) (lf 1044936277747367944) (lf 106115691389089) (lf 106115691389089)) (lf 123710025195735) (lf 3227943)) (node (node (lf 6375596055) (lf 1080983764853276700) (lf 6375596055) (lf 6375596055)) (node (lf 14027366537) (lf 7969732111551181389844) (lf 14027366537) (lf 14027366537)) (lf 61029808365639) (lf 3244383)) (node (node (lf 1035923583015338118) (lf 9371972904725949218860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434573) (lf 7231889378995314442276) (lf 62127843434573) (lf 62127843434573)) (lf 13503521126143398363182) (lf 15033171975)))) (node (node (node (node (lf 1138821) (lf 327708) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 1008911876090232884) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 855785095410728998) (lf 6107619411) (lf 6107619411)) (lf 811091)) (node (node (lf 7527046280383705464964) (lf 125358553464916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638576050203) (lf 134702523793446) (lf 34638576050203) (lf 34638576050203)) (lf 136904298930391) (lf 3318163)) (node (node (lf 116558232961156) (lf 105557411676188) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 7969660049559096819724) (lf 15235375299) (lf 15235375299)) (lf 1585320401457315920) (lf 3424567)) (node (node (lf 105563922088080) (lf 125351036878888) (lf 105563922088080) (lf 105563922088080)) (node (lf 14698537163) (lf 8560262109091584475156) (lf 14698537163) (lf 14698537163)) (lf 62129454243941) (lf 3309929))) (node (node (node (lf 4630585349) (lf 11543085096) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 1117018059967332404) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530389) (lf 999890384124100646) (lf 119311307530389) (lf 119311307530389)) (lf 2023543)) (node (node (lf 1433739) (lf 131956428636256) (lf 1433739) (lf 1433739)) (node (lf 532509) (lf 666607519023661064) (lf 532509) (lf 532509)) (lf 122610245066907) (lf 3244303)) (node (node (lf 85231410240267290920763402) (lf 1035930175722176540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369674949) (lf 7453223273088327909388) (lf 15369674949) (lf 15369674949)) (lf 6778806307) (lf 3162443)) (node (node (lf 11476983971) (lf 1035953265466703912) (lf 11476983971) (lf 11476983971)) (node (lf 130305886871693) (lf 8560262110191096102934) (lf 130305886871693) (lf 130305886871693)) (lf 16175145191) (lf 3424627))) (node (node (node (lf 188423) (lf 12482723892) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 8412634134196832010298) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 7969930296323065118788) (lf 52232641372183) (lf 52232641372183)) (lf 16577781975)) (node (node (lf 9731940489) (lf 125351036780572) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117051) (lf 7453223270889304653832) (lf 140200686117051) (lf 140200686117051)) (lf 69825498701915) (lf 3195163)) (node (node (lf 2214830101) (lf 981901273039798300) (lf 2214830101) (lf 2214830101)) (node (lf 14027382981) (lf 6051207677487115059220) (lf 14027382981) (lf 14027382981)) (lf 128108474179749) (lf 3359063)) (node (node (lf 1026915284114751620) (lf 1035922479140732972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 828753601639006240) (lf 6375989323) (lf 6375989323)) (lf 1941709) (lf 3473791))) (node (node (node (lf 352267) (lf 15301640246) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 9371972927815693402198) (lf 3959873587) (lf 3959873587)) (lf 9076798002144061571222) (lf 16376496348)) (node (node (lf 12013723795) (lf 1080958476085461020) (lf 12013723795) (lf 12013723795)) (node (lf 12953567392) (lf 7674755336560062316552) (lf 12953567392) (lf 12953567392)) (lf 140202833862863) (lf 3408169)) (node (node (lf 12819112095) (lf 1144037459110920220) (lf 12819112095) (lf 12819112095)) (node (lf 15638143185) (lf 828753600833699860) (lf 15638143185) (lf 15638143185)) (lf 108203214782563847118798886) (lf 3342687)) (node (node (lf 26940786663461) (lf 116553870131252) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716465226540220432) (lf 101166076002340) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1974385) (lf 139646432673799))))) (node (node (node (node (node (lf 155653) (lf 136348770959400) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 864793387331960884) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 999889283538354212) (lf 16174948559) (lf 16174948559)) (lf 1657386792662138960)) (node (node (lf 1663115) (lf 123157785346106) (lf 1663115) (lf 1663115)) (node (lf 3557072917) (lf 9371981937213971415130) (lf 3557072917) (lf 3557072917)) (lf 53332287348821) (lf 1720444884563509310)) (node (node (lf 1220629) (lf 112155286732828) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 5903624713299868942348) (lf 5033746499) (lf 5033746499)) (lf 9371954918371161194702) (lf 3244331)) (node (node (lf 12819095703) (lf 1144040757645852700) (lf 12819095703) (lf 12819095703)) (node (lf 972891882010476680) (lf 765693307895758868) (lf 972891882010476680) (lf 972891882010476680)) (lf 135805324288199) (lf 3514795))) (node (node (node (lf 1335431) (lf 12885426204) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 1144019866924613684) (lf 12550758563) (lf 12550758563)) (node (lf 14698602707) (lf 972878685722574886) (lf 14698602707) (lf 14698602707)) (lf 2007219)) (node (node (lf 385035) (lf 119861129461846) (lf 385035) (lf 385035)) (node (lf 104466155454634) (lf 7231754255613330292744) (lf 104466155454634) (lf 104466155454634)) (lf 16711950553) (lf 3211529)) (node (node (lf 10256777031044682629126) (lf 125351036895260) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11953940565911115702338) (lf 6272568601973985820684) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 123710025179297) (lf 3178821)) (node (node (lf 123158188531856) (lf 102258474139688) (lf 123158188531856) (lf 123158188531856)) (node (lf 44535388921869) (lf 6272631657866327261206) (lf 44535388921869) (lf 44535388921869)) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 9463472261) (lf 16107044904) (lf 9463472261) (lf 9463472261)) (node (lf 129753983254668) (lf 1035930175722176566) (lf 129753983254668) (lf 129753983254668)) (node (lf 9003002018649834406084) (lf 1044928579018031146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800679)) (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (node (lf 35738356244535) (lf 5903651732698609958920) (lf 35738356244535) (lf 35738356244535)) (lf 990912328639266970) (lf 3195157)) (node (node (lf 837756402512576650) (lf 981890277923356700) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670172895966150788) (lf 8191120057635816423436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369789603) (lf 3178833)) (node (node (lf 1351717) (lf 1117019159478976552) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 7231862351899992031258) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16712081641) (lf 3424633))) (node (node (node (lf 1368199) (lf 14630469684) (lf 1368199) (lf 1368199)) (node (lf 35737416622121) (lf 9371972922318135263308) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610110881943) (lf 8560262136579375169606) (lf 122610110881943) (lf 122610110881943)) (lf 206716307046488)) (node (node (lf 14027071633) (lf 94561490010140) (lf 14027071633) (lf 14027071633)) (node (lf 864796144299262110) (lf 7305658325498614562824) (lf 864796144299262110) (lf 864796144299262110)) (lf 69825364451415) (lf 3211553)) (node (node (lf 2214846487) (lf 981902372551442460) (lf 2214846487) (lf 2214846487)) (node (lf 15638077639) (lf 6051252713483388846100) (lf 15638077639) (lf 15638077639)) (lf 9003074083391570215076) (lf 3277145)) (node (node (lf 56628540153895) (lf 1035922479140749356) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448523) (lf 8560262115688654241824) (lf 14027448523) (lf 14027448523)) (lf 15906676941) (lf 425991)))) (node (node (node (node (lf 155659) (lf 1080958477897957420) (lf 155659) (lf 155659)) (node (lf 57727649128457) (lf 1008908577555300404) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353741) (lf 8560172045895129923620) (lf 132506252353741) (lf 132506252353741)) (lf 16175169768)) (node (node (lf 81000833945388945089052676) (lf 123158993305676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578662) (lf 9371981940512506298464) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1549291054346977364) (lf 140204243140798)) (node (node (lf 10182981046450943836164) (lf 123151745187868) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13624713411) (lf 666609713886167052) (lf 13624713411) (lf 13624713411)) (lf 9371954918370892693662) (lf 3244337)) (node (node (lf 35736342749213) (lf 918828887084204072) (lf 35736342749213) (lf 35736342749213)) (node (lf 1663051) (lf 7674728321559367811092) (lf 1663051) (lf 1663051)) (lf 135805189808295) (lf 3457381))) (node (node (node (lf 1597587) (lf 14630469660) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 1080980466318344244) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043744303020015894674) (lf 7969876236634862157862) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859795)) (node (node (lf 81605370723245044590002182) (lf 136353804124246) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 855786745484361882) (lf 5903624711100845686792) (lf 855786745484361882) (lf 855786745484361882)) (lf 1558297154224275482) (lf 3326217)) (node (node (lf 86871553228934) (lf 864793387331960860) (lf 86871553228934) (lf 86871553228934)) (node (lf 14295802051) (lf 7453178237092054122508) (lf 14295802051) (lf 14295802051)) (lf 1013431976714764496) (lf 3342661)) (node (node (lf 2886000675) (lf 1026922976333217832) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 7969741119849947774998) (lf 114912724082885) (lf 114912724082885)) (lf 66528037642281) (lf 3408241))) (node (node (node (lf 10000375941) (lf 123156845821996) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 1026938369496236086) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834291348) (lf 999917870841004080) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986798647)) (node (node (lf 5435957261) (lf 139654083887216) (lf 5435957261) (lf 5435957261)) (node (lf 69823216705567) (lf 6125039683181291503624) (lf 69823216705567) (lf 69823216705567)) (lf 14832853197) (lf 3162391)) (node (node (lf 18143888236565) (lf 1080969471201902620) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736550504384708614) (lf 882806691430170636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1859747) (lf 3293521)) (node (node (lf 55528894308389) (lf 864785690750517292) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854109071898083468) (lf 7231871359099246788634) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15839543498) (lf 3187075))) (node (node (node (lf 1188959098322862084) (lf 16107044916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62126769446953) (lf 9150611997831264501844) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631447) (lf 972891876104011856) (lf 122609976631447) (lf 122609976631447)) (lf 1121531563521933528)) (node (node (lf 1812111379) (lf 918828887084204060) (lf 1812111379) (lf 1812111379)) (node (lf 1144019321196232862) (lf 891787497708060680) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 105785658228184424664121374) (lf 3227941)) (node (node (lf 4228112411) (lf 1144031961552699420) (lf 4228112411) (lf 4228112411)) (node (lf 15637995657) (lf 738671705970737172) (lf 15637995657) (lf 15637995657)) (lf 61029942616135) (lf 3440987)) (node (node (lf 88859811120685952419553286) (lf 8412724198492798189612) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972619) (lf 7305658340891777351716) (lf 14966972619) (lf 14966972619)) (lf 62129856897103) (lf 12885426183)))) (node (node (node (node (lf 548883) (lf 1117018061242564708) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 1116994970222805044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8855446076609906966672) (lf 891803990382477350) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 974947)) (node (node (lf 112711552835717) (lf 139651667968076) (lf 112711552835717) (lf 112711552835717)) (node (lf 2031801) (lf 9372026978707803340900) (lf 2031801) (lf 2031801)) (lf 123709622509781) (lf 3195139)) (node (node (lf 116558232961156) (lf 136347495333916) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161600707) (lf 7305577262904345001996) (lf 14161600707) (lf 14161600707)) (lf 53332690018337) (lf 3473717)) (node (node (lf 87046201075363972919820304) (lf 1080958476085461032) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13893214411) (lf 7969930269934786052116) (lf 13893214411) (lf 13893214411)) (lf 1108013067185733798) (lf 3408231))) (node (node (node (lf 872488965) (lf 16107044892) (lf 872488965) (lf 872488965)) (node (lf 3288702989) (lf 1035951066443415604) (lf 3288702989) (lf 3288702989)) (node (lf 1531272257522515988) (lf 8191327237512327004198) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2040053)) (node (node (lf 1433745) (lf 139652607492186) (lf 1433745) (lf 1433745)) (node (lf 483357) (lf 7674512142180183867400) (lf 483357) (lf 483357)) (lf 121510733439131) (lf 3326221)) (node (node (lf 963857191810515078) (lf 981886979388424220) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14295867589) (lf 7453205258689818394636) (lf 14295867589) (lf 14295867589)) (lf 1859683) (lf 3260743)) (node (node (lf 11476967587) (lf 1080981565829988392) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849541) (lf 8191210135125922136086) (lf 121509793849541) (lf 121509793849541)) (lf 136904835916005) (lf 3506545))) (node (node (node (lf 13221666949) (lf 136350985551916) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 1080989262411497526) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 936856486981271620) (lf 52232775720983) (lf 52232775720983)) (lf 16712130775)) (node (node (lf 3288604689) (lf 116553870016540) (lf 3288604689) (lf 3288604689)) (node (lf 96114251522628260181950494) (lf 828752500516749320) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1008927827197329612) (lf 3293463)) (node (node (lf 1946378261) (lf 1035940071326973980) (lf 1946378261) (lf 1946378261)) (node (lf 15503843527) (lf 7969930265536739541004) (lf 15503843527) (lf 15503843527)) (lf 1603338648727339044) (lf 3424597)) (node (node (lf 125905692565637) (lf 981879282806980652) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 7231862355198526914592) (lf 6376005711) (lf 6376005711)) (lf 15168258218) (lf 3383707))) (node (node (node (lf 79174032212100) (lf 14227767350) (lf 79174032212100) (lf 79174032212100)) (node (lf 91882494649641645491159056) (lf 8486511197877514797142) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 135804116066455) (lf 1121530463204868280)) (node (node (lf 12013707411) (lf 1008900880973791260) (lf 12013707411) (lf 12013707411)) (node (lf 106115624272032) (lf 7453367386077380771848) (lf 106115624272032) (lf 106115624272032)) (lf 123710025195727) (lf 3260711)) (node (node (lf 6375858207) (lf 1026943867054456860) (lf 6375858207) (lf 6375858207)) (node (lf 15638143173) (lf 8191093040436098662420) (lf 15638143173) (lf 15638143173)) (lf 65428391780423) (lf 3277151)) (node (node (lf 126455045701766) (lf 8855473077860397006892) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192781) (lf 7674611236765148987428) (lf 62128917192781) (lf 62128917192781)) (lf 13503584177088541343790) (lf 15435874315)))) (node (node (node (node (lf 1204357) (lf 11543085084) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 1026926274868150324) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 882806693175001126) (lf 14430150867) (lf 14430150867)) (lf 811059)) (node (node (lf 918828891648401546) (lf 126458065109076) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015911276715) (lf 5460866824533992112136) (lf 105015911276715) (lf 105015911276715)) (lf 16711885015) (lf 3350935)) (node (node (lf 14228299908) (lf 112155286749212) (lf 14228299908) (lf 14228299908)) (node (lf 1613893) (lf 8191020978444014092300) (lf 1613893) (lf 1613893)) (lf 1585320401457315872) (lf 3244351)) (node (node (lf 123156108132496) (lf 126450682724392) (lf 123156108132496) (lf 123156108132496)) (node (lf 14698504387) (lf 1044916484793237524) (lf 14698504387) (lf 14698504387)) (lf 66527500755045) (lf 3342697))) (node (node (node (lf 1409392645) (lf 426024) (lf 1409392645) (lf 1409392645)) (node (lf 95119165653132) (lf 1144039658134208564) (lf 95119165653132) (lf 95119165653132)) (node (lf 117112149942421) (lf 1044926380397887526) (lf 117112149942421) (lf 117112149942421)) (lf 8523817079)) (node (node (lf 1433759) (lf 136354475212896) (lf 1433759) (lf 1433759)) (node (lf 434221) (lf 6051207670890045292552) (lf 434221) (lf 434221)) (lf 122610245001371) (lf 3260687)) (node (node (lf 85232590831888008332066826) (lf 1080966172666970140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295801989) (lf 7674584201973245181964) (lf 14295801989) (lf 14295801989)) (lf 6913024035) (lf 3195211)) (node (node (lf 12013854883) (lf 1080989262411497512) (lf 12013854883) (lf 12013854883)) (node (lf 130306155323589) (lf 6051252716781923729434) (lf 130306155323589) (lf 130306155323589)) (lf 16712016103) (lf 3506547))) (node (node (node (lf 319495) (lf 12885426228) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 8412679170193105797178) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 8191327254005001420868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2039929)) (node (node (lf 10805715085) (lf 126450682626076) (lf 10805715085) (lf 10805715085)) (node (lf 140200686117039) (lf 7969732104954111623176) (lf 140200686117039) (lf 140200686117039)) (lf 69825498701911) (lf 3244315)) (node (node (lf 2214830093) (lf 1008922871206674460) (lf 2214830093) (lf 2214830093)) (node (lf 14564253893) (lf 7305586274501646270484) (lf 14564253893) (lf 14564253893)) (lf 130307497435301) (lf 3408215)) (node (node (lf 125355399856260) (lf 1080958476085526572) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 7231871362397781671968) (lf 7449731147) (lf 7449731147)) (lf 1941677) (lf 3506559))) (node (node (node (lf 614411) (lf 15435874358) (lf 614411) (lf 614411)) (node (lf 3691405331) (lf 9371981935014948159574) (lf 3691405331) (lf 3691405331)) (lf 9076770979996205891734) (lf 2089087)) (node (node (lf 14161207443) (lf 1144008871808172060) (lf 14161207443) (lf 14161207443)) (node (lf 12953518240) (lf 7969930263337716285448) (lf 12953518240) (lf 12953518240)) (lf 140202699612375) (lf 3457321)) (node (node (lf 14966595743) (lf 1035953265466703900) (lf 14966595743) (lf 14966595743)) (node (lf 14564335753) (lf 8191102047635353419796) (lf 14564335753) (lf 14564335753)) (lf 108203214755541699262988326) (lf 3408225)) (node (node (lf 22542605918217) (lf 117653515976756) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716473473078771728) (lf 882795691481890852) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129856913489) (lf 139646432673803))))) (node (node (node (node (node (lf 286725) (lf 94567328546860) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 954865381221548084) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206733) (lf 1044925280483147812) (lf 15101206733) (lf 15101206733)) (lf 1657386792662138928)) (node (node (lf 1155085) (lf 126456320278586) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 8855464099248444571744) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 66526426882133) (lf 140204310257855)) (node (node (lf 46731190509587) (lf 116553870114844) (lf 46731190509587) (lf 46731190509587)) (node (lf 5570617411) (lf 6051198665889813790732) (lf 5570617411) (lf 5570617411)) (lf 8265145767599913156766) (lf 3309867)) (node (node (lf 14966579351) (lf 1144046255204073500) (lf 14966579351) (lf 14966579351)) (node (lf 1044953874094915720) (lf 1044916484390125588) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 135805324288167) (lf 3375461))) (node (node (node (lf 1204363) (lf 13690830876) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 1035940071326974004) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134467) (lf 999900283486847014) (lf 14430134467) (lf 14430134467)) (lf 2023651)) (node (node (lf 385055) (lf 123159664394326) (lf 385055) (lf 385055)) (node (lf 104466155454618) (lf 7453115184498247565320) (lf 104466155454618) (lf 104466155454618)) (lf 1794139) (lf 3227913)) (node (node (lf 10256777044238822162438) (lf 126450682740764) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11953868503918561476612) (lf 675616913140924428) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 123710025113761) (lf 3195205)) (node (node (lf 1335331) (lf 117653515976744) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 738672805482364950) (lf 42336231399437) (lf 42336231399437)) (lf 66528037642341) (lf 3309935))) (node (node (node (lf 10000343173) (lf 11543150636) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 963882476215304246) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 127555697705008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523800663)) (node (node (lf 1140957193) (lf 131956831289446) (lf 1140957193) (lf 1140957193)) (node (lf 35738356211759) (lf 6051225685288554807304) (lf 35738356211759) (lf 35738356211759)) (lf 999919527894007962) (lf 3227925)) (node (node (lf 981871590588432522) (lf 1008911876090232860) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1630279) (lf 8560054939110678544396) (lf 1630279) (lf 1630279)) (lf 1892579) (lf 3211601)) (node (node (lf 55528357404707) (lf 1117024657037197352) (lf 55528357404707) (lf 55528357404707)) (node (lf 8117504253868195217548) (lf 7453223280784909303834) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906660555) (lf 3449251))) (node (node (node (lf 1630343) (lf 15033172020) (lf 1630343) (lf 1630343)) (node (lf 62125695688745) (lf 8412679184486756958292) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415303) (lf 8560289158177139441734) (lf 135804250415303) (lf 135804250415303)) (lf 136905775456441)) (node (node (lf 936836693155217544) (lf 94561624227868) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1144019871287689390) (lf 7969741112153366380552) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 69825364418591) (lf 3244321)) (node (node (lf 4228128799) (lf 1008923970718318620) (lf 4228128799) (lf 4228128799)) (node (lf 14027382921) (lf 6125039689778361270292) (lf 14027382921) (lf 14027382921)) (lf 9003074085041038983332) (lf 3342681)) (node (node (lf 56628540203047) (lf 7822257251347178405932) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448519) (lf 8560289137286418513952) (lf 14027448519) (lf 14027448519)) (lf 15906676909) (lf 1105972)))) (node (node (node (node (lf 286731) (lf 102263909990452) (lf 286731) (lf 286731)) (node (lf 10920940892388331929636) (lf 1026922976333217844) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16175079633) (lf 8560262117887677497380) (lf 16175079633) (lf 16175079633)) (lf 16175169744)) (node (node (lf 81000834017446539126980612) (lf 125358016593996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512780695877238806) (lf 8855473108646722584676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1549304248486510676) (lf 17114579134)) (node (node (lf 10182981059645083369476) (lf 125351036878876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 14161584323) (lf 828743704692031500) (lf 14161584323) (lf 14161584323)) (lf 9371950412022486253726) (lf 3260721)) (node (node (lf 53328528777233) (lf 1008900880973791272) (lf 53328528777233) (lf 53328528777233)) (node (lf 99739700883462732043010058) (lf 8560172037099036901396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1108013067185963206) (lf 3506533))) (node (node (node (lf 1597603) (lf 15033171996) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1026938369496236084) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 7969885243834116915238) (lf 1744981) (lf 1744981)) (lf 1859763)) (node (node (lf 1187979) (lf 139652339056726) (lf 1187979) (lf 1187979)) (node (lf 532539) (lf 6051198663690790535176) (lf 532539) (lf 532539)) (lf 1558295504352788506) (lf 3178765)) (node (node (lf 963857191810515078) (lf 918836583665713180) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15369543875) (lf 6051252709085342334988) (lf 15369543875) (lf 15369543875)) (lf 1013431976714764448) (lf 3162439)) (node (node (lf 3422871587) (lf 1035930175722176552) (lf 3422871587) (lf 3422871587)) (node (lf 121510062301387) (lf 765694403246637078) (lf 121510062301387) (lf 121510062301387)) (lf 13282160193960349040680) (lf 3441009))) (node (node (node (lf 11074117765) (lf 125355869110316) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 1026940568519524406) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 1044953867785797680) (lf 1761367) (lf 1761367)) (lf 7986667575)) (node (node (lf 2214731785) (lf 94560953106460) (lf 2214731785) (lf 2214731785)) (node (lf 69823216672815) (lf 720650710391455752) (lf 69823216672815) (lf 69823216672815)) (lf 15101305045) (lf 3211543)) (node (node (lf 18143888236557) (lf 1116998268757737500) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736550504854511622) (lf 909828289194442764) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1876069) (lf 3342673)) (node (node (lf 55528894341157) (lf 918828887084269612) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 8191210137324945391642) (lf 1695823) (lf 1695823)) (lf 15839543466) (lf 3219847))) (node (node (node (lf 9740061023700435124228) (lf 16643981364) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695639569) (lf 8412697199984778100822) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804653068487) (lf 8560289163674697580624) (lf 135804653068487) (lf 135804653068487)) (lf 1121531563521933496)) (node (node (lf 1812127763) (lf 954857684640038940) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 972852292208689160) (lf 1581121) (lf 1581121)) (lf 105785658228184424395685918) (lf 3162407)) (node (node (lf 6375596059) (lf 1008926169741606940) (lf 6375596059) (lf 6375596059)) (node (lf 14564335813) (lf 7305649324896429572116) (lf 14564335813) (lf 14564335813)) (lf 61029942616103) (lf 3162463)) (node (node (lf 88859811120685952352403462) (lf 8486511174787770613804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 7969741127546529169444) (lf 14966972615) (lf 14966972615)) (lf 62129856897071) (lf 14227767303)))) (node (node (node (node (lf 548899) (lf 1117019160754192486) (lf 548899) (lf 548899)) (node (lf 10994466657705893576714) (lf 1144016568389681204) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839167571) (lf 972868784883105830) (lf 5839167571) (lf 5839167571)) (lf 974931)) (node (node (lf 774698310208405636) (lf 119860995244116) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16644571321) (lf 9150666050922397696102) (lf 16644571321) (lf 16644571321)) (lf 14564384981) (lf 3227907)) (node (node (lf 14228299922) (lf 139646432870428) (lf 14228299922) (lf 14228299922)) (node (lf 15235342531) (lf 7453151215494289850380) (lf 15235342531) (lf 15235342531)) (lf 53332689952801) (lf 3506485)) (node (node (lf 10625756967207516225552) (lf 1144008871808172072) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13758980291) (lf 8560226080294565445652) (lf 13758980291) (lf 13758980291)) (lf 1108012517094375590) (lf 3424615))) (node (node (node (lf 1409359877) (lf 16643981340) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 1080987063388209204) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 8560262118987189125158) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007269)) (node (node (lf 1695889) (lf 125359358771296) (lf 1695889) (lf 1695889)) (node (lf 532533) (lf 8191020976244990836744) (lf 532533) (lf 532533)) (lf 121510733373595) (lf 3162383)) (node (node (lf 1269787) (lf 1008908577555300380) (lf 1269787) (lf 1269787)) (node (lf 15369609413) (lf 7674566187574735667212) (lf 15369609413) (lf 15369609413)) (lf 6913040483) (lf 3293511)) (node (node (lf 12013838499) (lf 1035947767908483112) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 7969930271034297679894) (lf 112713566560397) (lf 112713566560397)) (lf 15638257893) (lf 3359091))) (node (node (node (lf 13221798021) (lf 139649520484396) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 1144039658134208566) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 108864000081990) (lf 48934106488855) (lf 48934106488855)) (lf 17114783975)) (node (node (lf 5436088337) (lf 117653515862044) (lf 5436088337) (lf 5436088337)) (node (lf 106115691405487) (lf 7231862342004387381256) (lf 106115691405487) (lf 106115691405487)) (lf 1826911) (lf 3326231)) (node (node (lf 1946378253) (lf 1080976068271767580) (lf 1946378253) (lf 1946378253)) (node (lf 15503909063) (lf 8191327223218675843084) (lf 15503909063) (lf 15503909063)) (lf 13134550210374361710628) (lf 3473749)) (node (node (lf 94569074278532) (lf 1008900880973856812) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 7674584212968361459744) (lf 7449747535) (lf 7449747535)) (lf 1974509) (lf 3408255))) (node (node (node (lf 106507) (lf 14362001462) (lf 106507) (lf 106507)) (node (lf 3691421747) (lf 8855464093750886432854) (lf 3691421747) (lf 3691421747)) (lf 9076798002144061571270) (lf 2007277)) (node (node (lf 14161191059) (lf 1026915279751708700) (lf 14161191059) (lf 14161191059)) (node (lf 12953567416) (lf 7674728314962298044424) (lf 12953567416) (lf 12953567416)) (lf 140202833862875) (lf 3309863)) (node (node (lf 10805829787) (lf 1035951066443415580) (lf 10805829787) (lf 10805829787)) (node (lf 14564237449) (lf 8560027921910960783380) (lf 14564237449) (lf 14564237449)) (lf 61029808136231) (lf 3293535)) (node (node (lf 126455515504774) (lf 102258474139700) (lf 126455515504774) (lf 126455515504774)) (node (lf 53331750395921) (lf 8191120070829955956772) (lf 53331750395921) (lf 53331750395921)) (lf 110621361578709332299202606) (lf 3489890311)))) (node (node (node (node (lf 1335429) (lf 426012) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 1035933474257109044) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 891813892429758502) (lf 14698586323) (lf 14698586323)) (lf 1666396739890462770)) (node (node (lf 918828891447050372) (lf 131955623329876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015911276699) (lf 5682227753418909384712) (lf 105015911276699) (lf 105015911276699)) (lf 15101272277) (lf 3482023)) (node (node (lf 47832446984211) (lf 116553870131228) (lf 47832446984211) (lf 47832446984211)) (node (lf 55531042021443) (lf 8559955859918876213260) (lf 55531042021443) (lf 55531042021443)) (lf 1585320401054597152) (lf 3309887)) (node (node (lf 123158188531870) (lf 131948911951912) (lf 123158188531870) (lf 123158188531870)) (node (lf 8043708269824413548682) (lf 7010456384819777716246) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 57731273498665) (lf 3162479))) (node (node (node (lf 2483134469) (lf 12482723880) (lf 2483134469) (lf 2483134469)) (node (lf 129753983303844) (lf 1080990361923141684) (lf 129753983303844) (lf 129753983303844)) (node (lf 121510599237781) (lf 882798990016774186) (lf 121510599237781) (lf 121510599237781)) (lf 8121147495)) (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (node (lf 434205) (lf 6124994647185017716744) (lf 434205) (lf 434205)) (lf 999920078253867210) (lf 3293455)) (node (node (lf 85232590957989897477251082) (lf 1116994970222805020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15369543813) (lf 8191093036038052151308) (lf 15369543813) (lf 15369543813)) (lf 15504023779) (lf 3244363)) (node (node (lf 15235080355) (lf 1117018059967332392) (lf 15235080355) (lf 15235080355)) (node (lf 114912724033677) (lf 6125039693076896153626) (lf 114912724033677) (lf 114912724033677)) (lf 136905372803301) (lf 3252619))) (node (node (node (lf 581639) (lf 13690830900) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 8412724206189379584058) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 8560262135479863541828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693419988264484952)) (node (node (lf 14026940557) (lf 131948911853596) (lf 14026940557) (lf 14026940557)) (node (lf 140200686117023) (lf 8560027915313891016712) (lf 140200686117023) (lf 140200686117023)) (lf 53332690001951) (lf 3277083)) (node (node (lf 1946329101) (lf 1035944469373550620) (lf 1946329101) (lf 1946329101)) (node (lf 15637995717) (lf 8191029990041315360788) (lf 15637995717) (lf 15637995717)) (lf 9003074085041039229124) (lf 3178841)) (node (node (lf 1026915284114751620) (lf 1116987273641361452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 7453232291282698944544) (lf 6375989319) (lf 6375989319)) (lf 16175177957) (lf 229383))) (node (node (node (lf 1155211) (lf 16107044918) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 8412724223781565628506) (lf 12550824099) (lf 12550824099)) (lf 9076798002144061472918) (lf 69826438225983)) (node (node (lf 12013756563) (lf 3624304668) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 8191327221019652587528) (lf 1597507) (lf 1597507)) (lf 122610245099679) (lf 3522857)) (node (node (lf 10671579287) (lf 1080989262411497500) (lf 10671579287) (lf 10671579287)) (node (lf 15638077577) (lf 8560036929110215540756) (lf 15638077577) (lf 15638077577)) (lf 108203214782563847118569510) (lf 3440993)) (node (node (lf 57727112241189) (lf 123151745204276) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473473078755344) (lf 891802890870849572) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129856913457) (lf 3624206347))))))
set_option maxRecDepth 524288 in
private def p25778 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd60bc80630de936d603c80ed029a04ea039c51900e536ce2a580309b63175c3094d9780c6365a6d7c5e9047d36ae24e8daa9b5b10c443a4dab8caa19b26d4c24d01aa0bc41384d8f80c605e46c74da78bd20f126a9c16d00ba0a246a94b918a4e2e426d2c04d0225368e0be852503390d6603383589b431774120471f8ef21c7a3a0c7210e811b663e686d89b3f01dc0658233007e022a6cec02d0689366e0ad81929b3307346464d9782f204b235ec179018502b635e80ac9a0b01140308d049b2b012464f407587d2030a012c025003e01d2357c6af011d364e20785329b1f363c0964d9180c604bc6c7c01d19051b263d286c89b1b18041fd4d8b85e206426c4c72f0d45361e6a481969a430c141c94cf584a233d239ec7310d6f1f3c39e406f80b202b435b87cd0d4601bc00381e08e6719fc27846bb815a3484092406d815a1adc35d87cd0f7e1a8c399806d00120d22039c0731b0b34dc0cb4d8182da01e46c04d838a220fe236ac2890da9360607782890e1535fe20580c29afb153c0ed4d7b806a023a6bcc3d100b20c141a54d7780b20d2a6bac0ad0d6e1f343a283fa9ae70164004806c8d831b0405642d58cfe0b526b8c0590249325628b8c949adf1a9c3a4469980b21a6234dc69b069d1f4635b80ac83c307840f547b98fa21ee430f4d6d8e8a0fe26b5c0cf1ad301640394d6780a6044a6b2c05903fa00e40354d638d4e1c326b0cd1700e534a602c806c9a1b016401d806c9a070bc413a46f78a2e0ff236ac0590daa1de437b81e90026001c68146d580b21aac36a8d289a0f02b468381968d2b00640568d0d0d291c1e3bc87069abf018c0c38465025d1ca63df87288e731c8439c46af8d5e02b26aec04f046e356e0da81d68d731ae40564c95815a0ff464a86b69ab300dc02c80cf029a01b4362810a9aaf0164063808b00da355635386b29aa703bc0914d51883613642564d4f89b22a2a6a6c4190865085603d82149a971bf43e44d498da21b9a6a3c061008e320a6a2c74f0e421ad237ec7b30df933be0568cef00d91dfe3bf851c9a8718f4330476b8fa21daa3e2c7c70f891afe35f80ac8ea71f443a94d418c8e13743424d3f83020bb2671c59d19191f4e3ea87d319c51b1636287cf0d491bbe06d86ee91d30ac44744d3d80c606140964d3b85e603840cd47018f9a1c0269cc2ef04e91bce3df86f29a6f1b9c353c7bf0d4d1c2e02d80ad1a4204aa381c7030e1609ca358c7cf0d6134d664087869a67155467cc61f19f21e1a695c7cf0e05347602e8d2a8d5f1adc3e686ae8ddf01fc02280968d3b23e448881cf12f91a6e39c80ad0d3a1b02349c6ef0dee1a4c34d86a30e6e3472698c6bb01591a6605686b70d761a4c34c86a30e66347668e806e9a5f02b41a586bb1a5b1efc3994d2b835a07aa694c06b000a048a385c7cf0e15349e02380749a4b0214691c3e50185347e68f80ac8da31efc3684d218da21efc35d4d1f8d7a32c409147118d361c4268ec00906951b363e686cc9a37016c01c80cf1a3301ac68bc0ad19df33bc3514d1584c207c603281f08dbf1e9436f4cff99fe1bba689c16b024534463e686ee8db71f3c36d472f8f9a1cba687c0ad0db634363e786b89a171b8c0c94d0981aa06440568d0799de1b8a0a4c0810291341606d80748deb03c409646d38da61e9437a4d03824601ac680c6cd19ff1f343514cfd8dca33ee3e786c499f31f543db4cf78d361bda0f0c6f7015a1a6c35f41d983b2007c0f04cf5835a07a2679c27119e302b43848cef8f9a1ada676c0b505d91ec60328261036607c234fc69f0f6133ae010802f03ad320e0708074829702040a542e98c7a320a173c2e9017a0b9a674c639066a134c2224ce7837a06fc3194ce58c6a128c2de866c8d431a843e94ce38c7a1a12670c7c30e271f4438946a18d421f043314cd58c6a335266fc63d0cc53376655803099b71d5421a46498c921a1238cc7d50e31336620c84348eab1f1c3aa4cd78ca21a2a3b4c7690faa1f0266ac5b90cd9334e31a85c50cd91eee30f876d0f8e1eea3a8c45d0ea21d6e3ea875a99a3097c1134ccf89a617941a083c4999b176c266839907891eae34086050fa61f543d54ccb8cbe332628d877f8f8a1f1c3bf4cc78c6e157c33c8444998b105c2194cc3836e06d41554cc185b60a9a65fc47108d6040a23fc31308fd32f6089802b03b932ee1398cb98dde1f343844cb787de061c2388506996b02dc05f819c99671cd4658c7a50da532be2c085850c6504d60c38473026932b60be8ca50cb2142a655c1b7037218ca654c6510caa1412653c0670cda194c32a835897230fa46524b5f97322d7c22b8b90994b05f428346738ca619ca651c0e1194305e40ce4c9f81c21dbe0308074879b1f343b7411581e204520d2c4d10799067e0d280b3033d19d62528674993b17a433d4c9b8c6a19d264cc6350ca219c264bc3f90e5e32563e6874488ff02141f5839e88f311fc31484789927148433d4c9182fa0674291867a8a130d6c23c43ad810a0c341d645058a1202fc28243ad875a0f941cf4c8f8376089a646c6610aaa322e3e187898fa21e22644c5e9190f134433d4c85880610440614c838cc21a0c3e08c818faa1f4a63fc101028d31f631686290b1d31ee321866298f31084211803083f306ec12e81f898ef136463ac41b0955) (q (ReplayFast.packedGroup 6 0x37458c428b851618641484e71806a0e940464e6f80a60462736cd6f07f539ae6aa808a9b8f010c6e34e698106097c06146c588fe176c2e744fd88621b1469442e781fe0a7c0a584fd05cd399e07580ef16051b16362810c9ccb03fc0a546bb80b61aea668c0571483156c0ee4a3b849206ac115821694730f842b6834a9343180413a499f82fe03e409742e583020a8412f82e493370a8466847558eaa266c4d085a91475266e2d685a713351d56520899f0b5628e228ec48518690be63aa848509ba3984161875305f21df40c5851c9cc714dc2aa4e61882e121421a4e5f8af639763c987868eab105c3aa4d338a6e34ca72dc7830fb91d562428d41086a1d543ec4e59899e111208ec4250981045e08e801d022d395e20f84449cab175c33d4e538bba19ea728c66d0c4e1582727c4db0a393936265841f088d392e3a987890aa6186c2194e49882e1d4c2194e47883e112a722c5c10abd390e20e84489c8310742234cdb8a821732663c33b198d1db620c8cdb0ed912fe20f84be9c7f127c2964e3d8c46173a71dc2210b9d38e611082a49c6f128c6694d519aa21db471ac7c50cc538ce20c84ae9a7f097c1508d3e9c63017439b8d2d19ee34c400781ea9c5f01fc06e80c29c5b00740eb4bcf899a13125dac05101312e8602981dc973f2e7c0b58bb4973f2e845cf8173179d2e860b8816d02ea2e826f6c0e51bd92ed60b7816d176938ae35887309c530d2c6c4806a9c4f05dc7094e2582fa039403a4e23849a0bc41694e2180760344106806a9c3f151c2e64e1d80760d2c70dcd891a51386602280989c2f03e46cb44fb810213ec27b80c30046051a70ac17f01f20512709c4bb18fd38462fe856d0be5383e32c868a9bb7022c6ed81929c1b05fc0964e0b82e20a240914e098ab60d141ba84cb088d1c0e21284c909e612fa376c0cd00820ea4047431f8bb20c7a0e8c22b03561c0a088c6c70dda00640e8811099eb09440d6829b051233d26d9c54d1b65381e26986390cf5381618b83150c6533fe67f81ea9aa70a246a986d303d133d667a82189c0713640c9410b857a042a700c3ef06b137fe1ea87849bfb196427c868c9bf700d41d48df99a5237de6aa808c9beb061c0964df38bb6174a6f8c01d0edd1af62a0855e80c7018c35e4def84aa34c26f6c527034137ae16c80c29bd3125c20e8ce89bcf14641fc4de586020d226f1c5dd048537862f98ddf8e421be26eec0f1025d376e35886e49bb3005c1a54dd7849615bc6eac5ff0be50c7e2a085d283a30c7c0e84dd38d8e1aca6e8c6a71a51372e36386b11b95373e1d4808c9b9b134c2234dcb82160af40454dc98a32064a1e0c0df078202626a4c6350cf532ee28a84550326352409246f1849615bc2ff8cbb03d516c60f586f10df21c9c39c879d06560d3424385b09a171e146854dc7886204326e2c7790be9370e18583589b83113c2b48358847708ec33d413b853204ea6dfccab03bd36f6353806a9a4f03446934dbb80921dba67accf50e0936e62b88db786020d2a6d5c3e706b1363617982929b03177411f4d7b8a6e32326bbc40f0c2535c620486128e07092438182169ab3176c33d431185320bbc172430f86220c3c3194d5782de1e12693c60107ae0fea690c65909f21a2268dc0470edd340e3c1851a99eb1bcc67a407380b201ca357c0770d5d078602e81e0997b03646c6469380be1a4a653c1651a351f5606983f88def0f5437b47d1849a340a3e7c07d1a411cce1f187328f9b095c6c047c781da35623dfc0771aad1ef631a8ca68f6f014c65e47b382ca35c23d4c3d31aed1e9e03b8d7a826b018c09a46758c6a19d2035c05900d501c602c8070827701e409d41e980ba07a2047c077011d085e03d8216827b01e409e414180f205021a6c05f06990d2e02f834a811701dc045439180fa0e421a4c05f06910d4602f8350869f017c1a7413f80f204fa0f7c05d03dd07ae02e81ea83db01740f6412b80b604aa092c05b0249049e02d81268253016c094412380b6048a1c7c07d071d023603b808c812301dc048421980f608621c9c07d07251e9631a8daa8f3f018c69347978f8e1e5a38dc7c70e351e2e3e3878a80331efc00c47638f7e1d8a376c7bf0dd91b1e3df86c68f0b1f343e846918f9a1a4239dc7cd0f3d1c8e3e6873a8dff1c8c37f47838f0a1e0a3acc7850eb11d0e3c287428f331ecc3cc478d8f661e3234bc7d50d2d1e4e3ea87928e431c843d4479d8e421e723bdc7210ef51d9e39087668e9f1c843a7472d8e421cb23bcc7790f4d1e6e3bc879a8eeb1e943ba47658f4a1d92374c7a50dd11c9e3e787268c3f1ef430f46978f6e187a00cc69700311a46348801899eb017467a4d1381de016c6894db582c636d269dc17b1a7533963298ce499a3020c66846738c6a19ca1cfc085073d027e03f809e813701fc04d45618c6e15820fac06503e907ce03281f283ef01940fb42278106089a647c083191d19b631a866c888f18e4223412d80c604b2099c0630265026603f8098812f01fc04b409d80fe0272098c063026104be031812e8abf18dc2af45678c6e159a2b1c6370ac5159631b8564889b18e422644498c721122222c6390889112e31c844a8cdf18d433746718c6a19c263fc08118fd051e0408146828b02040a24cd58ca633520fcc06503f1320e03180451905) (ReplayFast.packedGroup 6 0x28127a8c37b06c6164a509ca13056a244a7a7c2b1104506860bb81a0941b28345ccc2bf056224da506ca0d056a24325cac2b1057e24c2503c907056a281a5b4cb69172a145c5cc492d856e0afc158892c940718f43218a02941f283c15a890e940b281415d82af1201281648182b51409382602b8e089bb703246ed4cbb82d232ea039c0d300e5043e021810e9e9b034c7934e5f8b36397a783c0d51e0d15e632285789ae7034c6b94ecf80ee3b3a4d0c0d913413a1602e8e849e97033c0c94e9187d23a42277c3d509dd0b9e0c482e69c230f8470844fb830613ea6a9c2571aa51bc610186f09e930f5c65e4eab82ee3aaa789c5dd1e253bfe0768efe9df300fc77c4ecb82de3b2a1e5c4cd07953a2e1f08e8a9b9f03346e74e8f82fa3a3a6b8c5e11ae137ee0668dfa8def035c37b47d181aa1f427a3c3dd07251f3e1ec87ce8e6705d439947bf806a1efa75ac4cf1d693d160de81f49e3b0f4478e4f1b83063c6a7a1c1831e1d3c0601e8f00901f17744074f4182f204ba79fc59b1cc5383607c8e0c9bdb05f46f647a7818e1e9a66dc5d919b512ee0c184ba9c27060c70943c1809a0f02647c25d191d3cf62bb86929e770fd428d4f398c560a9279bc1b303e13a960e68ea49e6b125c2224f338b3e072c73146fb8422398c3c486fa821f10c40874f31805600740ee406d80da000c0088e1a9e5f06cc0fa4e759cea173a796cd011a510a5e17982969e570c041a64e2981be02726d4c22b1b511a4e71486929d8f06b47634f29899e111a449c8c311260c8444f4e6b806a39aa25dc10109753c9e28c83fc9c33036c70c4115808e0452792c8ed11ee0c844774f23836a076a790c41f09813c7e06683d70d5d3c7618183a3071d3c0e15582ec9cd7031c735806a97db2fb41008f029e370fb425e850a9e3303e469e4f179e2e3c6447281cd11ed3c660e481cb121d3c5e46788db039e2342755ceab028d3c562c7865b025d3c4e110823e9cbf14dc73185eb1cbd044602181109db715dc76d4f0782b23c1a788c5e50c6e321a350c6a10d012aa60d48aa89e1f12f40a34f0d842a1c1c74a4f0b82e63c2622d81249e0f08cc0454f05857209ca781c1fd17fd3c060ac80c901193bfe01e81530219374e01e80c91ba53bf6269841d08953bee32d84809df308cc0474ef78a7e157a2bcc5eb0af13476320866295f706b40f0425184a234723e9c7d31a852aa60fd8ede8d2f194433641b195f60e9c55441af836206bc34b4ef58e6a34b46588d31001a0492578c53f0ac12ba65788ae88b2b095c36a45938b2a189c2c94dd382b2374a562c63d0d012ab61cc85cc95570c141c74aa1899619ea54fca9f155a2a740a78aaa953f2a7c550815315892a7e0ac814d153d374e0468dd3021938a600b80071c513bce328866e9de300ec69483291ddf1c9c3524eed8a6e154a715ce2b011935966b286a303ce1e12639c27718e52e8e22b8ba29c3b0c0470e4c158d521d942474bed97da081c60a4eeb84ee07346994aef83f607f45774ee99ac609ca639c5371cc6193467c4c698e4e0c9a633c653187716f433646d383de1b4c0954c3198ce30e4618856d1875319e6398c670ade31a2639c5710aee31ca681c6850fbb340c3ee4ee78bc61832578c1fb15e13b9616d82fa9dc72e1c559820516f12fee10081fd17f53b8600f81f09ae71aa439a8d730691388e0b38e229dbf092c0f046938d2607aa76ec1a91db709640f54dbd9b7a1d2276cc5470ba93b5e2c48e929dab0edc769c30d073d3b46076815302793b3e12780cb1a6112ee25d814a9d9b339c0f84ecb8952050216ac17504b60b52764c4bd08fd3b1e12881ee9d5f3abc2f94b7390d220c4084889a96b72dbc5b9845716b53b0e32b86889b5718fc32f4ce9870e36ac1c54ce1894633a238ac61d050d18662d386190f1a155430a861d0cc2338414346198e2a1f2414386190cc13a8e0bd8e689b3b073414387150e2e1e343ac85550c3610d21e5c399079533fe29f8ec28e871d0c3c7480f8a8208742e747af89b612aa19fc32f067e00c23c5c01d1b39027e028809e8eb71e2c3d740298eb6006e042801b010600a418f81dc8eb73a8c3ad48098a6a3232403ccff00d51d6e403880f1011117e3ad845e9d8b021404186270ba93b0e2db855e9d83195c3454ebf8ca619ba403c2b3100d3af620385329d3b175c74e4ebb8c3e3ae63ac84329d53132475448078562201a75bc07f0106090411e85e71d3d3ad624f84449d671e3438a4eb18cf20902407c2bd101d3abe3bc86be9d5b2d940a78b069d5713240ce4ea9810a020427b84c29d4f16b43304ea58b521552751c07f010608f2750c01b0052075a74fc01b0052077274ec0850106174274dc0351a5235543d34e998caa19c274bc0510135070e0e081c30c653a5603d82490d7d3a4e0d981f29d23143405984148e7b0f6418283510e7a0e4a747c5250a193a361ee83050aee0d42745c577069d3a2603e83db0f093a1e1068c289d0b095c0ba8d3089df144c2774e8383020a840a246838c8a1a0a740c17d018535f61148d7c9cff06d411347d38fa61f02256c419095939f62d38e7b8ab2322c3304e799cd2030c04082aa9ce70e941d18b12852f39cc14b4e778c0e1a7c3e44e738caa05ec7394e1b9c360d2273ac5d50bb60e7a739c1a309360a4c338429181ca))) (q (ReplayFast.packedGroup 6 0x16468c506599ce07d2818c03701da0534067813d206234a2831c359005e07d2830c17308aa403282fc3df1bc941761e984571bc901d60718061031201d282dc3130d8a151c1ac505981060974061505787b20c141a4505581da058c09e4df9874e37e2829c0f91e8513f601b84fca0a305ac092504f8602413621883269e43132c790504b81a201aa824c6a91a5136ae2a38e3a9a6f0e342e6427b84f60a3222ec41708b91f9e06781911a6e34a23f0c7e7057e1f82645ce63191636aa724ccdf1c921f0a7b4c5370fae1f643ed87890f2e1a7c7b450479c7608847e14cef807633ba7abc4d11ead397e3228e5e9e0f00f47834d7387a635ca4d0c24f1341126e32a849aa08b175c2e74ebd89a23af277cc0cb1df10f2e2ed83ca823b132408e502f8bce40ba72bc4cb1cad3bd60788f409acb01746b24d1f80b6347a1e4c05b1de90f1e1e48679078d410e0b2900c9c3735cc65887b3002a001470d50418092337224dc49b0cd940fe3c48558a07b0bdc81dc2df05ba030a81cc19905f5192626d8648a06f020404284c4a06b18a43158102a067036c04d50318db61a92817c54503a6158208ec4f30239302633f8c08a05b020404182aaa04b0214812502b87d21432814c0570abd373e0208dcea04f06040a54e2d805638b2812c30d0061408e092800d0f094036075812486330c641cf4fdd8a82173a623c0b320192fee7ee84c4907f0a6c41f4aeb806e34a256acaeb15aa2fec5f54af381fa18ca575caf315d51a8631e86a095e7081c0fd8ae2916b2bcc6238201185122c643284e510c5229645288b109ca229a457c8b509b222ba575cc1317f62baa036c05f00d940862ee8d48a03f05f4286501ba036304c1028aeaa03b19ac62a501b8406083457150198a8238ee2ee8e3a8c6f18dc7294deb85ae37aa80bc3ef0711212e424848710950ec61d8867a88ef11f46fa84769f130e247c4876e947f16742d38a3ea02b08cc73550138c521112808c0b501660baa807c4f91d8537f616d8dfc9877194c2528c3a9d7b129475e500d816e143a67cccf91e7d402e170868aa01312245334e359a8238d43ec445f88be1f026a8c4891aa1401e24b8e40a00b0e342554fa98bc23ea2801cd4507f140062d3889e9e1b0924786461f8c9e09dc30f4fff868e163a7fec0ad0eea13aa6cec5a91b393fee24c8e40934716f43d24997932e0af44d14997932e27827fcc4851f1927d615e89f49fef195424e8cd2914b136c26e88a49feb072c41e4ff383ca15ea7f8c3ed0a0d35fe2008d7e9fdf00bc2164fed9ee6156208cc04d02313fae05b850c9fd3170c34b4d518c8235427f3c5c30f493f9607e81308f6b1ed428d4fe3817e10527d1c77d1f45181e13586069f4713747d147b58f061ed27f0c2c30d053f7e3e487990af539162ef8e449f1f1a4439283288a7f14fc2b14f8b86ae3e2a664c4d70cb23f32257c4ab1f1e12ba331ccc90cc53f761f6850c9fb731ac5f2851718e13f667e882a494b318f4321863f14b13e3e09b8f8e93fb190c32089fc9faf219c24488629f1f135c7c74fd58102020c1544fd3816e141a7e8c27f050200c27c7cf8f1f993f3e060850699fb043467e81929f9b0b6c3464f35883a3cd273bce771a853f2e20e849908893f262f585a10c0933fe2f28cfe9eeb10747ba4faf857e25f2537c4db14dd263e0e781cd131d3dd624c8f7493b73ebc4ed4fc78582245a7e2c5e11c0d29ce2728a729f8718bc15249a38396268a7e0c65b0c653efe0e489b89f4b178c3074eb99d721e3a4e6c147055523ae47589cd1f4923ae15b82bf11d523de15f88f69f033e0432f4fbd8ef21cda7d1cfa30a353eee15e88f29f730c847254fb78b8a326a7dac0210edd3ece4e882c1120d265e0e689969f630b0447f468189ba1a027d7c2c11221243e160890e8287050c17184c10c521a32671c5370c7e338a7d6c0bd03353eae15b890e9f5310242dd860a9f4f194434448eb857a23aa7d2c8e50572240a7d1c3f10c153e862528cd2951318fc5444f9f890e122c53949cd857627327cec2bd11dd23de15e88f69f370aec15f89cd858227327ccc04f01313e5e15f895e9f2b0adc4a54f93867e157a7c8c1cd1cc53e3e3158cc0951316743304a799512121453c4f8d864233127c5c65b0b1d3e261c1804b07113ce679c868c9f0f0a940c081469f0b02541204f838dea11e27c0c7c30ed631da510c65b0b2d253e4a78a208ed31da42574a6f89ba29ba71ac63d1c693dfe07981129efb09dc1434427884e00c27bdc02d004204627bcc3750a593dde2688d489eeb195423b4f738eb21e3a7b8c6570b2d3dbe48882bb143d1f162d08f6b0f8a1f6267fc33719fd3d960bf80f9028d288e16d868e929f0afc15b894e9443245415d8a22929b25345104961857e25827b0c7c30cc928967b28a248b6b16d429f8f668edb1db47b04ef78b6a3bda7b6c2bf130d3dae32285eb0d013da679f860703f615ea7b3c6530b1d253615f82b712993d9615f82b712a13d8e08488389ec310643d74a7589ca29d27afce4b0f853d7606c8d749b3316ac6cc4f5b804207727acc5c51ae13d5e20384a50a59288648982bb1441289648b82bb144907560ea85648f8b1f146a146838bd61a0a7aac1770185251e15f82b7128d286e48682bb14353d4e084882e940b1f0c32f492d925a) (q (ReplayFast.packedGroup 6 0x2c0a78cc5ff08fe0e841fd8dd70ef21d32708cb1909f22c540b08e11160605ac0b78b01163a11c40994e11897a2c740b98f191601201e001800f100d382603e83d100dd36366c68b0e9bbf2c046bac471133d1b5636a8b00997b0f4c6ef87a10e7634b43a2834b197a0c041d08d751625377e127860107a617ca6cbc67d0a1935d685184bd160605ac14b8b00934317cc6ef81ea852f0a5c5874707860a2c5c1808b130012004417f84f9163e093c30080d907a6017c36086bf1aea1d3c3908707074217cc2fa85690aee2c244d08b1d214612e47048b07147607e458549a181b218041fe824f0a2619fc58d8b1106ee098454e8e9320ce1c261038b0689f3093c06c83d300be13e438489a1041a080c1048a9d16122c1c6ca87b1160a2c440b38d971472004436087211c21365e12787370ef23842384c709041a080c1048a9d16122c1c6ca87b1160a0bc4588470989f2093c30080d91e0913e612787090e76384214bc16121da2c146cb80f902662c0c0b7816d163a2c441798297202213e40cf50ed82c6383458150eb8ede007409650e98bfe2c3263dc57706020f841a84467905220bc245883683a308240e8446188ce1184319446b88d611bc6734a5798f6295a873c0cf03212c9e873822f04562c9a873cb23045a2e9a56fcadf11452126424881d0212211a5c6ce7317192e4e8738b93074e2c62873c3a907462c5a6dec0d31b7a3b8a872c3011471438e0b2845702513c9e1e98f269e3f0ea478f50e187ae3ab286fc0cf1a51435e02b83449d37031c74d507987463b8c7e0c7471ec71adc1c84ee3874641e2762c259040a01ba701c16b19621b7c37481251c0604f2756c0d307fa35bc6944be99a8a0fea5dec3e3194d2d9635d83c916c300541a448b5a03622d2570c1830966052256fcf6310e12b4e0e28f12902b3b8c40a8ab904022dfa568c0ff028920565b08203156107fe56f81ff102a2b4456f81ff102a2b4a0ffcadf0412082c0ff8ae095a3080c56843b5876a12c4851480d883a3f02405c35b0abd147e1fa851e863f127c6c940299d6e3a7418f8029057a1faa014c029101a169c4054b61840a08345bc4b2f845e08b45b64819810a020c76c48058c5618bc2c740298052201240bc4a30cd90a4e7568b6081732cbc5de815316c900a605c8029052502e62cc8ec50cdd00a601480b90176020c0408fd505b63c0c31790d6902b0814106820b17d120164028083063e20542cf85a9102e2d9c40c50dd82a62cc286dcb070aa22c4a86cc50d0992131286bc0850106175286ac14f03250a0e017802d05050d0e2f2855e863f020c042831e83ab179c1a181d4a1a7216443a90d1821220827dfc0eb02e604924f6c4bd1949263e15e87be8e87263c7df89ec87570eac3a18558a19f1cbc3af50cd86ca14b2865cfbd069d36266c490569af70a146bd50c99b1201c2863c72f0e49325e1e98c9720ad0efe1df8bb49c57033482b83a51c5543160b8900ca187034c68650c1891622e285fc48b1175413e20986129b3314dc31f8d98915f010c82748a5914a22bc45f4cf181b233c2510c357144142ee2ee90baa0ef134c83b4ff38c9a3fca85ec5d70c1942ee2a385ce910b03cc7a1484d90ce151c44285cf057a21341108b98a03b0b6c17b4c5ba03a316a85cce4b140922266738d14910b195c2ee868b109a2224159888491130b6c44450b7805e07c2444c2b9111130662f3856097e303840ce4ae98cae164213dc1e504f52b7e5f88ae915bd2fc65f8820103fa301a5f8cbf1040e306285ac0d1041a180c84950b38a2e0652858c05901a209240564d63a13a081c6b14aa18c722a82562c4db1589332e32084d9199533f6075816519f942be2648146a0670114819504580aa11123a8ccc5082e1d4279ec5dd04420aa4152862f01fe3d0c2e94b678a8e41122b3c5e50acd2d8e07980f709812cae2cd85eb0c8a1eaa54bc159029a2caa549c3e11e792a4622b9042951f031c0354a01a0761a324e4c4d308992716250866c93872c244dfcb63029e2d9a4dec9bb152226fc4e3859b138926ee54789c3137a16844dd41cb839628040e489e2839707340e589c8938716742d389c2951f16942d585ad151d2a4654b8a930b462a4254bc59f0b522a5a84ec039213942b61068d688e1f1ba438750ab8056044a854c0350115429e07781248387070c11350a587da12f476950a387da3b4a0efc55b03bd358e6b18270a1430934683509f8b0618ca84ec20700d5426e22b848ca13300d46945097830e04ca678c24f19e2268242bc8570112225267acb1116022c0c5848cf51615361e0b28d87024542561b98532a127092413a50918e5a1ad2847c04903ba075c2f3855ea11b219c43184dd10e1372606b8dc8a11706ec12e81f0a1130fac18983588f3b15bc76e86f90f3a16ba843ce3106960786008801703c13ef67de85f2a10b0f8c1eb851aa10717647ee508187c617e283fc5e3047d2f3e1cc8bce89ef132427b84c0a0fb06140994d7b8c7e35ea83dc0d11dd201aa83cc3d107f5077e02b81de9c6b122471a485587da0e7a425c84b10a941de2ed8d48a0eb41c4836475b8c0a1d6c2a94a5f94be0b2c529507385d241c616182f6a0df1e643ed506d8d0634d479f506b80ae4092724c4871c9141a63c487530ab20a1421b4d2382ee02040728d22a0cf) (ReplayFast.packedGroup 6 0x1b8c89d87848b2b0094584859520a308045864595804a2c240b085951aa7034458642ad804a2c241029141019e2c140bc817702f62c045818b1105120ab46a98cb1000e1aa40384e85804a2c24102913d163a35a435186a70d9a3a14588818503022c0458184551cce41428a0c025161245040b09145a2862c8289cc025161201740b08d1900f22c0c0bf81812271450e10282591d8945060128b09040a44ee89d8b20a27f1a8c6b4513d804a2c240b0818703122c042ca8b10a277028c0558025161205841f18b1d030e062489cc6d5162144de0558025161215c41ef81ed163a061c0c48b01226b0a24588512f81aa0344895cb050eee2a72784c161030a06040c48b011cce3c2458e5123849e448a156c17902ee0ab2894c18503020ab68948b00804b0ab40128a9c855b44d41568179160a033c0c28b11225602f403586ab0e2207c484581b3161644bc5835135817a00e487b4bbd8b1207ca156cb01177a0ab2899ccb10d5235a2898c3d520cd0ab605e81f1160a05ec5888177160644ac0de81bb055a2c2a5decbbd164144be6d48b0c977b44ac5de4025817a07c40598024a25702f40f8801f01661dbc895512d87c22c82895ca9d017a07c40d9883f960e081c58642ad855a20fa893c1f116112ef605980bd03e2422c0d98b0b160e01ec12a9127177a009454e5127a1162c2c12a807b017a07c40d98b07003e07dc059876f153a449c6538b1f07c2162458a4de383f2378a894cd131605449e5908a9d019e2c4405e8b0d0bfe08343e8870d1e6e1a9c84e8b06a24b422c03d8b0aa24717fc13a42eb80ce00a40618e6904c22c2c5848b0d00f606b488c80d105d63b7a704c259040a0f3c1f783e707d617dc58e8b19162e034c70484e307f943262b690c9069d44860699066977b05ec0c48b05177a2c7288ec4b91ce943ee0c2812e9dc32c34124908b1615363e1e88303072134ae1b68b1e932b0c141a54777993e007c6958b1f0eee2c5488e8b1b21f62c641b98d9521b616c484581f50a7e26423bbcd2b163e1ddc6ca8b0704122c323bbcd8f1a562c7c2d8806101c21ddc58e817d07de2c8458685ff20b22c2c6ca8b07047a0d9c115861113291dde58085b11dc22c44590867f02e2447458d845522461ddc89051238ef216c459083e31dc22c4433f825b1a562c7c58685ff0be94486277911e8b632c2459085b11619447e1b38b188b6316c458a8d2b163e17fc1018d9506c21e7658390db0f3916c66958b1f0406447458d90fb16320dcc58983010ae2092c070876f1b2a00cc58390db035216c288ecd2b163e0df458c836b21fe2c52695c36d1a562c52770c2611dc2327a88dc36b163544662b78b20a22b15a47578b1904ba2c2c03d8b0d1642016c1238e9522221e143bc8d2d0dc644542fb85ff163e162488bc34f1629445606080bd0cfa19fc58e850d0a22149c58282f1032d3abe12e8b0b00f62c34590805b048e03641eb86011d5d1b4e0b8805b05121b4c698870b0de6004c0f746d3801a003c3694cb98c020364123826104be2c245858f1921e22c1c1288cb919794366227856906ae2c5402f869a9ebb18047ae4d638a22065a579c12f01f62bca188c12d16010856124822b1ac60c4410a4e1782e605bc0b48b011606385c5824c9588e22c72642c3d519292b866428ae11bc30f5c58c4ae1849e14446428b190c0237841fe4687a1b2143a25dc2a10976062412f8a9905da1a1c0e185dd15c219ea420cb0d06da210458f820304122c246c9c7b1160d21060708b0501c62c64586836d06d62c7c58d86030a32211442086130cf2364a811c7490e8a1b44811511382ce09343c2511180f6094c698510f87ae2c82886c187025d442e1278b20a2132c3410380d9049e18040fc827304562c2a26fc4df07f9441e01c9100a20b04bc5804edd83663b74583499196162c1c586823d0456264276ec1bf03762c2c0e28b0d047a08ac1b68361163e158c86d899184122642695cb21161a03843b780e106f22c4c88283e100c201245838edd16120e0458d837f1bca2c643988d2d0c020364695874907f60ff45c98513163a05f41f6905914762c2a76ec1fb18f615dc39b8cf71db944162279105160205e46c8510588ae440e1c08b1aa203034c03550ff964243f627c8b0ca1f716641a383f109060e0c0258c9ea1f3036430183fc9af30e0458f4cbd845607ec13947079e322c240d980d90e761d143d08d2d07c20ff426f856903e9137e1f087a91af20d3c3838b1709be32f458e50f79e6e2c1a57dc07b15f543d658582e5160543ce1bf8b1f0bfe09641f0857721e2377c3d085f2a1e3080c0fd8201163e2c1c54e8f1921df0dfc58c4f1984b215dc1f080d90c0213e458f8dd7153a0e046ca8b1b160a3c9c6f0cf190e99377e2bb83e11a5a1bcc1a580171db5375e06c825904022a4a69cc0d502d22682378c6f11616378412846f187de06240308e6901c22c140b28dde85d702842b7820304a21be439080758bfe15bc10180290496375c2f883d707c619f458c8b1d03121bc400381ad1616097c03a8a9d00d61aac3888d3905d51bc62ff856f0406092c37881eb0de61c3415c8274934317fc2b78203049643b400789a0a1db092c02e8eae9e331de42f94ec58ade201c7624e1181522c6427c8b151e3243b47088b10a1db05d40b68b1d097a)))) (q (q (ReplayFast.packedGroup 6 0xf9c1f483e5162a131c0f187331aa62a72399cb0303ce2c641f28b1707d22c7425483e716421ccc1bf85928e672c240f38b1907ce2c542bb89b6852f0a5c1e78d1f1612017407c8b0300f235bc35f8d3119ee34b4590873307d62c542bb87a3002e078c76d47a3879e0d2a399c0f91606347c5848b1716420f3c03c8d6f00ba1b043a08d310d4e34b439984a9163a0fbc58a857713291cce1e78393060a0c0c58a8b1306c20d7c54e8b1f040a35a2277c2031619063e07c8b0302da347c5848d6f01d2008c013800d164213bc06281e701862c641f383e9162a2c742bb867f031e1e8c840418f83ce2c641f48b1d07ca2c5c25480a30dbe1dd409e84ed0a22063c65a8b0489df2c8407c8b0302da347c584805d00f235bc6dc8e03015a34c43ba8d2d1c12113c2778e8b162913be22780f9160605b40118027001a11c42348b1d163619fc39984ef094e12a458c8b171afe11fa704c0f9160601e46b7816d1a3e2c2402e8e030d821d0435f8779212e2c7470485770ade2c5458f908906ca2c5c1af8b1909523c745894e098cfe35bc8404e0381f603e41f183e107ba2c7458a8b17197e42226dcc00d1b72196c0994db981fa03ec54c858d8a8e18ca2c5c58b0b1a18ca6c3cb2107c215a403c82970d3135be123802b03e2438a68fc02b03e133be28983d503ce1d3c3bd83f9074211fc2538e1709d511865868a9d0a260f540f3846116260d7c58f90ad1ade43e2230ca9d0076144c1ea83c91d590ab6006812e84b301641ea81e719dd06f612c8a9908d62c740de81bf08c22c6c2898b2103762c2c12a807b07ae079c1af836d16262a7402c82ad0d8a10946738475160205cc67742ad87ae0fc458b8b93055a0c0c7e04259805e0d648448b171642096458481bb037e175212cc07d07de2c741e781e7034e017412c8d1f163e17f46c38a9d0eee2c14642c1691909361e2b78259040a07ac37c874f0e42382268fc36906da0d7c58d8a9d162639cc28983031f821f52689c3d704b634c265dc201209516c639c8b13069a2c541e9905d1bca2c042278453212e2c721e4c60116410d365898519069a0db454e8b2100761804870434d8a322c7c88790f8855b079c1f88b1717260f441fc41e3a1e22c320c2c03b06020f842b4834b0e721ab458680d11a5105462278132804b0f241a44013849e2c32006c2ad1632079c1a68b15004a2c2400683d5163a061c0c4818316022c44581828900262a7489e8d13040a32c458f86a91b7102966868b1280270d3458a911b004a2c241568b19001a0f5458e81891622061c580828902fa2c140c18e6703ce146468f8d86801b0ab458c81e70b622c140098b11030a06040c48b011606399c58e800d1636054465d400d801a2a741a6836b1629004e1568b1903ce078c0068a9d014a16c45828025161201740b08257015a1ba40098b01030e2c7428b81971a3f0bc45864013804a2c2402e82ad1632079c052816104ae34c4379828903de004c68f40a5855a2c640f3834d162a00945848079014a2c0c0bf818103062c045888b1d0da6115488d400d855a2c640f380251612380c03c8003001a2c0c0bf818116022c447968e0a9c0716c458282ad1632079c0f18025161205847428b1f040a44f40378b1d04ae2c440c2818116022c0c7338d690d5205447014e8596420ab458c81e7069a2c540128b0900ba058412c8d310d4e36e6686869b86be2c4a2d8c2ad1632079c0128b0902c205e40bb817b1b722c020f3c0d301ae44aa0f1c34d162a009458481e3153a0db488c8b1e83c716c40128b0904ae079c0f18b11226644a22d8c34d162a009458485b116361a6c589835f163e0814742800322711a6e0128b0900ba058401d8d0d22721a8c0f286cd0f0a01e40068b03024605fc58045b1869a2c540128b0902c20da48a28b1e869b2c841568b190b622a740128b0900ba0d345808179160a035c1e9817f160601e40b081851622095c69886a71a5a15dc6948009069516c61568b1907a60d34580817f160601e40b08025161201740bc8b0501ae061458882571a6234b40c38b1d0d362c6c2298e8b16410d361568b1907a6009458481610b622c1406b834d08b62c740c481831b732c445818e6704ae0a2403c8d1e8d370e041bb8b1f1b722c4a1a6c2ad163216c458280d707a60094584805d02c23c245888181160601e41a6869b004a438e58487cd84b22c821a6c2ad163216c458283d301ae386c54e834d163600943e68b089e130ab458c85b1160a0f4c06b8e1b153a0d3458d80251612095c36987cd8ae235e22d8c2ad16320f4c0128b090b6205dc0be817b153a2c0c58e8b1101a6116c3e6434d855a2c641e980251612115c1a68b050b6205dc0bd8a9d16062c4406987cc869b0ab458c816101ae14641a685958da21b9c6e482bb032d0ab61568b0c869b009458490e31e1244d2156c595163e0ab454e8777160a009458481610406092c06a837d06ce0dcc58d8b15162615c41809087226e0f7c37c8b1d0e72061c1a6845716011656156837f15390ab61568b1f0b2a2c440bd8185030206245828b011cce2c74067837106ca2c4c58a803b1e5a3c2a2cacb0d0b2a2c040bc8b05019e061c58e82ad163e0094584816104020bc489d81970a2a0dec58d513b8b2a2c040bc8b05019e05fc5818079004a2c2412b805d02c2) (q (ReplayFast.packedGroup 6 0x118c58d844f01fa2c04074877706c22c140b281250dae1d3c1a68b0c83c7079c1f8802d02a20d64214844f01fa2c0402d8d6f01d2135c0b983d5031e2a743bb836d06d62c1458f8b1b08f614c435d90230dee145432a87f50b42204a0c7c02d02a20d6422780fd160235bc0748125031e1aea0a8c0fd160235bc07483cf07de0fac1f38b1d162e2c640b9807d03ce1aec1f38b1903ce03f4580805b079e0fbc58e81731ade0fac58b807d0f0a1a8c22a8b1b06ba0dac5898d0d1539048e07e8b0100b635bc0748123079e0fbc1f583e7163a2c5c58c8b2102e601f40f386c10e161d3c22a8b1b06ba0da45898b1f0bfa3b8a091c12319621aa40a88a9d161a44bc68690ad08e902961ad80a482a3048c36b874f0eee0d9c1b0836b160a2c6458d85b11619049e1008cbb000e07a2091c0fd160200340f18b1102460284054817302ca2c745828b0d0eee2a740a88b090402049c1098b1905222c84169c36505d62c7a093c0fd160203a4227812684272c346b7802d001a0d642b481ed16421be4300874f0e420ff42fb85111b2d05461308150824703f458080e90245078e07e8b0101d205c4091418f9962000c824415181fa2c040158a9902e605940b58b1d160a2c0c71380ff0b1607ca095cb0d01fa2c040b8807b00b635bc074802d031e2c5c0a88b090512078c095871d1a620b4c71183d107b60bbc5828b191bda2c720f1c3cf07de3a5458e8b210e3e0b520a8ca9902a22c0c07f81010b160a5a0c7c1511606040407f802b1532063c0f18b08831f0fac07e8b0102e235bc074802d035a0a240958705043104ae36886f302563704763415181fa2c040b882c3042603a409b81510282129c0c78b0919ea08041018d2b1539063e6b780fd160205c402d8213026e063c74a877916420a5c2b485891baa2c7a14bc02b03e9063e1e78b2107c60f7458e8b1720b61b143178cbe82a303f4580817100f6016c6b786dd0dbe1a9c0568b2107ae2c641ad836706ca2c4c54e8e21163d03f65908b0d01fa03ec0158a9902a22c240c78b1503c7162c0fa418f82a22c24897818f153a00ac07d80fd03c603e45818d6f0056361c0fa41e39532083458f81f50b0e427a0c7c18f016a37c20a8c151040243c41018a9d1a562c520a8d12f052e063c07c8b0300f235bc0f18b1d07c6054454e84f1162a16342b78d2a8b1b13c458a8777160a017489786bf0e222bec585825f16221f442ff8d2a89e344bc2bb8aa9160e3c648798b1882a30a5c02e80f9160601e46b78d311a5a1afc67b800d09e22c542bb8edb002e05441a844f1852e03e458180791ade13be8339143007611d634d8b1e83c744bc6b7801d0056078c1eb83e11c062c6458a856906b60d9c1b28b13153a2c7c2ff8e210f3a1aac388879b04e635f42d741e380ba44bc14b818f01f22c0c03c80fd01f635bc01686bf0e2233dc0f18b1108ea2a743bb8b050fa217fc30090ef163d11d614b805d01f22c0c03c8d6f1a62063c060802d08ea377c58a447588e20d642b4806e83c7030405a800d04be2c2c0d690eb1db62a740f18b14852f063c06080b501f22c0c07e80fb1ade00b405080a902de058c0b68b1d160a2c443bb826116422a745868b090402078c5498b1483c7003454c82eb08e22c7c6578358831f03e458180fd01f600b40118027001a2a6468f8b09052e030c0628b21031e2c5c2778b1503c62c140728b0d08ea05bc58e847106b238446578b1e88eb009c011800d052e030c0f18b0505222c84586860107ae031468f8b0901f22c0c03c847521d9078e2778b151642009c011800d052e030c0628d1f01f22c0c0b1847503c60f8c1eb8e03163a2c64586854708e20d945708ae91afe104c74841e381f22c0c0b184751642009c011800d052e030c0628d1f1612017403c8d6f0d7e1de40f185f888eb13bc58a818f162e2c8468f8b0901f22c0c03c80fb1ade15a42b79089163e32fc1af836506da2c745898b1904b22a720f1c0f91606058c03c8d6f004e008c00682970186031468f8b0900ba1b043a784ef162a063c58b8b2101f6078c2b4856f0bd6422458f8cbf06ca2c7437b8b1883c7347c584805d01f22c0c03c8d6f004e008c00682970186031435f877909de2c540c78b171642078c07e80fb005a2a6457d8b0b0b9617cc31990e908ea2c7c2c2835889df2c840f180270046003414b80c3018a347c58480f9160635bc2bb83e109dd063e59081e3004e008c00682970186031468f8b0901f22c0c6b783dd031e2c542bb84ef89de2c140b1908689df03143bb8a931539063e0c7829701fa03ec0168a9909de0d6432b858c89df063c33e8b2107ba009c011800d052e030c0628d1f1612017407c8b0300f203ec6b7844f197e2c740b784a9015a1dd4278418f96420f740138023001a0a5c06180c5031e2c4468f8b0900ba03e4581807901f635bc0748693162a13bc65f82ed163a0a640b78d0f1d9513be59083dd071a009c011800d052e030c062818f1622347c58480f9160603f46b780e909de1a1c58e46939642347c584857703c6009c011800d052e030c0628d1f161203e45818d6f07b2421c0b18b050eee1a4c54e44ef80ba01e40b780ad0dbe0bb414c8eca83c7347c58484ef163e078c58a836d098f414454e41e39a3e2c240f18b20852f0a5c68f8b0901f203f40f38b191642) (ReplayFast.packedGroup 6 0x7cc58f85ff16321844401880119e1004e0098b1d07c607cc58f8777160a34e4586401383e62c7c0098777160a0544054816702c62c4458190e90de105460f98b1f161a44bc0a889a083e707cc586910b06fe2c640f38777160a028c580910303df0f4c0b2845703de00445b2421380460ab20f9c36d162907be0b28457004907b61e98db683a32c34301912f03e606cc0dd8b0703a22c2a0dec1bd177906b61f78a99161a06b41ac846b03e907860f3826104ba2c445858b2102e201ec68941ad83ce0bfc185831316262c5c1e88b210c0241e20d0c201225e1a9c6b4418f962600ec1f88483040201a41e48dbd162e0e2c356874f0402092c897908906be113c2d88cef160a2c7423881411b1a2c420a0cb0102e21b52095c24f225e3cbc58490f11525048e2a0856481fb00e4127912f152601ac58486a300ca1c04006824f14762a4c5859059161102967418b028147008c006812c80eb0f743979057089e017c03e8b0d00460034897878502e24412037c1691d11009e1ad8b1300760d9458f802907ce019c1f8800d018603141488b0d00d62c142ff86a30d561cec38880750fa22c42011c06f162a44b45908b0d00de2c540f78b090aee063c58e80a303c2029407e8b011ade008c01390f10282059458287771c4a2a746eb8b18814702940f78b0900de2c5407e8b011ade028c0918b210aee1b4c588825f161a2c2c8788cb904a22c6437c87391d1a31ec58b83ad1625028e59080a31606063c58e84bd162e129c05281ef161201bc58a85770e790296091806f162a03f458084571636113c0f78b09031e2c740518b030046009c052816502e22c145888777153a2c840958e251632375c586412b8a4a02d40608e8f05ba0682052c1ef161201bc58a81ed1622029412f8b0d16162c8403d81ad0aee43c476f40a5889e02941098b20814b03f458081ef161202940f68b1100de2c5422b8b1b00b635bc69886a7052e0a6c5868201040604aa14dc1ef1612028c58180fd1602016c6b7802b15f62c2c4cd82e504520bbc6798b0c852f07942b88d690255029622780a483db03f4580844f03de2c2414480a5964207b40f78b0900de2c5407e8b0100b635bc2bb80a5042701bc58a81ef161215dc0c78b1d01462c0c0118027001a01ec03e87f516162c5c1f684bd0186311c2e58f7083db07bc584818f163a028c581806f162a003406081ed00f601f45858b17097a2c8428785cb0aee3dc43fa41ed961a07bc58480fd1602016c6b78d310de62c840378b151ade15dc87881ec83df063c58e806f162a03f4580805b1ade003468f80c104ba09845858b11161a01ec0b8912f0d821d040f78213160a0a5c22784570a0e149458d4297852e15a407e8b0100b6347c586912f1ade0974585807b04c22c440b88d311a5a01bc88b42139a3e0a5c0c78b1d04ba2c2c03d8d6f161a44bc07e8b0100b6098458881710d821d040f787850dc6030400682f10426436488a421382e2113c6b1850683df028c581806f162a129c25e87cf162d078e1f689ec83c3008c013800d018a079c06183e91631063e015818f16123454588818f16122c3489780fd160205cc0378b1508b6135c0518b03020200ac0fa81f11df644520c7cb0d164244bc07e8b0102e601bc58a845b1ade15dc87881419c6207841a8412b9af22a72051cb210146048e8978b0c814701bc58a83e101462c2407e8b0102d601e402d8d6f0d7e33dc58690f109e23b6c54e80071a31029635f86c119ee1ce46ec81ee81470a5c0158d151622028c58f858300de2c5459083e101fa2c040b5807900b635bc074802d00562c3489781f121161ae40608b0b0db60a6c0a084a71ce9028e07e806f026e166481a88050b1e18b4081406f831e2a740528569024603f45808d6f02562c241448b11161e01bc050816502d62c1458182f305ca2c2c58681ad040207ac688913e80df04ac5848b0d031e2a7405180a50ad235bc8978201100e01ba095c18f153a028c052812301fa2c0402d802b0b12422c0f88b21163e2c3458582610bfe44bc1068b1102e204ac74a82c50e22424a0c7c0a50ad2048c07e8b0100561ddc582816503c6063c58841e381fa2c043bb8b0502ca028c0528023004e00341aa836706da210458c8b1f0186079c1308b21161a2684584418f85122c240f88eaf223d028e0518a9d164205461b38de08147028c0528151163e083458641518b12414458440a382a2028c6b4415182a2443c58c4151879e03a405480fd16021a8c3668125089e0294006836306ca2c6c58f8455163a2c3410681510822141c2868e4d0d2e213424284891141054635587110d46344405183cf0246008c013800d01860544584826120b22c845888b0b22460b140954151814a15a409180fd1602008c006828904a22c447348b0a814b03f458080e9005a05441ac844f03c62c641b38a9d031e02a405181251a0202920c7cb0d02a2078c58c8367153a0d9458f80fd16020034897820d031e05940b88b0516220a441758b2083c703f45808d6f07e2079c0f18b1d04262a7416a80a902e205ac5888b03161a12ec585834d06be2c4c68686ad0e9e0f241fd83a11d922e4a214c03b03ce36f41fd8b1707423b221a6ca9d03ce2c7c8568603041a1aac3888f0521690b561098a9d03ce443c0c74213805a05441ac81e3163a))) (q (q (ReplayFast.packedGroup 6 0x49e00984c681fb01ec03c90f4801f2c3401980c500262a7402c80a316022c440b8800f1a621bcc3c286a301fa2c24144812681fb004c54e80fd028300e458381b3006602d40f840fd81462c04588817100262a7402c8033018a003c3c286a3016a3cdc07e8b06801f2c440518b01006602d403d8003001e2c2c0a08b07036a06140a886a31a22063c79b8b08831f0a240f44185806602d40098a9d0402449a0a8c033018a004c0358a9c8283028c5808b1100262a74103912516120a243ff412b8a4a078a07ec013153a081c01980c500d5019e3548d0c806703f458a815100660fbc70b8b1c806703f458a8013153a2c340198b09040205440c78b0102e22c4400680671642050458c86011cd22c2c095824b225e061435186ab1a221c441288273197a15a41148b0719d60d620c7c12b042506160098a9d161a00cc5848201225e35a2095c0fd162a0d5c0c28b1102a2050458c812b01fa2c540098a9d161a00cc5848201225e00340d08b0102e62c742318b1b16420bac6b48b1f06be063a0d0c141163203f458a801308d211c458d8461163906160a880fd162a05c40ba81e682a3050458c812b01fa2c540338b0d00662c241258013153a08048978023001a06845858185162600ec0a890670d4601f40078d11162e07a41f58e69052d06160958b0d00662c241258013153a08048978059030a34c459081ad0ad2201a0d6c0fd162a00cc584835f0fea15bc58f41a182562c340198b090496004c54e912f00b201ec698818580262a74586803303422c220a8c03b220105060a08b1700fa2c8407e8b1507ce04ac58680331612092c0098a9d040244bc0068365034213bc58f870d0f4217fc2b782eb224617dc1648b1082832c8409580fd162a2c340198b090496004c54e8201225e0544588818521120d9458f81411d8a11c40ba8b1c830b00cc00680fd162a2c34590815116222c241258013153a0804897802306ae04bc0a0415181fa2c541f3812b00262a7458680331612080400682d2825703f458a8067161a00cc584824b00262a74100912f001a0f3c0518141162239a4585910f16322c841ad8b13007601ac1b286a3163e34442b7825081fb2c840098a9d161a00cc584824b040244bc54940bb9bae2c8203ac4b3028d019602c8d60806703f45908b0d00ea2c6430083d704ba2c2c03d82611622091c05d8065225e004c54e8023001a074458381b30256061458a8033163a06b42b48357025e2c040b88eae8067004c54e8059004605d4898878500661d140a84185830a15a4797418589f22c7c30082c503b504ae0098a9d161a03f4123825d161601d458c807b041a2c7c0c28b15037a04aa0c2c589047a06b458e412b9626004c54e8b0d225e03f412e8b0b03a22c1c03a8b1906023cbc0098a9d00b2008c00685690f5204b469681e1160101d607e825d16162c84586912f00262a740e88b0700ea083458f836506e22c545898185025501d612e8b0b00f609845888b21048e44bc0098a9d043217fc58f836506e22c5458983e1060200ec03590670d4605d40b681670e5e01d458e8b03160a0d2458b8527089e078a10cc247164209745858261162203048978013153a0ab489f807b225e004c54e8059001a1c04391873b0f0a444c2fa817502da2c1433e82cd163a2c0c293850b04323c6c25380171e8e2c5a156c247164209845888013153a44bc1f083e3162a2c741b2835b163e2c4c71086ab0e221f4413a8b0505de37b20e8c039040e01ac3518701147506f60098a9d040e2c1c0d98cd081fb01945868013153a00340de8b191a4a2c5c0e88b1501fa081c87b41d1837a2c64032800d07ce030c0148365163d03f60de8b1900ca2c340098a9d001a074458e83e901862c8407e8b0710323a4a0e8c3d900fa2c348978013153a2c841278e170d32419c2b480391d262c1a0dec065001a06f458f80290186074458f90ff06aa2c520decb0d00262a740de8b1507a60ab42b48b21049e180416281db040e2c1c38385f283b744bc0098a9d220200cc004803b00721ea45898b070e6e156c0d9871103b608a413942c58c020f4c0098a9d225e1a8c356872f0e9e137a156cb0d00262a747498b070072081c88086ab0e22442459041bd8b1206f214bcb1105120c4212cc03b1b7908f61af8b1300262a7470b82588407004c6b48a9c83e7012c3b741e7992a2c020a8c03106160c4c0a88b1280272c840f98b1f0052018401180130ade15b45848b1506ce2c640f383d70bfa080c5838049036600c417f830b06262c4c83c8b16840707cc58f80130ad215b458a8367163217f41eb81e70ade2c240fc8b0b04aa1ddc582836b163614641fe874d0e222c34104822b04e5004e1018b1900262c5411e8b0921e62c3211ec29703f22c2c0f98b1f1e5e2c3411e8b07041208ac4c9429780262c541f081f3163e080c58c837316260c041a58d2d00be00a43bb8b0500c2008c0068593052e01240d980310a923c54580908b0f6205945868b0b162244bc888429783e6004c2c9820316320dcc29f908b052d0a6e1278d30852f07cc58f820316320dcc86d89908407004c58a81f321fa2c7a0a8cee3162d004e0f98b1f005201840118013161a080c1048b09160e01240d9803106160c5c8474013961a004c5848edd0eee2c1468a8b1102ce0bc41b38b1907ae) (ReplayFast.packedGroup 6 0x5ec0ce811d20fa13246a38d3b05da0304123825f069a386444185dd0bae171c2ea839d05ca107c88e8d95171221241158b45188608cc5fb422b845e2d241158b3e845f08b41178c0485cb386409b84c901c213046d18527088e1dbc0258049109a225c42982e500b606cc49ec835021221b244bc991127a225a4c8c84902aa0acc411493d801a2cbc42382bf1039225e5c08b850c022e0a2e3c62d0b8e1312441c25f1c7a19ea426c829056a0b044f341b3801a01e41728b2f036605ac5c18b81170a21061eb8f5c907f31b42ff8c4a89eb132427a84c2903332cc343481380f60924698480d8732003a2abc59f0aad202e0c18148900f0cdc35e480589163362401c5b715e11e8e06687a2900340bc7c947ff86ca202a368c6d10dcd1f3e23f831908f91c3e06a82710e1e065a368c6d10d0d1f3644b810910c9095e12b885a8f470e943d147a9883a39623d1c3d10d5d1e864508837021221ba12bc8230212220a129c25704a630423ceca1305620afc49e477f857e0ad4504477981f643ea3bbc2cb1a811d6e51782b114b91a660b18698898f151c263474182c640c20f7c0d703dd1cf606b8f268d03191c34047378c722032399c07b21611c8606890ac8e3f0804743471d87b22aaa38ac3a31b1d1436267850c8433134410c42c980c20b22386c3d31bc91c2e2a38ae88e13031c84c4707806a2a3a37cc45320bd1bce0a690548de3178c12244bf899612fa35ec5d90d791b562eb8e1e877f037c1df46d380c24102362c4c91399140e2eb860e8287140c0a1444b86160c5422546bf83b207740da8eb08d7303745da41a1897a068234dc05319b91a6606490d48d27044c08b80551cad1a1e0b590a68bf308b48544075830603cc03a45f5899e128429645f184c207da2e9c321091642e22d8cf5f0cc9163e29b8ff90b363dcc0f0458d89ba340a13dc64d04f5162e2f482a31f0a3f422c3c5df0b82413a2c1c77f1a3915de1c58dc30711159e2de8ebe8aa3384c23e45498c3a0a3229fc5eb1ed23daa286c4a1088d117e22f865e85d317ac17444f9899e38fa278c5371fe513be1908f8d1ee6154a26fc4df0186140c50044df8a021a22263ce1f0baa1774647418f8bd6063a25dc4d308890b961728b2716490a0e1418e04896f11f4078847688eb17ac341906f0af511be0fb8261054911ae2508e5688c307146714429856227a2213c3d307f50f260208327212202321a8c5350b9d0d36058862d179d0c5e1e98e1a824705940c940a58a8202c42f281230796013c11b80a486230cdc2b342eb95ee0e9457a42e5810e2c9c5d28233175d0b5601a803f00822b5a169c0b51f590b36419889d021221aa164c0e11d450b161ef851508a60d24867848c855b11fc14b83848537082c2a880711dde0caa14bc3e5073d0a4607684fc851303dc213427381e605dc0a3425d81ba09460268098847b176c55642198c42327210ac5a705d1084e1098215159e07f45ec4215840e07ec566421397a62b2c1008bd084071774110824283d70fd430241e98f121c4c38a855483cf178c30941e38b5a3a9c6a5821083c30c842a941db820a3bf20e8c02d0042044a0ded0c1113906ee04283ed1d0106ce0d9822d045e2ff41d48c00836706cc1198c3f075231020d9cbf307522fd2013c02716962d041158b46835b016c02f8b5c835329c426e8a80834f05dc5f841a183063fc20c7c59b0a6e1d6a0c2c6c7021905462dd8ee68283121c7c641278c4219ea07ec1890a1902ee2ee82210ba502c61cc8df2814b025c06f8ccc81472b245e681fd1789019607981468067035414d4027804e31141178c06804f08cc1168bf88047035c6ff401380a24092007c5db1c3d00360078b091dc20032007c7cd001b00cc0078013001a443c1484013961a004c54e820100462c22006c00f002600cc0738b05225a2c5405a8a9d001a2c240138b20801b00cc05a90f700262a745868033018a02d4006909d0d461aac380871100ca2c2c6d480b11621019635587110d461cec586800f225a2c5401980c503f215a42c48b21163e17fc89187d105de2c44808867d0be1008e586800f00262a743848033016a004c54e8b0d041a2c7c76b912d1629003e00780651612008c0098a9d0f6220fa011c033014a0544351870101462c040b58b03001e01945848b0d018a02d40098a9d004600347418b0b1b2602c60d58214814b003c0328b09014a00cc0628013153a01640a08d18814b008c0068a9900f601f403c8b0b162e2c0c0dd82a11336052c2ee84b70cf5019600780a3160200cc06280b500262a74011800d024e019458381a901761a8c3808b0f161a085458580b105e62c146538079014902c60098a9d001a019458381a90066031405a800f024e02ec3518d1103d21c045868215161607ac0518b0101fa0b946b2816b16050196093800f01462c0401980c500262a74586806505de02ec35486ab01621ba43888b0504e2059416090e68177049c0a840b185e62c3a032cb0d024e003c0518b010066004c54e80fd00ca0594582829102a21a8c3568d110e9e02c405d8b14816300cc0518b0102ca2c141488173163a05ac5818127016e02c40578013153a008c54c8e27030a2c4c1e48428830b015c1858031034e32ac0f5846f0ad2370a0a8c033018a080a032c1270066031400980651539)) (q (ReplayFast.packedGroup 6 0x30aa125cc711fb62d646278c6b186e2f940b483d500ee092c02e8b4c95df07944c44add9a2a0bea487c90f15de2b741008c02921f305c4878bee969b03246834b4b816a02f40ce4b49806e00d40064b47819e065a5a2c3e90a5d1a3683e90970d191ed63da8608967f039420a4a0589ba14fa24dc4cf094a126c20e90070caa3f2c1af84b68a3f0e8c1d48b5283c3078483441eb87ea07ac28f8f3b0c12421412781691a11121e2438a048487020c03f8242928b0afc4a24b2fa1120e12596c8610916219a412ca6b10492c8645c83f5112129ae15b82ba904b209415f885c85770aec40f493d927a227a2e9c0c716410e7624585d281b303641ce453f8c8a14fa2fcc0c70bf127fe06b8a6a909b035c4ff4317819e0c5a2a1c5c310990cce2a183328bab01e42ea4b2987a241e214dc03905352c9e1f090c89083093c4204b258b523da2590c0411bf12b3e01b8dd08a7f16a429f4aa581aa444a011c169004529ae1e98de693ff05a485949cb9faa2b3a41fc2e305c22a92337c66f107d26c64d885ab14c10c5618a8c7c936729ac2d589b29203272c48088e49097212c1608907091624324fdc9ff091627ea480c2b312012c7e15f88d4963b0afc7ce4b15857e2c7447349ab94aa16ac4d54a97857e20d253ac2bf125128fe58a8a3e94df19043218a4c943b3dbc15f8f94929328747d5894894d3125c72145918b263d442c8835b202506ce53781b293871674454498993862a5c86e8bbe91a33e7c53441a98352136c53a48cf857e0af4467465b8cb6233c15e88d08cb70afc160898886af196c1ab8497083a12dc80349cb85820ad44e5409f9c52027a58ec2bd1f612c4e2f48e06912f225c58982c112252c6e15f88da963303c48864b17817a3f3a1a1ce010d110cce1998342962b0afc4c04b13857a225a588d0bf113d2c3e6a385330822346a400c5e710012c3605a80c108292c2e2cc86bc961306242854b0786761af2582c0b5013129fe84483c6933b20c44478089109d027e04f903307151696264867a826f19742ce85ab026e0afc4ce41b3836629fa0dec1bd0b4a16744214b0381663faa580c4dd13d12bee19e838b008e113257bc4050826030a1a6c547069929a68048a68898b060c262439b9266139449a423f847e0e6c1204af5a08a111a543c6790c19298e51e82b114c5287615d82bf143925a671a896893732a1c2d689b895e32b2456747a982f633b40ce4495892a1ea2574c41b1525284e2eb8e0f0d161a3c315862714260a9a573c2fb1c1e1a3c5c88fa48d272d8c3494aa7838a20223f0c1790265066e05b80bf03350bae3f082eb074a0e8c5a642eb98a60ea45a741b185d606c41d183a9154d1f865a88c59074e31522f1c7e10bc52b863f0903c8d371f8434d48018fc220022c5c7e10b1506ee3f081ba85131f8414440138fc2004a56bc7e120d528063f08a00959f1f847ec4acd8fc240ea565c7e11a452b263f08dea955b1f847e8433f8fc20cfa555c7e11d452aa63f08e68954b1f8473c4a9d8fc238ba061c7e1018500c63f0803095331f8463c4a818a6e192c67c46178b4e2a020f0c61b03c118562f48d488ba70c842e986150c2e3ae42a94a059f722812549c1cd0b3e31ca547c02b1fdd2a067dc8f6094e708847e180ba854329cc1508bce94e7176c1cc85d0945f28bc3194a718502044a517c7e11b65284e0d085cc93db13346ac49e98912198a198c33109750bae1758aa493cf0c0419349dd8912332a4ecc639099e394a4e6cb79156607f45b649c58996391a4dbc1fd175112864e284a10c523ca24d0c3d30691266e253813c932b116c5d645838912160a4c8c0a11a51260e0b4819292cf194c33849158a6e3f7a487c20715cd23a629b859b0aa50c7e267831e91c3089415548dd91ee243c4ec489791f60afc4ee41c38c660a8c0e14883871a31da429c3370685205e2e188168ac7170c33686270ac5213631386290946331a425c9d709162742149c3a50f4d02e605c82928f4325bc4b384e512f519be2fe860318a117de70c86ef09a2369a2f1c0811ea902e605c8159029a2ca2012cbe70a3231ba008cb65002200922eac07700fa2cb225cc4b907da0c622e3c3e1069d165e1eb824f0c0217da2abc3d1074a0fe46a2808e89ef178c6bb44f5893e137e267844c88570c0421544c388ae1154624442b80be0f84697432b8862010c195439d87ae18041fe439b809e07721a6ce3b11d50bb615a82b11229087e2ee854d043e173a172d13302490b2603c8d5684bf1154343418183020a7c568422f81a208347748e20845714dc0e68556836729cc54541ad8b8a42f209bc13711c2167446e41378b3e16ac4c1412f825e2f8c2898fda825f14547ed411d857e0af4474406180960d12013c17b01c2067409b822b09ae3c840b78d471a7603840bd80610992047412f84c309820b2404283990c5218b421580c30b9e091c13090830bba175c097822f0a56009c1c0866e804f0ddc2418e1906d60e042cb8027109200340d689bd172e2e3c5ce80411e3d009e70c81b316e61e84166859d004e071464541b39c3206b46ca81b2845f3864296867106ce0dfc2cb8d95137a009c424884b173508ae070817b00c204dc0ce819b099208bc12f822b05ae030c73c8631206d097e1cd84f4845f0b7427b8ea90c52137a115c13701c2) (ReplayFast.packedGroup 6 0xadc15d811f823e0afc0a0881d0cba16641a887548283047c15f8141023e20740e281e08283047c15f8141023e20740e282b505820e741cd863903b20c8c22f82dd1d8612c46d584c705bd117e6718bf914210c8e50189e1142e0c8c646439b903a071467189cf0736054451484e113f6190c73e832108bd138630b8dab140d0e7640e81c519c60e7433087c30f121564190894308bf281c2708a26873b190c4fe8a031bfa27da0f0cce3143e07847cd439b946a0e7451541418c7a047c40e81c5057e350c15a8ce3191a1f0c29a87890ab20c7419081410736117c43684870e6e076427a83f51b562c043bf44f58a6a38ec506445f8bae2a8422f8487942238ec4ed439b97ca38ec58e4141903a250c58e8323140d047e08f81410b5619dc4714141903a07140a08ce3129623ac0f0cdab1259050640e81c50736047c0a081e1090e338c32182bd0cc21f0c3e487cb03d240fc34f8783020a0c744e28a6909ea14e447882df130225dc4b58b2f12e114e674e8ae703b113d64bd898512da117c24487fa890f20740e28ce3124e2c546d58bac83c320740e281e10c8619845f187c283c3276458a4141903a07140f0814112362544321894119c6403c50e41e1903a0714243864319c619843e181e112be2e54270cdab1639121e48f839d124505060a0864319c6121c33087c303c2257c5a08b94890f258c1908e7a828324ac48f83210562156448c878f1bfa1d640a0892087370e6c2d38be712250e6e08f8917120623fc321881d038a0e6c31c8ce30cc224443e186570f121a2c2ac82db063a26b408e873709620b7a1cdc907130e121c4868d211211047e40e811f0b32169c2d588df06a33b9c0ec411f903a0714671863d0cfa350c64687c30a6a186c30e87890e261dac2ac831d0642047c15882bd050e04141a889c509ea29a41fb84e108be19f46a187c30ed60fdc3e5878311e238ec3ce893307362fba270c93b11f225c405d838d0f5d117e2dd86d487ef24dc47a896f0f42401405d4351857a23bc5ca83238bba08841a8411f838a350c3e187890ab20c84191831d0f961e0c31e8c8d0a7614e430d8ce311fe1fe43fb8911120e26b448687371212122471a84dd0cc6117c27082d1059e0fdc08f86948e6f1cdc53481b7174126b61908907128727640ec48fb8b5a26b221bc321086d23c647a88f107ea23ea4a0c941090e250a600d08b21752f9e2cc90bc97b32efc5d74987920e0e7448247fd97ce21a23fdc9870ff61ff40f54b799c322ed41c245799ed6114c2bc4a0f9e66211a4e9c9d30582242249cc939141d2d0616d8ec090ef02245a044f18b3e13c243ac5bb10ed205e31c8874872f152c1cb433188420cc22a1c543102d2ca62ce8d7a945b035c64248f386062ca22c6c6470b1904be26b812e8b1702042c5469389961a4c72644c78a8e131c51090b710a9222632e8bd88cef19742cc90bd137a23cc32b854721161a2c5bc85cf0cee2222514ca2d14512ff64fb82b511fd2fee1108f3d1e712fe616d904697ef275c4e98d5113a9273e4eb89cf073a27425fac40f0a052fce15f88e297df122479d4be38f122f8a0f0c78903c12f9e15f8830946f073481f493985620afc49c46498c920b0c8234a2d946e0e745164be5940e0e745064be383d215640828be2944f289c1908a2a91fb23f415e8fc691fb278415f88fc83c30c840f04be3863a13d25ecc29505ed2f4e2f882fa9203212c58e8d99120109860fb826105ed155e0668556968b2d142994439887235345c3c7cd1059240624582bf12ed047608e890095732ddc5c3820715712f461b88f78979f0b2c3244bcd857e249a5e2c29520e52ef615f891e903b2ef440e8f13177f0afc7a7481d903a2ef65cb8f13175f216c15a881e975b0afc158891897532754160890a974b0afc4aa4b9d857e25e2509c2db14252e6e5c7890c963b2c747d94b97972e207615f82bd10392e5e42382c1103d2e4e47a82bd12192e3e16082bf13ad2e3648282bd11d91c3e12682f10e1d2e2e26484c096cf175c2dd8d768dab2d9c36a908b08fe164a5c2c0b31fc5117e320845e97072a3c6734b818bbe17046bb4b799d8612e476c42419a0a090257bc0b31fa52bb60258c9f21292b965f68ae503f62bb24ddcaf70c1d23ce2cc870b137523c647a88f313ba23c213dc27b0586383a16ec2dd1d81131e2a384c7144112c632b85dd0962387a16fc6570bba387c761868b07da0b7c28344b1896219ea4accb7912b2106c4ad4a79a0fa04cc0bc82fa89f311ec27c4a6d94f229b25bcc419082e2592597c3f513b92b9e57382dd05be2bdc7d2468f91ea23c463b88f288f7405c2bb414ba04e052c0c1868e851300c414480f108f512c62588688951b0de42224a678a6e15ea1e2cb2f078912ae2558c750832299a350c5db190d138684284e10d4121de2a38f8a90eb134c6ac458f90ee21d443f887d10e621ec2c78878835306a45464b65862617325b1c4070bb606925aec50f0a612a7e1ac83849507353c5414397872e37ca542cbfb098129f614b847f070506a60d48a8509b229f2546c1a91519120623d83690901296652c86609313262454f4b5983ca20ca5a9cb93171a2e2a39bc5470e6d2d4655781fb15612d3e1068c4c931302e40fe89888ae3448483380c716a115be5a7856f0ae2315a5a7cc1f0ada))))) (q (q (q (ReplayFast.packedGroup 6 0x304c1388bcb029e058c2e985f901160a447678c21182208a45bd83e100a6307c2e585c90ffe3c8a138c6a50d621a8c2e88c1d1826093c0718ae300b2037c5a1803500ee03945ed80c504e22a943c28c1b02ca2eac07c840b074e414c610440b811e08b47418c1084e30f841ee8c1f1842102c764418d8d561c4435286b10d4e304c1278ae300b22b545f58f071df2367c1198b7b074e053c1388c21179606340798ecf1e860f8c61345d19826093c0718ae300b2037c5a1803500ee03945ed80c506b6307c1f090df0d461e140b4816302ca309c2ddcbcb175603e46fa42d388ca2eaa0cdc7450dc6034428c819704da3d32081c19b05a6178c03181028b6b033c68541fb83f6243a2d8c4dd0fba1a022c5c87910e60fd443f4579912a23341fa88be8acb12f442a455590d221c40c7886c8a8b1214433453b8c7e24545444539803e42aa280c07b1bdd13ee2fe83fa896712cc28244f99dee0d742da41b98bae088483f823f037238ea27ac45308b62eea270cb491a51131e2ef860c898718cc65580ff15ad12c62ef85c10c1912be2a08e4488c3017c03e83d91a610c3e078830f0d3506ce23081b314f512262448f8084fb09f47b544ad8b3e14dc2be448b87a20e8c3ea429f853e39921efc6cd0e5e116c1ef8b611e15121e01d8d292186033c5f04475951e32aa230c1b3150510260988133003a02cc3b743b1881231321d7c3af076110262618bb308a62ec20fdc40908c211d40fd8ae508ae2afa23acad908ae2af2230cbed040e08045d144098812115c5d389b71581117e22d8afe886b1454453442983ca23e2206cb59104110265728bfe87ef17c466b43cb893e13e21cdc38115190b7615f82dc872f307c1ef8c26872b24f456f85eb0599075624282de83a7074c0ea8eb486a3422466d434d81a23bc216ec4db05b9074e2f3854503a615920eac62d03aa2a62191c4cd0c290bb6322847485c7422425f42e1863a1af216fc4dd0577146c72d8f6a856f206c15f883c842b085441d81cd108d0ace1768a15057e24fa154c2a913be0acc50a42a9857a10a213ecd3511d108c6265841f150908560e78ff4840742344338f3b10bd076e05b840b153d071e86389e682871e543eb85788283087c0ee4137805e3d6a088cc01144102560a18111069a04dc088811f028223ac4968dab012a118450e40958bb60884101809501260e5c03f8aad139620fc1ca85d08283047c088814102862894475894d04420e5c0e38215058608c20e3c8eb0bd636ac50e4141823e176c0a081c71d3a050c5fd82e305c226ea0e3c1410222076c16f81c7056e05040ed82df023e04440e38143055209f41618a250fa6136c4a242a98222251a13ec221072e08c671c858b0551071e50186610f8232044968a2514360aec50c864913f1050e088892c828323ac088c11f022205042cc8d710286151c71d85a70f39050e2ce85a7147d050608885a7112e044408f84090b3236c2088c111028605045fc8bbe8283050415f883882ab0afc49541438222050c5fc8bae8287050443841118222205c08f41118282047c1cd811111fa047415e85db057e2c7447a848b0cca16c43e1831d0ea61dac0a18351083220142578b29071a387c47c41118736050408f811111ca27844e889d7091619942d887c3023a0c743a9876b028627544028155095a33245fb41118736212c0a083230736047447e811f0bb619943e187c90f121d4c3b5869f05822e6c44b8b1d0ff223fc3fb8e4b0c860c740a1890b08322014257838d1c3e276c29b8ce31e661ee40e3823104fa1824088873f0e29050e16d8fd5099a050c5118ccd079627b428080df0c42402c061439b823a047c0a088fd09a23564310862505b633048058fcd207213ea191c141023a076c50988fc83b7076c08f41e18e4635b20edc40d0bc2183a0a0c11f0bb6350c3e08c810f861dac31e845f05be0e6c21a8141057e0ad40ed81e1158a136c34282c3208e1e742f58a110a8e121c20d8419141237a450341e18c7a28347898aa71c75076e6a187c1190228cc5058e3b0c5e151c71c8fe11461050621a839b05be117c08f85db1a861f0464087c30ed618f40ed83f7158a136c34282c3208e1e7419185eb059605042a38487083610644998de903c10fde6a187c1190225cc48582b1126a38ec31785471c723f844b841db886a0e6c11482df08be047c48688d912f2076c0e6895d1ea618620edcd430f861dac3c4867d121a23644bc82b11d4a073429a861b0ab218641fb831d03b510d61cd811f08123e921cdc2df08be047c21a889707360afc160884687370e6c6a187c119021f0c3c4854f17262b142f584b10a6a151c34e85548963350c1cd8b930bb61f0c3b58487083610642e68b1d071a37a434782bd13a5121e69b87ae886b0b7c1cd845f1a861f2c3c187c30ea618f408f854f1f8a2c747d484190cb6240421a84b11e2e202424344b1971e056c7274487823a0a642a78f1719c623e415e848685bf0b7c08f42a1873202ec539862d0541117e08f84d11ab20e763118b971c762f621cdcba9057e0d467dd8ba886472eb45fe42df93da188c11e411f8a9e047a16ec4dd12c907864ae895b179e24c20a0c977124e25c45e7893a823f050408f81e10a8e0afc1588b8d1c7624ba0f0c141023e20740e28ce31749050642f811f823e) (q (ReplayFast.packedGroup 6 0x2d0c06e8bdb01be308c28c8c1306be30a430a872082bb03f4612800915c603945a180dd17b6037c61185191826185424340e581ca304c0048ae302af037c61187090d5a1d3c6938c2a826b0f4461040e589c6304c0048ae301be308c1d083a50752308460e830d0aca2f2c11a81570f7d02b654d867a80cb09c45bd400981fa309427180df1846031405980db01c22d0c5ed8519015a30741d4800902b2053c5bd8bcb04e2019461084a707a2078478e400981b62d0c06f8c23015a30741d48009183e03f461280e117b6146460980c51b9e1ad43a783ff0c060db461440ad8012012e1b08c1e8013036c5a1807701c22f6c60980fd184a138c06f8c23018a02bc54d815d183a012c00483a1074a308418684b9214615942538bcb029e058c056813d01d203bc5178135175502b61e9805f0a321b8436f86d90e9e02b4371873d04d20652004c0df18460f4c0708bdb01b62d0c07e8c2509c602cc4ff87490e8e34b435b86b11e022dec15780090692113c22b80e4855f036c5a180e117b63c045bd80c5016602342cb8259829e129c0cfc065179505760708bdb01b62d0c06f8c23075201044ff87491a5a1ca482e89e7115e2eac217811516f503f606f8c23018a096460f80fd16860574609819f183a0ea41c08c290c0607b621387491a5a15bc0f6419f86ee057607e8b4301be308c12c8c1f07a6138c571813f1826057430882af0c8607145ed8c1301be308c1e986110b3200d406283010a061c1c0cf86b30d6a34b4394874f0e1a07b41948f4907f6192c5338e5d1e7d067e05b80b51826149406f8c23018a1e9c114822d04d63044213819f1cfe1d2480e8d2d1d1e113c38645038d4a1ac411a87a6855f304c5f586451aaa3be20aec0fd18262b8c5a180df18460ea460e815d0d4e0dd4310415d8742138c07e8b4301be308c1d28c21075230741868565179602dc12c8c1f027e2f6c60983d300be135c3a4861707ea0574747850306ea22d477989b50b06271a0aec465175605ac7678c2a827f2d0c571803501be308c1e980c50cae1a3c35986dd0dce1cfc3a4815d183a04fc1fc869907420e940c8cbcb214a308209fc0df184603142888af7094e165c1d28c21097a2f2c0a7816303220abc09f4597818a02cc780808d0e3a172a0aec15d1bf503f612c84e301b62b8c60985b3183a03f4390867681fb037c61184e304b2307c06d8ae301ba2f6c34785b3183a304c1e980c5016e1a8c35586ad0e761c443a7868507fa14441ba8c29116a1f4460d80fd0cfa30ac2b785968d1f113c232831717551a2e22790568d0b138c12c85b3183a304c06f8c230c0619de1ba8c288b67304c06d8ae301be308c60f80c5007634a435186ad0d4e1d3c2d986658c0230aa2d9c0df18461cbc386844f01ba2f6c60983d300be031477183fd184214440d08bcb00f2058c2d7c0331855096627180df18460d742318c1d06d230a43328b4301b62b8c45a8c131c42180c35582590f36308484485690b5e02542d946658cca304a27dc3d709f519961ae8c1d01be308c1d4836906d62b8c308861b87ae30aa308c0df1846031461486210c0639b2271c61b011302cc05a80b701be308c613851717b62a745a180e115c600d46098513184a138c1fa83a9183a30ac127808920f60dd438f408998460ea460e8c13045208cc116808917d6304402b8f230ab622d430888de89c702cc05a80b701be308c28b8bdb153a2d0c03b80e115c6016460983d51856093c30088411e92138c6e2874c8c870dd460e461b984e186c60f864301b22d0a331cc130c06196e1bc8c2881b330ac06c8c128caf1a9c38440d980ee017c06f8c2307aa0314059824f01b21d143c282c902e62f2c5d580f90259190e3218c268c93122c3a386b70e2919165718ad5220e2faa30ac6ad0e9e1852321cc1301be308c30a80dd17b6036c57180df1846031431c86188c37186c31ccc130c4b093c615462386c22b8a310c71f0e0d187606f8c23018a0fe41d18c1d0c131824609461b984e17245a180db01ba304c30b8ae317b6037c61180c50c3301643a487450d4e008c0018d288c2f037c611861581b230aa2e4c0df1846309c1ea80c500ee17245d5805b02e61e1436087450ef60fe41d083a9074a3074610847f094e13ac22a85e186ba30922e4c0df1846309c1ea80c50b922f6c0708ae3182601642f082c90c1f38345e54609a1f20d7c61445e1806a037c61180c50d461d1403583f90e3e0ea42e8c35f1839172603b80df1846309c1ea85c9089e1744011805908122b8a2e8c0df18460314351874507f20ea460e836121322b8a2e4cc2702d201dc06f8c2307aa03142e887851ffa1d1425383f907420e942e445d18316037c02c8ae306d614c43f945cb96f609c461045c988fe3082205cf23182109c60a78bcb01e63c3a0c6cf431795037e06f8c2a81cb37745d540df81c62b8c06f8b43006a0314694818d183e0f842058c271826093c0718ae300b2037c5a1807701ca2f6c06286a304e21e140b18bca831b06341b18c248817063461285d1183a304c0718ae300b2037c5a180e517b60f8c0b48ecf0d4e38841bd8c28831b304c12780e315c6016406f8b43006a01dc0728bdb018a437c351818d184e0f8c0b48784831b031407180df168603945ed85d1183a2b8c01a90df031a1a9435886a700b2) (ReplayFast.packedGroup 6 0x94c0018c2702ea08b401f8ae301c22f6c0ac818b16f500fe06f8c230006309c1ea80090c5e18ac31880c5153601a402c803522421e8c3578ad518420ea42618c1c800f001c0018088800f001c5a18003184e00fc05385c901b2307a01fc0c501be308c0018c2707aa001c5a1803f17b603845718c1300e6014460e800909d6113c0328bab0ef2306c12680fc80e700d43b987710eea1a9c358874b0e0e022c13583fc807f001c5a180df1846000c61383d500120314059851702d200fc5d58051183a0194275877b0dd6064a032c003184e116c22a85e1183d01461d490031b9d001e00480b3000e00fe07d812c800f037c6118003184e03745ed851701b62b8c0628bab02461b9c37186a707be121c03985d1183d000e00480df018a000c0728bdb00a2001c60e803f15c6121c01d86a30d521b6437480ab1796019409487e680cb01945a180e517b602ac5e5814d16f6013400480f5022502ae0038c1d01be039401f8ae3090e1a8c3918009184602cc07f81471e8602aa032c007183a037c072803f15c6121c351872317b6002461180b3029e01945e58c2101fe051c2538f1c807f03945ed80090166036c5a1803f029e05645e58b7b15a2062e0238a7080270ea40098c1282bb0dac60f41298326304c28882f115ee306c2538779027a03bc5d5403f800e307406f8c2301b6304c5a183a90027373c35a874f1e9230aa003c01315c604a40098ae301b62d0c6098009000603945ed805101be308c06280b30a3200fc0a78065179630840028ad107a2155c14c82a30002001c7868c10807f004c57180db1686002400180e517b6014406f8c231b921bac3a7815d007e0c2c1868c1f18420e944ff415d81be308c0728bdb0012000c0288dc90dca1ac428c801315c6036c5a18c13018a376c046818b02af0e941868c2080a3059c0b28c1b0ef22eaa01fc0db168600243158631015e2a6c01f803d17d62dec07a86d2802703945ed800901be308c059806902ba2eac0b28051184a14640ab8c1f06be01cc35486ad0dd21d3c7a58195184201945a18013036e2072032c15900c9065606f8c2307a218720abc457062d004e00480b700263b5407a80ff094e2dec09fc741179501460728bdb02ba2eac0b2806900b2002406f8c23018a0d7460f83d3027e014460981570d4e204c60881c1032a01f403c8c21179603fc009419580d203945ed835d183e04fc609805902ba2eac0b280df18460f4c02881570d4e16ba0abc0690012037c611864500e606dc52040e581ca307405780b7016a304c0598a9d1686038457180090c5618c406f8c2315361c24351870102ae0e841d28c21061a15945e5818b0f7e054c5bd80f500aa00c434d81c117d628ec608418b801202d40578229046608b45f58c11036e015c556822681cb02bc05b80b5182602cc54e8b4301c22b8c004862b0c62037c61180c515360ea40728bcb1bf63a6c0a9822904662dec5f580f500a61a6c6df82ff0a9e3bc2072c0b3016a02dc54e8b4301be308c1d48c1301c22b8c0028e9a8157129c0ca4005801218bc3158631016a2a6c114822d0315000e00480df1846113c0018c1d01562b8c86186a30d5a1cbc36687230e9e1c3460f846308e230945d580050d0e306c5e590c501fe2dec0728bdb04e6129c25e81959e3a3082072c51909163d0c61040ab8006307406f8c2301b603840558c1316862f6c60f8077075211c45d5805b02ca210461540ab8006307406d8b430082037c61183a9089e1c3439886b70d620aba001c44f01be308c00180ab01520f4c1e88c1f18420d7c2388bab06c230a4004862f0c5618c406f8c23018a02dc05980b515362b8c0728bdb153a2d0c60988b5006a180c172907b01de08a41168bcb0317070c60840e595c601cc35186cd0f661a1c074818c80e72b8c45a8d6a8007113c00480df1846000c0398c2508c6119460f8bab06ee2b8c6b98cb1031501ce0398483001218ac31880e506c211f2072c0090c5618c407d847108ed01ce001800915c603940398baa81cb037c611819517b6146406281650b2a00160ca8bdb02ca113c00480df184603143d98687000a2f2c17382ef01c906562278009016e02cc05a8a9d16861c2435186cd02ba2eac0c5c68703022f2a0aec00900e703ec6fa40039836000c5a1807317b60384609824d01fa05b40b88bcb1c1a2eaa07ecae3006a304c03b8009018a419c38f8ad5036e3342039cc1b031601cc57182f501fa04a61bb8c2481fb304c178824d02ce000c5a180df1846146403b87ed169901ce0b38003168601dc227800901be308c0628059006a03f4612851901ca437c35186a90d9a1e143748253058e1a640948bcb17560a8c70a400381be308c06280db01ba2b8c6098bdb05e2059c07e8c2500e60394001819a81fb118c3478c1e81cb14646c290de8013037c611861b01ca2d0c07e8c2500122b8c06e8bdb01be308c28c8c1302ba1994756415d832a113c0ae8c1d01ca2d0c06e8bdb00122b8c27180df184602bc54d8005006e00e45bd8beb03c2307c18b8bab08e611b418741e1832a113c0ae8c1d01ca2d0c06e8bdb00122b8c27180c508e20d7c5d588b502ca0b920cac0fd184a03945a180dd17b6037c6118c130166065460f8c2b049e07bc0998baa833701640b38aa5033506560ae8c1d01fa30940048ae301ca))) (q (q (ReplayFast.packedGroup 6 0x2f40148073183e37a42278c25184610bc00082511686022460e837915c635cc3b2848d0a32144c5ed8c2702fa0672044c70d00820ea40e340739bd2308c217800106da0d7c5718c1d1cae00ec861847f04a21a9461082eb0e4e036a014cc29005202f46128091184600040398125067604b409d836101f602241aa811f0a32144c5ed8c2702fa068c570901e823f22dc08f88bc811330a4612857708f6022405f8c271bba11545d540fb993219cc07d847b05c504ee61480bd184a307c0728c9b0b260222096c091017a01cc092833b184a308c21780011f1200045da8b43089e2a6c1b08ae30e121aa43b2848f091a025428c8513133a2f6c61385dd192104966128c23183a0e2c72b838308fe30841d1888d01bb14642898bdb184e05f45f84073817a0244269833515f601ca05ec091184610bc0008441183a02f41d080dd01fb346c57140dd81a600ec86186a50d5a1c9c3a789e7183e0da406e8c28817b110460e8091184610bc07e8c1f060204940948ae3007602f486141298002346a092c441183a000406f40fd88823074000836b06d22b8c61480d321861ab43a780dd01bf0ea41288b4281bb13ec61540d1a1860e8c18180bd98d21a92048c0bd01be308407e80dd1cae024421780d081fb3074181842f089e3cd41e08b4300820e9c19387250e5a1cbc35690570e12307c1b38ae281a3309461080fb193203f41bf836515c6307c06883d9184e0fa45c8850716322f6c0b08bab019e304c22b8c2b049e004207ec00118521af485e870b082a02241f483e7184e114c60f40dd817a037c21d843f092e0dec25180dd0d7a30a485e870b1379037607d80dd097d037e048800115360f9420a80df184a10fc72a40fb8a0a229461340df812200041f28415017a120c72b839f063211fc0168445183e037c227845708a62eac077d10d184d037e1e08b43183e307485e837f15c630ac38483e10d461cbc6f240bd81220004220843d06b6309460f837306e20cec1968c2901be0eb41f28415193603d407d80bd01de309c79085e302fe2f6c284843481df05845718565179605f40c384ff17b62eac06780ef115222b42d582e481f717ec0148c1f0002030c1238c2b0ade0f8486540f5889e039622b845317562c6461340df86e20dcc571809100020d6c60f8441184a10bc61080d1184e0fa485e841481bb131481540d1860a114c16280ab17b609745a140a7a19e123a048c091014e307c06883e70662134c25d862d083a0d641b2859081b70c0c19340a7812230941d0842f014e2f6c19a8c1d0976395c180841d058a309c200850702c2060c0c38bcb175603bc22b81250d9e1b5c3938767064a025424740d98d0e2f2a053c091014e03461de8e06815f115c055cd890e11029e6128c1d0976395c20e8b9104e63bd46138bcb1756115440c86f881230e84217837d08822b8c60e803b06c6307c4f3872d0d5a34a4047c0d118250226455807b938622b2039c117022603dc2224065893e045a029ce19193a1bba028c56f069d00fe5888c9b1195008e0668be9011900267a08baa800f0ea41e44005800237c41bb8c1d17962dec0a68d5f184e0df41b58c23072e035c28b8051000734145a1400180022d0c06d8ae300b2304c0018c27000a2f6c0b480df1846145c00383d500120314059803f1822008c114823715aa35ac38786a30d521ab460d86e90e9e0a7c0cb86f7179609a4164403f80b205a428b83d500f609243998813145a1ba4353819704da35aa011c0011686036c57180591826000c613800517b605a406f8c230a2e0f54004862f0c5618c406280b51536070411381c3053a2f2c60d807905e24282000c003184e00145ed80df1846145c1ea80c500ee00fc1fc87470e8a1d2c35886e900a6213404680010046304c131809080a7014c5bd800517b6001c059814f033d00fe06f8c23075200fc60e405381be308c0018c27000a2f6c28b83d5018a00f40ac8051183a00fc801808c807f001c06f8c23016e0e841d28ed3184100160018c27001202dc05980b5153a2d0c609803f16f6014c36e8065045208b40028c11179605bc0e0822702a603b409d406580a61acc05980b5016e2a745a180e115c600d400380df184603143768293011e307461083a11da5014e05980b5016e2a745a180e10cae2b8a01fc0b3016a02dc54e8b4301c22b8c01a80070006309c004862b0c62037c61180af153603d41398bcb02de00fc03281b70d360bfc02988b503ba075c2a7855b045230741d486ed21220ca2029c0b3016a02dc54e8b4300ee038457180351826037c6118003184e0f540294065816602d405b8a9d168601dc0708ae3006a304c06f8c230006309c1ea8ad500a718942b8403f982602cc05a80b7153a2d0c0708ae301be308c029805515aa2fac60e87070466355437640078006002431880df1846129c003803f1796130433c84cd00ca2d0c0a7815317b62dec0708c1300e6014c02a8ad517d6091460e823307522632039c009094e001c01f8bcb00ca2d0c0a98b7b01ea000c790811a80cb000c00484a7007e3c845e5800701ba2f6c0a68b7b01ea046201fc0df1846000c61383d5001202cc07f8181028a306c1518175182200fc5a180db01ba2b8c6098bdb0e66145c17886e9168d00fe6098009000e03fc05981450546304403d81811836) (ReplayFast.packedGroup 6 0x1b0c3668a91017b0d9c60f408981aa362a03dc44f08b6267c5d54047808e0d840238c2315c6034c0148b7b006e14441af8d2918521ab43a7861b01b501960148b7b030e05f40c18bab17b62f2c0a68122808f1444611802916f63074023806502c20dac57190c301a61aa4374836900f60f54613852503062f6c5e5814d032501ee6148c2315c6430c356874f0a22036a032c047183a144461180650a4a309c1ea807b06d62b8a03dd0c301a61ab43a783fd06d201cc6144065808e30742888c2300522dec5ed80d706d62b8c86186a90dd204cc5d5815b0245011e0148b7b008e2eac0758c1d184630940328ae32186034c35284fd19f60afc08740738bfa30aa032cc1d184a00a45bd843106da30a464d88a10d7a36c4800889a808f011c0bc8d9102f23074611851115362b8c86186ad07161d3c2458c21211216142c08af2808f2f6c60e8c2500522dec218802916f6267c414814d179500a6014806500f630740238bab01e202246118073017a0454571819b01dd02f626784951dea14ca044c089183e01ec60e80bd06ce0d94571803b00e102f60448c1f000200a4203825116861aa437480471756144437a8bdb0d322f2c6ba8047175600a4078817f215e019437a852e808f022460f807b183a019461280290a22000402380f3179604a4571803b017a308c1b280710d461aa436686e904be309c203852704a22f6c34c8b42817b04a4571807b017a3072023c0e5179603d407b8ae3008e044a07bcbdb00f63074014851101561aa437486991b4a2d0a07ac07b183a00a407a8c270a4e308c6a38ae3017b186c05e40f581ca2f2c0328c2500521444000845504be1b5c65887670d52123421780fd0e1203be08c8b4281cb01ec03280e504e6395c08b40e581ca309c0328c2508aa022460f807b183a00a42888bdb0a620d9c57180ab0d521d94246842f022d039603d80650052384c72c8116815700ec86f408980f6019461280290a22022421784cf088a03dc0558bab08ae426c3af872f0d9a0f7c82b8687184e063461040ab80520224267807b00ca111407b8495085e30741808c251dea2f6c16280ee81130224000802900ca01ec1a384071a360e12044c065184a01ec60e800104a22d0c0448c21074e03945d5811515c6174c38480ab0d46113c22987231dea309c38e8bdb030e0962072c089184200041288b4300ca309422b80ab01f90226000825116860224611834700ca3094014851101ea2eac22b80e5072e149c5ed811b110a2f2a08dc6d10d3103d60328c2500f6307408a8ae30e121a8c39786f9184e414c08f40e580ca309403d8c1d08ae379439a8cb10d0e2f2c40e80f31cdd02260328c2500f63074014851100020f4c03980cd017a0fe457187490f3e34b482e8baa80f701946128195183e01ec61183bf1686022461080e515c603d405540e580f60492044c06500f6308c1b98ae3077e2d0c0ca8c1f00aa309438486a30d521b343748765011210bc08d80f101e62eac5e584570d0d02260328c250052144484d848d1756113c22980f11dea309c7a180e480f7065460f800100f61d243538089184206445a1870901f906461db825080f7065460f807b1ef601941e983f100aa00a4288812915c6034c1fc83a1068a0e242ad881c81cb2f2c34c8bda811301946128d2d01ea415a03dcc1f00ca0f4c014851100020224186833118422ed45a180cd074a066c1fc8ae30e9201ec696868a811310bc60f8001033a01ec57180890e921a9c3848b43066a0942044c0d300ca30941e980290a2206441fc8b430742022203dc42f183e019461283d300521444072848d06f219d419d875f18521cbc03d834e833b10bc60f8065184a0f4c1f880290a22113c246875f0ec61cbc3a490571842067c279819c833f3e0c298419d87da215476a83a1168603341fc41958c4606541ad8c22832b06545a180290e121ab43a7861b0a2218220cdc7090d5a1d3c06380290a22186c1fc4195877e308c1b08ae301a606443a486a71ad20d7c45a4191877e308c000825100521444069813483170d841af8ae31852034c09a87490d4e406c6b4406580ca00a205ec0290a2202f20c0c37315c504d61d083b7026a0fe201ac0c70e1200d43548c270dd2260a0a2cc11027717e4609412d86e63072092c3731845047e5e580290a221c2435486e90d321bd45ed40fb8e12031c6fb40df819e15bc70e407195c622d403840dd877e2d0a06dd0f9182500d606b80350e121a9435486b10dd2023473886990742064206cc16901ae1d243a586190d4e1ba46b48b4704ca304a05ed0c30d5a1d3c03987d481230004650407380020e8406f4029822e02f46128091184600a403980d9183a395c06e8c1f01ca036a06ec36d15c6430c356874f01ba122c610847f074230ac1eb87d481b702f406c8e57183a01cc0148c250122308c21780db183e0db457190c30d521d9424680dd8a32144c5ed8c2707de329206dc0d9183a02f46128091184610bc1a3870d070a1cd43b280dd091903660398029017a30940488c23085e0cd4196837906be2b8c60f8089168609745ed851901ca229a044c7090d521ab4374874f0112114c22b8c2717563bd45ed85190d3227fc5e583a50aca3082044c7090d521d9435186cd0156123461085190a262f6c6138ef50aca03645d540738122)) (q (ReplayFast.packedGroup 6 0x51c0a4801d01fe088c578810280c30c4c0148b7b02a604a2028c06106ce01841b08c1d07d6021c612802916f6000461180070752054c5e5817700a2178c5d5806b184e3b2425e8b63195a142c805880a80d703341ea8455021d018660f8c2500522dec02b837306fe3074614843100c22eac0358c270df21cc467d8eff0c1d01ae2938ca280c3307c0148b7b01d6115c030856f1e5501863988cfb02be371a02bc02916f6057c003405182ee414c65180f9215e14b2025c38d006a00a45bd8c25019205a40ac8515000e064c1b986e7183a34b437c80bc806b2b8c0638022804f0d9c0478ae280473094610808500522dec571803700b200040118c230a260f546948ead0d461aa4356872f0d9a1cec3b2874f20c20fe45d583a1009600d460e84310df2123460f844f08fe42242538e4d0ad2009c61580c3048e4204273804710221e12025c3cd0e5e0f542898c2107d6307c61584530bfa171c2ba85eb134212442f7866109d20c1c1648768806b30940118c230a262b8c1ea802916f600dc69486ad0e9e0fe41d08ed3094e2b8c6128c2300522dec01b8d290d461ab43a783cd0e5e144c1ea8ead0c12307c1c484530b3226841a784eb09d20c240ba82ec804f00a45bd817902fe04fc5ed402389ae30940148b7b15c600dc01180271a521a8c354872f0d9a1cec3b29061175600d41ad8371183e0e5c614845300a100d61f28001082a30940148b7b183a12bc21886f9183e11fc1b28e4d006a2f6c28a8898806b30a42fd80850002018c1238c2b07c617cc2b49089089e06f4247402795360eba011c02916f62b8c01b802307420ecc5a1815f01f5008e28884d7184a00a45bd8ae3006e008c03586a30d521cbc366876520c22eac0138c1d08621be42468c1f089e11fc4cf8fe51715009e6128ae300522dec01b837118520d6c60f8453164e30aa011cae300460dc445a40238a2230940148b7b006e307426f84311a521a8c354872f0eca1be42498c1f06ca103c61486bd0b5a26ca00acd891a51004e1ad8c1e800f004c0038057002a2b8c6098023116a39ac11480268047304c00a8ae30026001c02b855b0f7e08a4116840a802b004c6118379185201cc6118013000e015c0148b7b06c2307c1e98377184a327c5ed803d024a055c011400797d6001c1198c12800f308c066802916f600f404586b31a5a00d461480130236001c00a8361183e0f4c01fc56f069500d608d83790025001e009800715c61efc114811b00ae304c013c22d1ab63042003c01306c2308c0098035184a012c0148b7b007a307c03083a1000e043436186cb0db21d9c0138c2708a6144c2464027861a00a45bd856521462f2c25386f31da22f6c0b680271835001e6118007006a004c0308379007e30a40398c23183e0f4c066802916f600f41fe87491b961d1a01fc42f184a14441fa803e80c3308c60f83d3002600a45bd803d0cc6008a025c035184603340148b7b007a30841d2808d0d661b1c086801300522dec01e8c23184a30841d280fb15c6033404686b50e9e0f441fc84851c56012a01ac03515c6308c066802916f600f404384e101e61efa01ac3770027308c0098c1c800f308c066802916f600f407a8c25006a30742188dcf000e1acc00a8184806b17ec611802916f600f401a8c21074a0f44011403580c203d461285fb184600a45bd803d006a309c28983d51d5a188a01ac06101ea3094611812d17b6146401a8622825b01841858623025300a45bd803d0e1203ec1d0847f0aca129c07b8bca80c303d461285fb184603340148b7b007a021c60f83d300460e841d28c21061a04945ed8129076a159425c90a31796111c253806115c603dc2704061861a12c403041299846307c1e98c250bf6000461385131d5a07cc571412587a600a45bd803d00460e9461083a1019a146439e874b0dd2064c34c816917961594613412387a6049207ac0f502ba17ec611802916f600f41e98123183a04961d4802282470ddc07ac5fb184603340148b7b007a2b8c6fd8c1d0e1203ec35186ad07420e9436c874f184204541ae8c1f07a60ff428880f5184e06848518bcb094e1bcc07b8bda81eb1bdc1ef8bdb17563d0407c80f4823f00a45bd844f08d23efc5d5411b95c62fac6098ad5202904661db800117690456227835d06ee0dbc1ba8c1f15c6308c614870907a61a8c3978050821f01dc0148b7b000203ac0b986bb201a091c36785e30d623c045ed40f780522dec0a980ed0d461a9436c86b101ee04f2085c02916f62f2c0a98ae3018e000460e8dfb0522308c61283e50a56105407ec37b217903de0148b7b02a600040b7816d184e306c1f68aab028903d61d48c1d019a00a45bd8bcb02a603b401e800103e62b8c3df8d2901e71a9467d810a81e303c41be8ae281e3307c07886a30e5e0dbc60e837b1852439461540f1819e00a45758b7a81df00a45bd814d01da30940778dc7025a2b8a019cc1300522dec07681630dba04f42538c2b01aa064c0788c2500660d8c60f403382c601e402f83e1006503c628883ad183a00a45bd80ed07ca036c6e385150d86309c3978507196e113c60f83e11bc903be0148b7b02c6372461180cf052230741d684a70e81036e0b1802916f603b406d8ae3019e2b3c14886dd183a04f4072c4a70759036e0148bab16f603b41b98c1d1b8e) (ReplayFast.packedGroup 6 0xdc6138189000200741f48aa91822437c35286b1077e2d0c0ac813a803b0024612802916f6308c28c8c2b003a2b8c01b8ead0c02304a00ec009184a308c06b8003184200a45bd801d183e008c60e83a30096009a011c009184a308c61580d7003a307c0018c21060a008c32d4027874622ba011c5fd147234b43a4873c803b30ac0018c21182618044798022800f00a45bd8159000d002600480198006308400c8c1f060a0f640148b7b06de0ddc1ba8c2315c630a406b80371a521a8c397803e8013000c6108019183e0f6460e800906fa0dec57180df1851002660e80031842006460f830507b2308c1d1801d0702002200ecc1d0006308461183a301ae307c614807303d900660018c2106ba3074181836318460f441d1836b00132b8c86186a30e460e42001c02916f600640018bdb00122d0c0ac800706c600245a1800317b600a45bd8159000e03c400c4009804e000c5ed8033183a00a45bd80010012308c06b802d017e0f3c1f583ed183e309c01e8c2b02d2145c0c9814d1c3202645e58ae3003a430c70e80d9028e1a8c37b84a7079a17ac276402d8012308c0018bdb0066307400c802916f6011c016844f08c6119460f8bab07a637946599042805b011c0018bdb003200a45bd802d183e11fc76484a706d62f2c3a08ae2805b00b470c8ae2805b002461183d300663074180805f008e135c0018bdb01ae00a45bd8043071a430c70e86a30e5e1b64386864b005a14440d08bcb00f203b40b1814d0f8e04f46da869118ea106c13c853d0f7500b60048c230066307486186a90dd20f4c02f804700062f6c06b808500522dec00080650186091c0308bcb097a1594287802d00420c6c01a814a80c301e40b1814d0b69011e0018bdb0012308c06b802916f6309c0b485171b3600f60198c1d00321b9c35390c315c605743718033183a1b9c35390c315c634b4613800317b60064014870d00f60f7c002c005175500260018bdb00320d8c07840038066307400c800306c6307c1be837b00be2b8c6148009048e30ac7a8856f21ca0f843fa8e1d01422b8c696808f1a61002600c800307ca0d8c60f8033183a02140148b7b000206ec5658063184e0e5c5e58bab08b603b40238f0a800700cc60e80850002308c0018ae300b2034c86186a30012307c1f5803d018606ec2f1817b184e2f2c60d83d50592015e12d8c2a807b006461180030012307c1b48c290066307457190c30d561c440698247182622d43018275057208ba004c03d00121f845d5400987a6006401e8009006630740018ae321861a8c36686a701a601640008f0b184e14940d081bb1796091c03c816b1a6100260148b7b01d203ac004403d8066307401e86a32186000c571403d889e00cc60e80190e5e1b343868c1f08c6047c6134003800600cc60e801900522dec01e844f00ae018460f837d1846001c06683a90e1a0f4c0a98d2d17961d246c181a680c3015c1b5801880af00f40438033183a006457180c700ae118c613811f1962019a02bcae3089e00cc60e801900522dec60f84e10d461cbc3668de501520e5c80682d2807b00a400c803316f600f45e58153000e0df45718c1d008603ec1d0810a807b00cc60e801900522dec01e8bab01d604ac613805700c2307c1cb805080c30d8c00c4057803200f45d5812b184e05cc0148b7b01d6016c03b8033183a010c0008c23019a015c1ea8c1f07d6178c1b58369048e345c038405787a60146785845b008f1b5c39c8de4806700640148b7b02322d0c08a835d183e00cc6118007019a05640a98bdb17960ddc57184e10d4600f45d583df0256309a01ec0f91e8100ce1b7801880470d8460e401980ae00cc5a18023008a0064613803d179630940148b7b000202641d983b71392308c60e8513086201442468493089e115432e80471756119c651814d17b501460148b7b01da1d843af8cfb0d9a371c830814d00a1015e0198b430046011400c8c27184a00a45bd8001183e114c04c83a107660edc6118c1d0e1a431c45740238032309c1c68ae3011e008a028cbab19062f6a00cc01900662d0c013c3bb077202b200cc0331686000404e802916f6014460e804307da00f45e580ed00f200cc5a180010452015c0108045009e0e7c5718beb094e01643a08bdb0376091c10e8c110356085c38286a70032430c69483011846009c60f405780662d0c000809880a300cc5a1800115363a5c1da8e52807b00cc5a18085000200f461383ed097a060c0618f43029200ac00e8099012e0eec10d880f047d012e394874913fd00f601e8c2300662d0c1c6804b1c320ee437785e90159012e57180d3004500f6000803316860ecc7cc881c806b38ec04d4033984a00a45bd803d006a2f6c06481590096001c61383e500662f2c25e83ad183a10c48298bab01d633f46e9851107423c6c0d086590f9d00ce01a8bdb0096309c0148b7b02b2001c61280ed02c6036c0c380330d8e371c0778c1d0dca0eb436d899a80671b9c0194035984a00a45bd805115c6031c38480351796054c14880f7000e039460e403580a22b8c6128061183e1c2435487650d4a1c9c351872f071a00d4613802916f612f402b83ad17223074227843106023794795848f06560f842ce853a80c30e340288035184e05f400081bb07da2b8c0428029062601845e584bd18fe)))) (q (q (ReplayFast.packedGroup 6 0xe8404a886f0a9e35043eb87890ea63fe4430805110da015c2e2886b10b201941f881e7141e20f2032c8671a821f643cb871b1a0620f429b859f03ca15f422b828a80c702544378cd310b218ac33e8ff7211a21ac2e2863505860b2c42d82a5054e20f472a81f90b3e07942598c3880a3025443788670cfa0fd402d908d00a1015e434809510de194c02b8e3710c1015e434809510de194c42f8fa110d2219c04a886f19aa120c2dc8ff700ad018643480951fee21ba02fc3210a6e166c47484ef0f12050a02dc67d0bf6153c02d8867092a0c7461d855510d5016e02d886509b6014202dc54f093219f42fd84cb1cae0c742aa835710d501465958042804b025443780510049016661d886a80af218c7fc80538ea6175c7d14051975e012e16d8cd6808f00a442c404399ca21aa014c4f11cba3bb200ec8590ad22074797801d1079009e5cb9019175d005e42f8337005233fc435881d038a150441e854f0fd6207c05288650582211c00b8de903a6218c0138866802f219442f80470c7e197c40f82c1108e1f2437e87c30ed61d4c3e087e90fca218421c841919b2010c08380171f1e0c0c71981391c76095a00bc017035e078c1a6820e805300a4241833719fe17947eb84d1080e069468283c4805333fc43584831bd22cb426884071a4221c401487c4808f16842d3886b19fe21a2022c837057e21ba01fd0290ac100f66048c0a806b072c4cc898b039e26a2019c997138227cc0e48a3c800f0854003402d95920a9200ec295003900a626b852c804f19041a08b0b13ba12241f8838d199d0096535885c80473d644378095096221a200ec1e5000100664418864802b2c9441e40138ea60b84662400b80160a845cb400b90b60b2c42c400996ea2df40fe8ab6800f213c43481c9108500165638bc104022f0a001c12f004a3f6a000c00517b600241d08001183a001c1ad8c2300060064610400980122b8c0148b7b006e001c0008c1d06b6308c0698d290d5a1d3c0018c2107a20d7c614807307f500060058c2500522dec0048ae3006e001c0018c2108620344611836500021a94038400180522dec0058c2508620024571800318420c0c003803701a2308c1b28c2905362fac0008727064e0e841d38f991685002e0048ae3000e000c610836306ba308c0058c1c8013001c1b08015184a004c6118003184200a45bd8c1d00860c0c1d18431064e0024392401586d6001a009c367000f004c0038c1f000a2f6c0018c2100522dec0118c23003a328c571803701a6005200ec0231846004c60f800318422a6c288801d004e2d0c06683a5192d009e70c8053078617da00ec0231846000c6108c1f07b200745714023800e00145ed80230a56149c2948c27000a2f6c0bc8003184200a45bd81331c1a39043818bcb09522e1a011c00517b60244003401d800a2f6c0018c2100522dec01b80d30c9234a460e86ad0e9e0fe41d08019874a1ae45a14013889e00145ed87e1000f307c0028bdb00022eac003845b08ae309c6d18c24800f001c0018c21183e415c0018c21060a0f647b187308017430c35180098e461c52003c02916f62eac07580031842307c1ec800517b600041d080071846002460e83a7168638645718051184e0fa429384150016115c07e8c248017010c6f287350e7232c43568991201900265d580071846307c0048b430302000c610836f015e3092004c007077e308a003c3a1000630840028bdb074a0e8c5a186b918390016004800b1846145c06b800318420f6c0148b7b000a307c0038c1d00860c0c1d1864907f22b8c3a4836b0e5241346124007800a307c00580071686002461185170002062c5da40058016001c5a180091846145c06b8003184200041828005183a00646128453134234b43a48034800b000c61083050012002c611851701ae0f6c1d1864907f22b8c3a480051a5a2682005c00902d2000c610802916f6002c60e80430c72004c1be836315c6307c0678d290d4e1182009cc250006308403e800b183a00241ed81690c72008c571802916f610c41818367058a307a002c0090052114c03d845b000a3092005c00b003a2f2c040801302fe06040018c2100120f6c0b4802916f6000402c8037019e34a435186a90e5e1c8c03786e9048e064c06183e7183e0c1482b84d90725004e004802916f62eac1b98ae3006e033c69486a307be004a00ec009000630840148b7b09521d040c0400b80522dec0ac80dc8013000c610800907ba30aa004c01d1836059c0018c2100fa00a45bd800915c600dc06780570079002600e8c1b005a002402b8026801300246128003184200a45bd805b0016017c5d58c1f007e308c1b08c1d08620e8c019403f80be02f2013c01d1836059c0048c250006308403e802916f6000469887850e521b8c0138b43008a02641d08c1305e2065c28c8c2306ce0dcc60f88af1839009e0b3802916f60564013403d80b2345c86f4035826a2ed2019c00318420c0c0148b7b00860c9c392872b0e461b241c7810d094e05347b28bca805b035460940278112304a011c059019e345c055401d984e00040c4801d07d22aa46088023183a009c5718059019e02ac3538c2b0a02058c0b285ba804f30ac0118c270312000400e83e915520dfc6098c1104aa307461485ff017a43942b68fbc804700740c0802916f6) (q (ReplayFast.packedGroup 6 0x1e4c37f828d051e15ec256820f02e2096c2f6826f002101ae09b90d719d101562098db0808f091402486be80870d7c23b403da1ae0e1201ac00b1f6e00d401e8967108a010c43f4035807a00d418e804700aa326c2e1806b007a259c021884280d7011c01e85eb006a326c2cc86710c4e3a642e1806b00de26a40428f6b0fb61a7c1588607148638ec4f1408589ae13742728a53149e13245e8406f807a011c01a831d00ab23a43c38c8100a9011e01e8967010a32640aa40359932011c0aa8c9b0b86011c01a82bf124900d6023803d0ce2189c0379075006a0ac471d89a480d7269c0378a4c80ab41c43414047993619c43148047007a01ac2cc863b12ce326474c804300aa338472b82bf11c602244694055857e238c46b82f911a9011e01e8c9b0ce2259c64c8e990b86010c02382bf11b1011e3148e5917e62c6c13b8b1f057e235c20b805f1502234c10c8f16807b326c2e1800b057a002c158803d0ce2259c4c986271c7626ba01ec00b0ce2189c4b3803d13ca0ac471d8a44807b015400586710c4e259c01e89ef1c762e6201ec967193223240058097039a326c2cc806b03d21f5c7be87170eb2022c730804700aa259c3388d410d021ddc161809103b227ac047803c812319c43158e3900c5022e00589671d32022a047ce571951011e64d85c5011e002c0358c9b12ce170c4fa831d057a27c44f2899304ee011a047c055011e01ac4b38c991d32227446488b905f222aa047c671162601543138c99011e40842658ed301760bf43d482f6811f259c02a806b19323a6405f833d011e39347bf8230811f14140d4902108862e2202ac08f13b2002c3388629011e396464d850d00aa044c01581df099e259c58781f515aa233a047cc9b0b86002c4b380911f2e002c0358c9b0b3219c44b38e99012e0afc4b58417057a23e410c895515a6023a04bc00b12ce3eba048c00b12ce0afc158893a811f0c847f68436811b002c15f883280d719c403589670c4e20cc15a8887058238ec428408b857e25aa043c1e51cbd01ae0358967010b010c15b406b90b243440358bbd10b101ae42c8967179a19c431481051c9a37342868449085e21647db80870c76326c74c806b063a32640828a750b320224523808504fa170c52440898bd60fd416e87aa810f3264440408589ba13645258e4d14a1020628881371d3e3cc40ec82b7090a02142de80811e5e231443d88c109ba079461a4085826e0adc0058485085e113c3368653010a33a418e8cc5057e1d5c41988310f1a08aa042c66d0ca63cbc7988e6f03b20bbc6828dbb1b2a038c12581e716d219bc49e408180161214217844f0c6a17142de866701020c8c042842d0da50216114863507420c8c452847515fe00c474d804f16ad020620b8485085e113c2c790d71526232444884dd0642317203ec6350d4101ee4e68b51040e08045b54079883a12da039c8c110622bbc43d407196662cdc1d18b3480df073483a406b8032248a033cce112090196199813680c7002c15f882280c31e1c3c984ac80b70afc4144059894a3fa2016d02d0059015e7978de280a7152c5b240418082048a028c5c11dcd011e2d481cd0ab23acc143404383ca098400040278bd6168473b4025952e002a011c0191055007615e800a80330afc0054017910e0af480c8850802b02543fe401387de1a22005c02710d20094005801310dd002e41e800b003221b44388015002e219c00e886900b60fc40114017802a002c00c886d10e2010c42f83f500b6005a021c00b1bd2005641e800b003221b4438801d10d20054846853f0085005600c886d107a0074434801507e221c400580238bea135c29f8058803b150c00540158016005400bc54310d1005641e800b003221b4438801510d614fc0c788b1211a0c74235401599ca002a009c095004e21a2005c02710d2025443788610016217c190801910da21c441e85a9002630ec43585eb008d004e0138869012a21bc430800b10be0c8400c886d10e2219c00983f5031e268c435400b802e21c4005801309a221c4431864718763af42038f57094a21ac26b801510d217942e18311066e36541e24015803221b44388f6b0bd60052005c01d10d2005c41e85db1eee219c00c886d0b5221c44d1885910d6079429f853705da136c0058864803b3f9c00bc3a1003221b44378095002e21a200cc871003a008c00c80951eb221ba011c01d10e2217c011805110d2015c43580610026171425284f7107a001c0ec8847013e207c2cf887680a32e042df87a50025008e00e887110de025400cc86917020064009401d90e2008c00e886f012a21a42e08b06803b006442f85430b8a128c6728869003a103c18f83cb1a8e128200ec01900c6014200ccff710ea0074435401390c2219c4318545082e006403285c5002621a403380530865019e1908f5910bd004e43185df00263e8a032c86310de025443485c105c2392200cc06710d221b400c80650b860e8400b886e80cf21b433e908d012a21bc00c883d0b7a14fc435401990da019443088630a8a191c33e908d10ce019c04a886f107a14fc43580190eba11741a385471ecd006629f886b0ed6203400c800e80cf201c434406590c2218c2a2867d211a219c42f820307ea1df415d875310d63fe46628869063a16dc35e405190c6191c33e908d10ce) (ReplayFast.packedGroup 6 0x20cc02f88288063113c0298e008027004400d8c3b056e0014227853105f641f42f881fb06ca07fa008c01b009a13242678c3b000a113c01a8635033214a400981f51e8a01c40df8a8f00223e22009c005022e0adc0ff807b0b86004c005401b806a01342678117099219e461d8009056e00142278f2f007a006c17981990a5200c4309881521a60b341ca80391279015e2d18c3c80633cbc0e281170c6a199c2e285c308ea04dc0ec8f311d3e435c018822902620ab40278eab173e175402b8b7321a60b3456f80871279015e0068b531d36015a00dc01b05f500f62678c3b0a4211ec2e1813721ae010c1c2401b809a0024002844f003600f42988403082201fa01ec4c9099e30ec290818908f6143c2e183ef026e00f2026c0610a662d142088079009a3a7c17d807f95922f6203ac1fb056d013603f807500c20014227804d18760adc5e981fa80ff01e403a80610a661044002844f009a30ec15b863500d22c3c6dd837f094201fa03ecdbb0ac501e631b8b9680eb01842998005089e30ec15b807500e20d941b38079026e07fa03cc0610a660d6c03a863719d6158a030cc3b056e001422780610b8618dc03e807900ea01c467581fe80f3018403e85c30cda18dc0938005089e013461d8387065e01e203ecaed1b2a158a03cc5c3056e00142278ce90aba07ec01b811c80c330ec005806100fa00dc5df406180c201e46ca8aed09be01a4002844f009a30ec15b863500ff019c729800680fb001415b844f009a01840fd902103b1018603c800b18760adc002844f068e01c403a8021026e112c64f807b03fe434c1668b730b32193c0f281cd00c2398a03acc3b000a113c03a4079800a113c0268c3b056e2c3c0e885390f6e07d40fd81ff0086433203ac04306b2100c296407183ee0304831406796b6434c1668b7303ca008a032cc6707ed0026005807d001100ee08b8b5f00760ec2026c7e1212e14ba004c009172d00ee424826b1279002601d85e920420024014832320ee001422780350c6a013433385c30b7a11d409b8e9f03ba334402781db00ce0e14200806514022b3464882fa80cb0014227804d0b7a002481083230c6a41dc01a866708ea170c7988cd103ba013c03381311eb200ec2f4802900c9019e1b28a7e80cb00142278505070a0fc44528b5f16e62b7c49e8b2b0599013601d85e9204200240148005089e19b403286270ca6214c67483c306721afa014c005089e34146ca80471fd2170c014866c801317a40048d050489004e5b990d300ce2a4c16640098bd2090c191803b20ee001422786350012425c2828ca915ee324402582b7000a0bec0fd80131599012e5c18adc80130024024c5c31ca100267d382b7000a113c01a804d0092012c0e6866d036600242de821f03e901365b990d315be0734026866d00ce2a4c2de82cc80cf113c20d87cd12b1013686986670ca60b340f2860d1cbe24f2025c65300960ada024c005089e22945ba404387de38042de87bc807741dc08b4005856e319c00240238b3e1bea002c005004500e62d181e5187900a62f386270812090404182fb100234fc81a40118cce18ca002c6550f4a00a4021849b1bd2012403c835f06a6395c002825d0071001632a87a500861074014804900f20d7c7e5803b0cf214e40fa836d1fce1edc217865d00221bd44878245091e001c3af8765000a1b343548687157a1c24591403b9c1a01d424040398a72074432a807f009a0a240428bd88023010c6f487a50caa00a4024807906be395c0e88353073e14e40fa836506da3f9c3db842f0b323fdc01c806700222f5c5ea83a900e1004601d808b001620cc41a8821002220c2033cfe7008637a432a8029009201e43d2836d06be0d9429c81f51cae07441a9839f00721edc20e842f0b323fdc109803b0116019c48e895312aa00444ab403b96722a8c59d8b3d00760342045c2d5029e2b1c5e480a301a22f1a01cc42f0cba00e402ec00b039a223a01cc1b103fa00e402e808b182a437a045cbdd16620e9c5ef405d985a147c6194049883a3f9c3d286551c860d7c1bc804908ed010e0218bd880af2ac4559805d1576210455a404b80f607e40fa81f700ae36bc00f8b04809300ac79881f500f5010e025808d022e00a402190471fce1e940148035022e010c32a863505e60b6416b8eb71e263cc409b804906da0d941a98ac901ce013c6ae823b0126077455686c51956109426a40499e6234f423b84790c6210947098cc31e0633440ee823900920e141f48c931611010e01a80371fce1e9432a81d900860bcc03d8d0506da023c706808a811f00340ec808f16d602e4206408f9e2e072c0f289be80873f9c0ec80370f4a195402182a71c1a01ec1b6808b8aa211e2021c631050211dc1b6807a806f07e47a2846e80531e942cc8fe71fee04140148e43011500a63d285991fce3fdc18e8037059a434c5b985370aa600a43c383950e32383c13d82db04ad00de32a87a506be0dc41bc8ff71fce010c0828635085e10747fd8f750cf20ed48328037050a002a01bc90f0c6a197401b8ad915b6029c82b4037806e123c3b286a915d6437c06280d319222f5a021c1050b323cc4045841d0086390a045c2cd21a624f45b980110015022615f840c810b0bec7728b0880df0af4428401183ca09dc3268537039a3a943c387910e32))) (q (q (ReplayFast.packedGroup 6 0x173a02ac4db0031014e04a875a809b34dc63a404b9362169c47d4049893a000a023c815041a08243d88aae808710a4473403d873a169201dc39d19cd00e61ce8ecc806b337c52b4031873a3222017c57f0afa19fc2a44019803220b2015c5e709f2000a00bc54d0056089413f801701623e1a016c09512fa236c2d6897f16ce21d44b4897480471684174402191323d4c005401f91a229b2009c05b00150016009865d000a004c4968013203223aa00dc01311d5005e13f88e08027004c04a893905b62222009cb97002340645ec4007800e07aa004c4a50005001e00582bf0fc500164a780951291000e633801b1a0a01a400982b70016008400180551a3607cc6dd802d0de2001c47b806f0b3e008c6078c0d16ee07946d6400380421a5c00d80130022002415b8005089e005c2c58579000600c401680b5160607dc00f84dd005e231c44f81e50a3900be2d18b20803f22ec2d188b88007008434b80090022005c2bc858b07e2002c00d8013056e001422782ef000600b400f802e800702d40708b0303ee000c45d88b903ca17ac61e402d83e601f200bc0210d2e004c0058005089e006c2048011056e00b400b803518d62ee422a845718de318c0218b031f6900d61b980e300f9005e01a88b910fa227446484850b1a0b2c00b40358b4622ec43f889f119a105c24284dd0b62146c2b587830c3d00b615b802d006300c42cf85a3118500c646085a9118d00b601086970016004c0088009056e0014177802f005a230444e8891039a0c842428c0f18be04dc86b402d805a230c44d81d511890086009800b000a113c00d84091a0a004400482b705de16641bc85c506fe0db42e1802f0b1e09dc00f8021090a226c016889c8043193c2cc8bb716aa316c630812100ee224c22c845b0a361ed43be878104ce032c3dc869f0c0a15cc215401f803e00b446183f5111d007e59088c68037006c2e1800b000a004400982ef056e002400f801b0b3200bc0188021005b0734325844f0b1e00b47c8827703ca1fc444587ef113e1e1c3c787890f261e0c3d682bf1a6612b422881ea804300c400282b700120044009801f003616640178021089e163c461888f113607941fa848505be30cc1fb88c48063230400282b700120044009801f0036166401788c70042073444e88911642121419082bf15fa263c1d5402f8016226445c88b7005b192c20b844f039a163c13b8d328043006c00f85990022004c00482b7000a113c010800b1132105c2c788b71172193c7754021800a113c01a80090022007c0098021038a00b459f82fb0586002c0178bd91dca3a44040402f913e226c44e906d0562228c7728062805b007c00982b7000a0fa47d3802d090a227c44d889d140a228a016c3e91f4e008401a8013000a007c1f88081113e227416f88a28043001422780090022007c5c28133161a07dc00d836500e9006e00f80130022002415b8005089e008400d806b03fd008600f80110012001422780210037006c0fb8b0d07110086002844f00420adc0ff8ceb1d4238b4674833f0aba06d47ee40218cda189c34b801f0026004400482b7000a113c2f38c190abe3cbc010802d06b63a44017803110f222ec45f88b903ca17ac02b4031890a227445184dd186100be0178039006213d4638403988be2b0a018c205132a2d3a017cc65185e081457c402d800a113c1a88388804300142278a78803f007c2df866d0c4e177c01f8e510c56161c305840500160084028801e805316fc26340219ab600b45df401f8026002415b8005089e1714035801f005e00a200fc00900260084002844f0b8a01ac15b8345003e00a60fa81fe80430014227800900260adc2e2806b070e006c0ff4013856e0014009869318ce150c00582bf106220b44198ae91041006e03886530b1219b2009c0110026132c002844f15ee141431a867919223b945ec4013800a113c0088013083e2c5c28286290cda006c79b81f1004214e4226401b800a113c0088013083e1414314866d15ee108421186350052394c00d4029800a113c0219097056e00840fd8d1b08990086002844f212e0adc1bc835f00ca07ea00dc1d91ace156c2264013800a113c84b8011056e2bd422381d1022614e48108e2d088e113c633804303ea07ec68d839b0d2e2c0a008c2b7000a113c61d804d0cf2133c00880691a0a1024009804900361a5c1b68021008e001a010c11700cd006e026867900260124002844f002210246828069099e045c2648c3b00120adc00d8521188e07cc3b780211c0221540338117001601740e68b7316a5006e026867900260124002844f002210246828069099e045c2648c3b056e006c2e2836d048a00ec033800b039a231427288b2803719b4313804d0cf200442648009003610443b78021052e173200dc66d0c4e013433c8011099200242988199193e07cc0108a7d0b99004e008804d099e045c2648679000a113c6ca80291b76076405980b7082201645ae4011809a0024002844f0022004c01e8fa680270044002844f0ca230ec026863500260d0c1418fcd05b6148c17d401380220adc002844f0ca21a3461d83f703f5004601a804d099e045c26486791876002415b8005089e18d400d801100261484623847b0cce17142e1804b00622de41c2878b0072060c8574039931201cc4138839106a) (ReplayFast.packedGroup 5 0x41be8d050046045c003866b15be005c00680291ae2079c01981d916e22dbc42b804080230014003800b002200a454b4011800a000c009837d0022341418e8023000e120c00d893d003e0f1c1c6876d0031007e00380231125006e002800b0002000c009837d004619ac6b881e7057a0afc7924011800a008c00080030cd600440f38b1c8027004c5ec80050002009c318908b0092000c3358023006e0aac1528315003e00ac00d802e805700140008023022e0adc001866b0f6200c455c80471565009e002800900060004334802d169600e200ec0050012001c5ce800a802f001c7b6800a802700140118001022e0adc00380030cd6205449e8a87005d0046011803b000f008c009801d0022001400b800b00560adc01180270212000c24182ef0042209c3ef8b73064216a451b877d0f5a001a00ec01d0055005e5cb800b0bd200445df8017044208fa015cb97000a000400582b100c60adc15f80030cd6120c0118117104209dc6ce87fd005600dc20688330b462dfa000c2b7006a002c1308089000100ee4b0800a806b159c002403180d22ae4023820b16d900be0029021003b008c00e88488047008c002402d80762b7200fc101003d009e00480048047128c001401f894e10b200cc3990031006e25a8018802b01440dc400f801e23ac00a8bf51425003e85e85c5001d00560d68015001f006c110800e803701446d08d81009e0502002c0050089005600282a8801f0acc002c00500220052002c09511ba00142588896800b006c00f800f11fa001404a88f7057a0afc788854111f223d411e80550f89003e00f881d038a23f431e82b70b5a001452c87c10e321f2434f87990dfa0af415f88f911da239c02180230f8a009c7e482cf05a209dc108802f04de0fcc007828e803f0adc47e800511d616b432e89db0bd62f12007c45b00d900160028095007e2372002cdab009a00fc04a8005005a205c018865d003e00d401e87c30ed6203400c84ab071a003a01ec03f012a00140168031101a06ca016c03f000a05442ee802d007a0134025809514c6177401e805309ba2832025c095007e29bc15b805700b2016c02586610f961e0c02e805f059629245f78a4c80bf025452d8bef14b9017653082cb14a9012e15b85ad13560b2c025405b812a38d43e985ad14ed016601f80951372297c3e94057812a2a545328a7b15160fd44f4404d8a8e0442016c5471802288401f8005012a298c04a803f14de00640a885dd0a8e015c02984e5005a012c33087c30ed60132016c03f0ad20b2c15a802d0fa5015e04a803f14860ad4492403f8bb2200c2a385b717b2176401f90191ab6)) (q (ReplayFast.packedGroup 2 0x120c417882b106220e420b864f09ba3aec54987510a6a3ffc4194007800e002c15f8bad162a00544944011800e0092006c00b001a004400b82bf001e001c41a400d800a0004001801306fa0dac68280090046045c003866b0016008400e800d0052079c3a181d916e22dbc15f8040802f0014001801306d6) (ReplayFast.packedGroup 1 0x209400582bf004620a400280110052003c005800704ee00340048049056e000c00086690cd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25778 : (runProg 6 (evenMask 217) (s25778,get4 s25778 0) p25778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h76 h78 h84 h88 h90 h91 h100 h117 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25778 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4177 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z976,(R (R Z5321 u90 90) u91 91),Z976,Z976⟩,⟨(R u100 Z2057 100),(R Z7517 u88 88),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2888⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),Z5818,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2241,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4938 u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),Z6884,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2441,Z3517⟩,⟨⟨(R u71 Z745 71),(R Z5048 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1864 100),(R Z7107 u88 88),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2642,Z3761⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4736 u12 12) u76 76) u78 78) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),(R Z5349 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2117 121),(R Z7591 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z4866 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1487,Z6716,Z1487,Z1487⟩,Z2280,Z3341⟩,⟨⟨Z512,(R (R Z4957 u78 78) u91 91),Z512,Z512⟩,⟨Z1729,(R Z6900 u119 119),Z1729,Z1729⟩,Z2482,Z3613⟩,⟨⟨(R Z808 u78 78),(R (R Z5086 u84 84) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1924,Z7185,Z1924,Z1924⟩,Z2671,Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5415 u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2177,(R Z7638 u88 88),Z2177,Z2177⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z4889 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6753 u88 88),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R Z2344 u125 125),Z3390⟩,⟨⟨Z625,(R Z4981 u78 78),Z625,Z625⟩,⟨Z1755,Z6957,Z1755,Z1755⟩,(R u121 (R u117 Z2538 117) 121),Z3670⟩,⟨⟨(R u65 Z854 65),(R Z5182 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1965,Z7307,Z1965,Z1965⟩,(R u100 Z2704 100),Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),Z5574,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2217,Z7823,Z2217,Z2217⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z4919 u78 78) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1594,(R Z6807 u88 88),Z1594,Z1594⟩,Z2409,Z3449⟩,⟨⟨Z705,(R Z5018 u78 78),Z705,Z705⟩,⟨(R u100 Z1848 100),Z7054,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2608,Z3726⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5207 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z7418,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z2812 126),(R (R (R Z3974 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4200,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z983,(R Z5331 u90 90),Z983,Z983⟩,⟨(R u100 Z2068 100),(R Z7522 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z267,(R (R Z4831 u12 12) u76 76),Z267,Z267⟩,⟨Z1358,Z5841,Z1358,Z1358⟩,Z2248,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨Z459,(R (R Z4943 u78 78) u90 90),Z459,Z459⟩,⟨(R u1 Z1675 1),Z6888,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2450,Z3545⟩,⟨⟨(R u71 Z751 71),(R (R Z5057 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1869 100),(R Z7134 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2649,Z3776⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4741 u12 12) u76 76) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R Z5370 u90 90),Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R Z7595 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z315 7),(R (R Z4870 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6726,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2310,Z3355⟩,⟨⟨(R Z518 u12 12),(R (R Z4963 u78 78) u91 91),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1735 u36 36),Z6918,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2495,Z3635⟩,⟨⟨(R u1 Z814 1),(R (R Z5096 u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R Z7216 u88 88),Z1937,Z1937⟩,Z2679,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4774 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R Z5458 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,(R Z7715 u88 88),Z2186,Z2186⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4897 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1563,Z6771,Z1563,Z1563⟩,(R u126 Z2377 126),Z3417⟩,⟨⟨(R Z649 u78 78),(R Z4985 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1787 u36 36),(R Z6989 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2547 121),Z3691⟩,⟨⟨Z875,(R (R Z5193 u90 90) u91 91),Z875,Z875⟩,⟨Z1973,Z7315,Z1973,Z1973⟩,(R u117 Z2755 117),Z3862⟩⟩,⟨⟨⟨Z141,(R (R (R Z4793 u12 12) u76 76) u90 90),Z141,Z141⟩,⟨Z1191,Z5768,Z1191,Z1191⟩,⟨Z2224,(R Z7831 u119 119),Z2224,Z2224⟩,Z3107⟩,⟨⟨Z387,(R Z4923 u78 78),Z387,Z387⟩,⟨(R Z1602 u91 91),Z6816,(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2422,Z3472⟩,⟨⟨(R u7 Z714 7),(R Z5023 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1852 100),Z7078,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2613,Z3733⟩,⟨⟨Z938,Z5233,Z938,Z938⟩,⟨(R u71 Z2012 71),(R Z7490 u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z2818 126),(R (R (R Z3987 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4563,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z994 u28 28),(R Z5335 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u100 Z2074 100),(R Z7568 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R (R Z2929 u88 88) u119 119) u128 128)⟩,⟨⟨Z271,(R (R Z4854 u12 12) u76 76),Z271,Z271⟩,⟨(R Z1366 u28 28),Z5855,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R Z2267 u12 12) u36 36),Z3317⟩,⟨⟨Z465,(R (R Z4947 u78 78) u90 90),Z465,Z465⟩,⟨(R u65 Z1695 65),Z6892,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2454,Z3550⟩,⟨⟨(R Z779 u12 12),(R Z5067 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1894 u53 53),Z7155,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R Z2661 u119 119),Z3783⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4745 u12 12) u76 76) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1087 30),(R Z5392 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2151,Z7615,Z2151,Z2151⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z4876 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6735,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2323,Z3373⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4969 u78 78),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1743,Z6933,Z1743,Z1743⟩,(R Z2505 u128 128),Z3644⟩,⟨⟨(R u1 Z827 1),(R Z5112 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1953,(R Z7241 u88 88),Z1953,Z1953⟩,(R Z2690 u36 36),Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4779 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z5487 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2191,(R (R Z7729 u88 88) u119 119),Z2191,Z2191⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1572,Z6793,Z1572,Z1572⟩,(R u126 Z2388 126),Z3425⟩,⟨⟨(R u30 Z655 30),(R Z4990 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1791,(R Z6996 u28 28),Z1791,Z1791⟩,Z2576,Z3707⟩,⟨⟨Z888,(R Z5198 u90 90),Z888,Z888⟩,⟨(R u7 Z1981 7),Z7398,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u117 Z2769 117) u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z4798 u12 12) u76 76) u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1203,Z5791,Z1203,Z1203⟩,⟨Z2233,Z7849,Z2233,Z2233⟩,(R Z3120 u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4928 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1614,(R Z6837 u88 88),Z1614,Z1614⟩,Z2427,Z3500⟩,⟨⟨(R u7 Z722 7),(R Z5031 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1856 100),Z7090,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2623,Z3752⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5298,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2030,Z7499,Z2030,Z2030⟩,(R Z2847 u53 53),(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1049 u53 53),(R Z5344 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2089 57),(R Z7586 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z295 u78 78),(R (R Z4861 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1447,Z6030,Z1447,Z1447⟩,Z2271,Z3322⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4952 u78 78) u91 91),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),Z6896,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2472,Z3572⟩,⟨⟨Z804,(R (R (R Z5073 u84 84) u90 90) u91 91),Z804,Z804⟩,⟨(R u117 Z1905 117),Z7167,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2666,Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4750 u12 12) u76 76) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1109,(R Z5405 u90 90),Z1109,Z1109⟩,⟨(R (R Z2162 u46 46) u58 58),Z7630,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4884 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6746,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2332,Z3384⟩,⟨⟨Z609,(R Z4973 u78 78),Z609,Z609⟩,⟨(R u100 Z1751 100),Z6951,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z2515 57),Z3651⟩,⟨⟨(R u65 Z847 65),(R Z5172 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1959,Z7285,Z1959,Z1959⟩,Z2697,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z4784 u12 12) u76 76) u90 90) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5502 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,(R Z7754 u28 28),Z2204,Z2204⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4914 u78 78) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1582,Z6799,Z1582,Z1582⟩,Z2402,Z3441⟩,⟨⟨Z663,(R Z5012 u78 78),Z663,Z663⟩,⟨Z1817,Z7032,Z1817,Z1817⟩,(R (R Z2586 u54 54) u58 58),Z3713⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5202 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z7412 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u117 Z2803 117) 126),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),Z5805,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2237,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z424 65),(R Z4932 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6865,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2433,Z3506⟩,⟨⟨(R u71 Z736 71),(R Z5039 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1860 100),(R Z7096 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2634,Z3756⟩,⟨⟨(R Z969 u91 91),(R (R Z5314 u90 90) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2052 u36 36),Z7510,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z2851 u53 53),(R (R Z4059 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4179 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z977,(R (R Z5326 u90 90) u91 91),Z977,Z977⟩,⟨(R u100 Z2061 100),(R Z7518 u88 88),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2897⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4816 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5827,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2242,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z436,(R (R Z4939 u78 78) u90 90),Z436,Z436⟩,⟨(R u1 Z1666 1),Z6885,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2443,Z3519⟩,⟨⟨(R u71 Z746 71),(R Z5049 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1865 100),Z7113,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2643,Z3762⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4737 u12 12) u76 76) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R Z5350 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2119 121),(R Z7592 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z306 7),(R (R Z4867 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1490,Z6717,Z1490,Z1490⟩,(R u100 Z2282 100),Z3351⟩,⟨⟨(R Z514 u12 12),(R (R Z4959 u78 78) u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1731,Z6903,Z1731,Z1731⟩,Z2484,Z3620⟩,⟨⟨(R Z809 u76 76),(R (R Z5087 u84 84) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1925,Z7202,Z1925,Z1925⟩,Z2673,Z3822⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u94 94),(R Z5425 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,(R Z7640 u88 88),Z2180,Z2180⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z333 71),(R (R Z4891 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1553,Z6760,Z1553,Z1553⟩,(R Z2345 u125 125),Z3412⟩,⟨⟨Z641,(R Z4982 u78 78),Z641,Z641⟩,⟨Z1758,(R Z6961 u28 28),Z1758,Z1758⟩,(R u121 Z2541 121),Z3677⟩,⟨⟨(R u65 Z856 65),(R Z5184 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,(R Z7309 u88 88),Z1968,Z1968⟩,(R u100 Z2706 100),Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4790 u12 12) u76 76) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1184,Z5576,Z1184,Z1184⟩,⟨Z2220,Z7825,Z2220,Z2220⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R Z4920 u78 78) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1595,(R Z6808 u28 28),Z1595,Z1595⟩,Z2411,Z3469⟩,⟨⟨(R u7 Z707 7),(R Z5020 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1849 100),Z7055,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2610,Z3727⟩,⟨⟨Z924,(R Z5216 u91 91),Z924,Z924⟩,⟨(R u7 Z1997 7),Z7481,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2813 126),(R (R (R Z3975 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4232,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,(R Z5332 u90 90),Z986,Z986⟩,⟨(R u100 Z2069 100),(R Z7528 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R Z2925 u119 119) u128 128)⟩,⟨⟨Z268,(R (R Z4849 u12 12) u76 76),Z268,Z268⟩,⟨(R Z1362 u28 28),Z5842,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2254,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R Z461 u12 12),(R (R Z4944 u78 78) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1689 65),Z6889,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2451,Z3546⟩,⟨⟨Z758,(R (R Z5058 u84 84) u91 91),Z758,Z758⟩,⟨(R u100 Z1870 100),Z7146,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2655,Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4742 u12 12) u76 76) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5377 u90 90),Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R (R Z7596 u28 28) u119 119),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z4871 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6732,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2316 u46 46) u61 61),Z3357⟩,⟨⟨Z519,(R (R Z4965 u78 78) u91 91),Z519,Z519⟩,⟨(R Z1736 u36 36),Z6919,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2498,Z3637⟩,⟨⟨(R u1 Z817 1),(R (R Z5099 u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7217 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2681,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4775 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R Z5472 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,(R Z7723 u88 88),Z2187,Z2187⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4901 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1566,Z6779,Z1566,Z1566⟩,(R u126 Z2380 126),Z3420⟩,⟨⟨Z651,(R Z4986 u78 78),Z651,Z651⟩,⟨(R Z1788 u36 36),(R Z6990 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 (R u117 Z2550 117) 121),Z3692⟩,⟨⟨Z877,(R Z5194 u90 90),Z877,Z877⟩,⟨Z1975,(R Z7322 u28 28),Z1975,Z1975⟩,(R u117 Z2764 117),Z3863⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1195,Z5776,Z1195,Z1195⟩,⟨Z2226,Z7844,Z2226,Z2226⟩,Z3117⟩,⟨⟨(R u1 Z389 1),(R Z4924 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1604 u91 91),(R (R Z6829 u28 28) u88 88),(R Z1604 u91 91),(R Z1604 u91 91)⟩,Z2423,Z3475⟩,⟨⟨(R u7 Z716 7),(R Z5024 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1853 100),Z7082,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2614,Z3735⟩,⟨⟨Z940,Z5272,Z940,Z940⟩,⟨(R u71 Z2016 71),(R Z7491 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2830,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4667,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5337 u90 90),Z1023,Z1023⟩,⟨(R u100 Z2075 100),(R (R Z7578 u28 28) u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R (R Z2930 u88 88) u128 128)⟩,⟨⟨Z289,(R (R Z4856 u12 12) u76 76),Z289,Z289⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5860,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,(R (R Z2268 u12 12) u36 36),Z3318⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4949 u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1698 65),Z6893,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2459,Z3564⟩,⟨⟨(R Z780 u12 12),(R Z5068 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1897 u53 53),Z7158,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z2662 u119 119),Z3784⟩⟩,⟨⟨⟨Z35,(R (R (R Z4746 u12 12) u76 76) u78 78),Z35,Z35⟩,⟨Z1088,(R Z5394 u90 90),Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),Z7623,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z320 71),(R (R Z4877 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6737 u88 88),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2325,Z3375⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4970 u78 78),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1744,Z6938,Z1744,Z1744⟩,(R Z2506 u128 128),Z3645⟩,⟨⟨(R u65 Z840 65),(R Z5154 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R Z7245 u88 88),Z1954,Z1954⟩,(R Z2691 u36 36),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4781 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R Z5488 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,(R Z7742 u28 28),Z2194,Z2194⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z4910 u78 78) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1574,(R Z6795 u88 88),Z1574,Z1574⟩,(R u126 Z2391 126),Z3427⟩,⟨⟨Z657,(R Z5006 u78 78),Z657,Z657⟩,⟨(R u100 Z1796 100),Z7023,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2581 u54 54) u58 58),Z3708⟩,⟨⟨Z897,(R Z5199 u90 90),Z897,Z897⟩,⟨(R u7 Z1984 7),(R Z7400 u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u117 Z2770 117) u125 125),Z3880⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z4802 u12 12) u76 76) u91 91),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1205,Z5796,Z1205,Z1205⟩,⟨Z2234,(R Z7852 u119 119),Z2234,Z2234⟩,Z3121⟩,⟨⟨(R u65 Z418 65),(R Z4929 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1638,(R Z6846 u28 28),Z1638,Z1638⟩,Z2428,Z3501⟩,⟨⟨(R u7 Z723 7),(R Z5033 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1857 100),Z7091,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2625,Z3753⟩,⟨⟨(R Z966 u84 84),Z5302,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2033,Z7504,Z2033,Z2033⟩,(R Z2848 u53 53),(R (R Z4021 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R Z5345 u90 90),Z1051,Z1051⟩,⟨(R u57 Z2095 57),(R Z7588 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2945 57)⟩,⟨⟨Z296,(R (R Z4862 u12 12) u76 76),Z296,Z296⟩,⟨Z1461,(R Z6410 u28 28),Z1461,Z1461⟩,Z2274,Z3326⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4953 u78 78) u91 91),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1704 65),Z6897,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2475 u46 46) u64 64),Z3575⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z5082 u84 84) u90 90),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u117 Z1911 117),Z7168,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2667,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,(R Z5406 u90 90),Z1121,Z1121⟩,⟨Z2166,(R Z7631 u119 119),Z2166,Z2166⟩,Z3018⟩,⟨⟨(R u71 Z325 71),(R (R Z4886 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6747 u119 119),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2334,Z3385⟩,⟨⟨Z620,(R Z4974 u78 78),Z620,Z620⟩,⟨(R u100 Z1752 100),Z6953,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u57 Z2516 57),Z3661⟩,⟨⟨(R u65 Z849 65),(R Z5178 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1960,Z7288,Z1960,Z1960⟩,(R u100 Z2698 100),Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z5536,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z7808,Z2207,Z2207⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4915 u78 78) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1583,Z6800,Z1583,Z1583⟩,Z2404,Z3443⟩,⟨⟨(R u30 Z664 30),(R Z5013 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1845 100),Z7039,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2602,Z3716⟩,⟨⟨(R Z913 u84 84),(R Z5203 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),(R Z7413 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u117 Z2806 117) 126),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),Z5806,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2238,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z427 65),(R Z4934 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z6869,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,Z2435,Z3509⟩,⟨⟨(R u71 Z739 71),(R Z5041 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1861 100),(R Z7097 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2635,Z3757⟩,⟨⟨Z971,(R (R Z5317 u90 90) u91 91),Z971,Z971⟩,⟨(R Z2053 u36 36),(R (R Z7512 u28 28) u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2878,(R Z4117 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4184 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R Z5327 u90 90),Z980,Z980⟩,⟨(R u100 Z2062 100),(R Z7519 u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4819 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1305 30),Z5831,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2243,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z440,(R (R Z4941 u78 78) u90 90),Z440,Z440⟩,⟨(R u1 Z1672 1),Z6886,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2448,Z3521⟩,⟨⟨(R u71 Z748 71),(R Z5050 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1866 100),(R Z7117 u119 119),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2647,Z3763⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4738 u12 12) u76 76) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R Z5351 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2121 121),(R Z7593 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z4868 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6723,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u100 Z2285 100),Z3352⟩,⟨⟨(R Z515 u12 12),(R (R Z4960 u78 78) u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1733 u36 36),Z6905,(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2487,Z3632⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5088 u84 84) u91 91),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1928,Z7203,Z1928,Z1928⟩,Z2675,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5426 u91 91),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2183,(R Z7641 u88 88),Z2183,Z2183⟩,(R u57 Z3029 57)⟩,⟨⟨Z334,(R (R Z4893 u12 12) u76 76),Z334,Z334⟩,⟨Z1554,Z6764,Z1554,Z1554⟩,(R Z2346 u125 125),Z3413⟩,⟨⟨(R Z646 u78 78),(R Z4983 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1763,Z6979,Z1763,Z1763⟩,(R u121 Z2542 121),Z3689⟩,⟨⟨Z864,(R Z5185 u84 84),Z864,Z864⟩,⟨Z1971,Z7312,Z1971,Z1971⟩,(R u100 Z2709 100),Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1187,Z5742,Z1187,Z1187⟩,⟨Z2222,Z7828,Z2222,Z2222⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z4921 u78 78) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1600 u91 91),Z6811,(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2413,Z3470⟩,⟨⟨(R u7 Z710 7),(R Z5021 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1850 100),Z7068,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2611,Z3729⟩,⟨⟨Z926,(R Z5217 u91 91),Z926,Z926⟩,⟨(R u71 Z2007 71),Z7484,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2815 126),(R (R (R Z3985 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4244,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,(R Z5333 u90 90),Z989,Z989⟩,⟨Z2070,Z7544,Z2070,Z2070⟩,(R (R (R Z2926 u88 88) u119 119) u128 128)⟩,⟨⟨Z269,(R (R Z4852 u12 12) u76 76),Z269,Z269⟩,⟨(R Z1363 u28 28),Z5846,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2264 u12 12) u36 36),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z462 u12 12),(R (R Z4945 u78 78) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1692 65),(R Z6890 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2452,Z3547⟩,⟨⟨Z761,(R Z5062 u84 84),Z761,Z761⟩,⟨Z1871,Z7147,Z1871,Z1871⟩,Z2659,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4743 u12 12) u76 76) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z5379 u90 90),Z1079,Z1079⟩,⟨Z2131,Z7608,Z2131,Z2131⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4874 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1499 u125 125),Z6733,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2318 u46 46) u61 61),Z3359⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4966 u78 78),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u100 Z1740 100),Z6926,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2501 u128 128),Z3641⟩,⟨⟨(R u1 Z823 1),(R Z5109 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z7223,Z1951,Z1951⟩,Z2684,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4777 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z5475 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2188,(R Z7727 u88 88),Z2188,Z2188⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z4902 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1569,Z6780,Z1569,Z1569⟩,(R u126 Z2382 126),Z3422⟩,⟨⟨Z653,(R Z4988 u78 78),Z653,Z653⟩,⟨(R Z1789 u36 36),(R Z6993 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 (R u117 Z2551 117) 121),Z3694⟩,⟨⟨Z879,(R Z5195 u90 90),Z879,Z879⟩,⟨Z1976,Z7324,Z1976,Z1976⟩,(R (R (R u117 Z2766 117) u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4796 u12 12) u76 76) u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1200,Z5777,Z1200,Z1200⟩,⟨Z2228,(R Z7845 u119 119),Z2228,Z2228⟩,(R Z3118 u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4926 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1605 u91 91),(R Z6832 u88 88),(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2425,Z3491⟩,⟨⟨(R u7 Z719 7),(R Z5028 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1854 100),(R Z7084 u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2619,Z3737⟩,⟨⟨Z942,Z5292,Z942,Z942⟩,⟨(R u71 Z2018 71),Z7494,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2831,(R (R Z3997 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4688,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,(R Z5338 u90 90),Z1044,Z1044⟩,⟨Z2080,(R Z7581 u88 88),Z2080,Z2080⟩,(R u57 Z2939 57)⟩,⟨⟨Z292,(R (R Z4858 u12 12) u76 76),Z292,Z292⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z5861,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,Z2269,Z3319⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4950 u78 78) u90 90),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1700 65),Z6894,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2461,Z3568⟩,⟨⟨Z782,(R Z5070 u84 84),Z782,Z782⟩,⟨(R u117 Z1900 117),Z7163,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2664 u119 119),Z3786⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4748 u12 12) u76 76) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1090 30),(R Z5398 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7627,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z4882 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6743,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2328,Z3380⟩,⟨⟨(R Z545 u91 91),(R Z4971 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u100 Z1749 100),Z6940,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2507,Z3647⟩,⟨⟨(R u65 Z843 65),(R Z5162 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1955,Z7262,Z1955,Z1955⟩,Z2694,Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4782 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R Z5496 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,(R Z7743 u28 28),Z2196,Z2196⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z4911 u78 78) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1579,(R Z6796 u28 28),Z1579,Z1579⟩,(R Z2396 u78 78),Z3428⟩,⟨⟨(R u30 Z658 30),(R Z5007 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1797 100),Z7027,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R Z2582 u54 54) u58 58),Z3710⟩,⟨⟨Z909,(R Z5200 u90 90),Z909,Z909⟩,⟨(R u7 Z1986 7),Z7403,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u117 Z2771 117) u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4803 u12 12) u76 76) u91 91),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1207,Z5797,Z1207,Z1207⟩,Z2235,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z4930 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1653 u88 88) u94 94),Z6857,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,Z2429,Z3503⟩,⟨⟨(R u7 Z725 7),(R Z5036 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1858 100),Z7092,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2630,Z3754⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5304,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2044,Z7507,Z2044,Z2044⟩,(R Z2849 u53 53),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4734 u12 12) u76 76) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),(R Z5346 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2112 121),(R Z7589 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z297 u78 78),(R (R Z4863 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1484,Z6713,Z1484,Z1484⟩,(R u100 Z2276 100),Z3328⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4955 u78 78) u91 91),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1712,Z6898,Z1712,Z1712⟩,(R (R Z2477 u46 46) u64 64),Z3609⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5083 u84 84) u90 90),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u117 Z1914 117),(R Z7172 u119 119),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2668,Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5407 u90 90),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2171,(R Z7632 u119 119),Z2171,Z2171⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4887 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6750,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2336,Z3386⟩,⟨⟨Z621,(R Z4976 u78 78),Z621,Z621⟩,⟨(R u100 Z1753 100),Z6954,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2522 57),Z3663⟩,⟨⟨(R u65 Z851 65),(R Z5180 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1962,Z7293,Z1962,Z1962⟩,(R u100 Z2700 100),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5553,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,Z7812,Z2210,Z2210⟩,Z3071⟩,⟨⟨(R u71 Z362 71),(R (R Z4916 u78 78) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1588,Z6802,Z1588,Z1588⟩,Z2407,Z3445⟩,⟨⟨(R u30 Z666 30),(R Z5014 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1846 100),Z7046,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2605,Z3718⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5205 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z7415,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u117 Z2807 117) 126),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1251 57),Z5810,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2239,Z3211⟩,⟨⟨(R u65 Z428 65),(R Z4936 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z6874,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,Z2439,Z3512⟩,⟨⟨(R u71 Z740 71),(R Z5042 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1862 100),Z7104,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2637,Z3759⟩,⟨⟨Z973,(R (R Z5318 u90 90) u91 91),Z973,Z973⟩,⟨(R Z2055 u36 36),(R Z7514 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2884,(R Z4119 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4192 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R Z5330 u90 90),Z982,Z982⟩,⟨(R u100 Z2067 100),(R Z7520 u88 88),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z247,(R (R Z4821 u12 12) u76 76),Z247,Z247⟩,⟨(R (R Z1312 u28 28) u58 58),Z5840,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2245,Z3256⟩,⟨⟨Z447,(R (R Z4942 u78 78) u90 90),Z447,Z447⟩,⟨(R u1 Z1674 1),Z6887,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2449,Z3524⟩,⟨⟨(R u71 Z749 71),(R Z5055 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1868 100),(R Z7126 u88 88),(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2648,Z3775⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4740 u12 12) u76 76) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R Z5368 u90 90),Z1070,Z1070⟩,⟨(R u121 Z2123 121),(R Z7594 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z4869 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6725,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2295,Z3353⟩,⟨⟨(R Z517 u12 12),(R (R Z4961 u78 78) u91 91),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1734 u36 36),(R Z6906 u88 88),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2489,Z3633⟩,⟨⟨Z811,(R (R Z5093 u84 84) u91 91),Z811,Z811⟩,⟨Z1931,(R Z7204 u88 88),Z1931,Z1931⟩,Z2677,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z5455 u91 91),Z1129,Z1129⟩,⟨Z2185,(R (R Z7695 u28 28) u88 88),Z2185,Z2185⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z4895 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1558,Z6765,Z1558,Z1558⟩,(R Z2347 u125 125),Z3415⟩,⟨⟨(R Z647 u78 78),(R Z4984 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1765,Z6980,Z1765,Z1765⟩,(R u121 (R u117 Z2544 117) 121),Z3690⟩,⟨⟨Z871,(R Z5190 u84 84),Z871,Z871⟩,⟨Z1972,Z7314,Z1972,Z1972⟩,(R u117 Z2751 117),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1189,Z5755,Z1189,Z1189⟩,⟨Z2223,Z7830,Z2223,Z2223⟩,Z3106⟩,⟨⟨(R Z386 u88 88),(R (R Z4922 u78 78) u91 91),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R Z1601 u91 91),Z6814,(R Z1601 u91 91),(R Z1601 u91 91)⟩,Z2420,Z3471⟩,⟨⟨(R u7 Z713 7),(R Z5022 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1851 100),Z7069,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2612,Z3732⟩,⟨⟨Z935,Z5225,Z935,Z935⟩,⟨(R u71 Z2010 71),Z7486,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z2816 126),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4260 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z992 u28 28),(R Z5334 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u100 Z2073 100),Z7562,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R (R (R Z2928 u88 88) u119 119) u128 128)⟩,⟨⟨Z270,(R (R Z4853 u12 12) u76 76),Z270,Z270⟩,⟨(R Z1365 u28 28),Z5854,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2266 u12 12) u36 36),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨(R Z464 u12 12),(R (R Z4946 u78 78) u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u65 Z1694 65),(R Z6891 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2453,Z3548⟩,⟨⟨Z773,(R Z5066 u84 84),Z773,Z773⟩,⟨Z1893,Z7150,Z1893,Z1893⟩,(R Z2660 u119 119),Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4744 u12 12) u76 76) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5384 u90 90),Z1082,Z1082⟩,⟨Z2136,Z7614,Z2136,Z2136⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z4875 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6734,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R (R Z2320 u46 46) u61 61),Z3372⟩,⟨⟨(R Z541 u76 76),(R Z4968 u78 78),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u100 Z1741 100),Z6932,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2503 u128 128),Z3642⟩,⟨⟨(R u1 Z825 1),(R Z5110 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1952,(R Z7227 u88 88),Z1952,Z1952⟩,(R Z2689 u36 36),Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4778 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z5482 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,(R Z7728 u88 88),Z2189,Z2189⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4904 u78 78) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1571,(R Z6782 u88 88),Z1571,Z1571⟩,(R u126 Z2386 126),Z3424⟩,⟨⟨Z654,(R Z4989 u78 78),Z654,Z654⟩,⟨(R Z1790 u36 36),(R Z6995 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2560,Z3696⟩,⟨⟨Z882,(R Z5197 u90 90),Z882,Z882⟩,⟨Z1977,Z7367,Z1977,Z1977⟩,(R (R (R u117 Z2767 117) u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4797 u12 12) u76 76) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1201,Z5790,Z1201,Z1201⟩,⟨Z2232,Z7846,Z2232,Z2232⟩,(R Z3119 u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4927 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,(R Z6835 u88 88),Z1606,Z1606⟩,Z2426,Z3498⟩,⟨⟨(R u7 Z720 7),(R Z5029 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1855 100),Z7088,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2620,Z3750⟩,⟨⟨Z943,Z5293,Z943,Z943⟩,⟨(R u71 Z2021 71),Z7497,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2832,(R (R Z4009 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4704,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u53 53),(R Z5339 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2086 57),(R Z7584 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z294 u78 78),(R (R Z4860 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5866,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R u100 Z2270 100),Z3321⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4951 u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1701 65),Z6895,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2463,Z3569⟩,⟨⟨(R Z783 u12 12),(R Z5072 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u117 Z1903 117),Z7165,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2665 u119 119),Z3787⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4749 u12 12) u76 76) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R Z5400 u90 90),Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),Z7628,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z4883 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6745,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2330,Z3382⟩,⟨⟨Z599,(R Z4972 u78 78),Z599,Z599⟩,⟨(R u100 Z1750 100),Z6941,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u57 Z2509 57),Z3649⟩,⟨⟨(R u65 Z845 65),(R Z5167 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,Z7283,Z1957,Z1957⟩,(R u100 Z2695 100),Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4783 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R Z5498 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R (R Z7753 u28 28) u119 119),Z2198,Z2198⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z4912 u78 78) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1581,Z6798,Z1581,Z1581⟩,Z2401,Z3430⟩,⟨⟨(R u30 Z660 30),(R Z5009 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u100 Z1799 100),Z7031,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2584 u58 58),Z3712⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5201 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z7406,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u117 Z2800 117) 126),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4804 u12 12) u76 76) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),Z5804,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2236,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z422 65),(R Z4931 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),Z6858,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,Z2430,Z3505⟩,⟨⟨(R u71 Z733 71),(R Z5037 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1859 100),Z7093,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2632,Z3755⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5313 u90 90) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2045,Z7509,Z2045,Z2045⟩,Z2850,(R (R Z4057 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R Z5347 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2115 121),(R Z7590 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z298 u78 78),(R (R Z4865 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1485,Z6715,Z1485,Z1485⟩,(R u100 Z2279 100),Z3335⟩,⟨⟨Z509,(R (R Z4956 u78 78) u91 91),Z509,Z509⟩,⟨Z1720,Z6899,Z1720,Z1720⟩,(R (R Z2480 u46 46) u64 64),Z3611⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z5085 u84 84) u90 90),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1919,Z7179,Z1919,Z1919⟩,Z2670,Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5409 u90 90),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2175,(R Z7635 u88 88),Z2175,Z2175⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z4888 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6751,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R Z2342 u125 125),Z3388⟩,⟨⟨Z623,(R Z4977 u78 78),Z623,Z623⟩,⟨(R u100 Z1754 100),Z6956,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2535 121),Z3665⟩,⟨⟨(R u65 Z853 65),(R Z5181 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1963,Z7294,Z1963,Z1963⟩,Z2703,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z5566,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,Z7813,Z2212,Z2212⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4918 u78 78) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1589,Z6804,Z1589,Z1589⟩,Z2408,Z3446⟩,⟨⟨(R u30 Z669 30),(R Z5016 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1847 100),Z7050,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2607,Z3725⟩,⟨⟨(R Z915 u90 90),(R Z5206 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),Z7417,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z2809 126),(R (R (R Z3973 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),Z5817,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2240,Z3231⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4937 u78 78) u90 90) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,Z6878,Z1659,Z1659⟩,Z2440,Z3515⟩,⟨⟨(R u71 Z742 71),(R Z5044 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1863 100),Z7105,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2638,Z3760⟩,⟨⟨Z974,(R (R Z5320 u90 90) u91 91),Z974,Z974⟩,⟨(R Z2056 u36 36),(R Z7515 u88 88),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2885,(R (R Z4131 u84 84) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25778 ok25778)
