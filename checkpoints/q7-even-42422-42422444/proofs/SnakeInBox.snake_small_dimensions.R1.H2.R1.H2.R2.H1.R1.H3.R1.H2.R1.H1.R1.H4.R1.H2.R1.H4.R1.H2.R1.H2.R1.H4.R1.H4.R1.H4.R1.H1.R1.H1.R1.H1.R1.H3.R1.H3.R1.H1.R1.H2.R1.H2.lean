import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s38584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 9150666010240467468316) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 1035945568885194810) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212065) (lf 134706147819630) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (node (lf 1035927981061849222) (lf 1035944469373550632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490487432) (lf 9150548940839411433544) (lf 13490487432) (lf 13490487432)) (node (lf 13282196226605658701896) (lf 5682272791614206427148) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 10805715085) (lf 109960223064122) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 1080963973643681844) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 9150621011627589025888) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 693636811356061718) (lf 2023543) (lf 2023543))) (node (node (lf 101165808402568) (lf 7084324429206577840156) (lf 101165808402568) (lf 101165808402568)) (node (lf 532509) (lf 1144040757645852724) (lf 532509) (lf 532509)) (node (lf 122610379350171) (lf 1103489670912180246) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326221) (lf 882806693175001126) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 112155286732840) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 1080990361923141690) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 6272523563778688778248) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 9328558120) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994520702001000833034) (lf 1117018059967332392) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 42336231399437) (lf 9372062992111659581512) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143398363182) (lf 7305631306099873546252) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161207443) (lf 954868683447631936) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 954868679756480564) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 1103473177297993736) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114783927) (lf 6125039693076896153626) (lf 17114783927) (lf 17114783927))) (node (node (lf 981871590588432522) (lf 1144000075715215388) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372719) (lf 9150449851752004452406) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 1103475377931894816) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 93464394596394) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 116553870164008) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 8855392024062220468288) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526567) (lf 747672310840082440) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647179) (lf 131948911853575) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 1144008871808237612) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 8855446078252865290324) (lf 7449747535) (lf 7449747535)) (node (lf 17114718415) (lf 101164465717260) (lf 17114718415) (lf 17114718415))) (node (node (lf 954848892909928580) (lf 1117009265149542484) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 1117004865827602484) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 1103475376589717516) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884563509310) (lf 855768596964950042) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88521223348365) (lf 8855301932278463594524) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 8855464076158700388406) (lf 106115691389089) (lf 106115691389089)) (node (lf 105785658228184424664121374) (lf 1103490771363348516) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309861) (lf 107764488208452) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 125355399856260) (lf 918844280247222312) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852101) (lf 9372026958916594040896) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121098343) (lf 5534689831825006821388) (lf 8121098343) (lf 8121098343))) (node (node (lf 1433759) (lf 116557561364532) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 9150485875051465343020) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 8855464093750886432854) (lf 53331750395977) (lf 53331750395977)) (node (lf 679987) (lf 693635712381304852) (lf 679987) (lf 679987))) (node (node (lf 118209782210711) (lf 1117019160754192486) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 1026940568519524404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 1103478675661520916) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 909815091028377632) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 8043744272225569259548) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 963880277192015930) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 1103490771766001706) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309873) (lf 999910174259609674) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 10625756967207516225552) (lf 94561892663336) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907840344261) (lf 1080983764853276730) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101313184) (lf 134703328460868) (lf 15101313184) (lf 15101313184))) (node (node (lf 221195) (lf 3408255) (lf 221195) (lf 221195)) (node (lf 22542605918217) (lf 1008923970718318632) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500821782538) (lf 8412724213885960978504) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040878251) (lf 8191029985643268849676) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879587985) (lf 117657073008698) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 112155286782004) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 9150621013826612281444) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 828752501456273430) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 819740897712701468) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 864791188308705334) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 1103503964563554326) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 101166210547750) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 123151745187880) (lf 123708011454609) (lf 123708011454609)) (node (lf 98530627489893313900199942) (lf 1144046255204073530) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134155788370116) (lf 6272559592575707807752) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 112711552835717) (lf 105562176487464) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452195) (lf 1144040757645852712) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 828753600296828940) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 1116998270033264704) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1026926274868150324) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 1103486371437723656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 7010483408616565243930) (lf 2039929) (lf 2039929))) (node (node (lf 2214830107) (lf 900805692213379100) (lf 2214830107) (lf 2214830107)) (node (lf 140200686117023) (lf 9371846809433940754486) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832803997) (lf 1103490771094913056) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 101166881636400) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3244383) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 125351036928040) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 9371909865326282195008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 828759097586614280) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723245044590002182) (lf 136348770959400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119165653132) (lf 981879282807029804) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 909804095912099852) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10256777044238822162438) (lf 1080981565829988363) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669463) (lf 1035944469373550644) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 1103489670241091596) (lf 135804653068439) (lf 135804653068439)) (node (lf 140203773386943) (lf 828753601639006240) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990879889489084564) (lf 8043681221830785957916) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624272048) (lf 9372062982216054931510) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025195727) (lf 1103503965503078436) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 111063023091786) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 1026930672914726952) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166948361) (lf 8855355999663247949896) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121016361) (lf 6124985642184786214924) (lf 8121016361) (lf 8121016361))) (node (node (lf 1187857) (lf 125351036878859) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 8265105209906579554348) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 9371981935014948159574) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 7010483405318030360596) (lf 2007251) (lf 2007251))) (node (node (lf 12416376981) (lf 85765396955164) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 1144034160575987764) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 1103490770289606676) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 828755800930730020) (lf 3383707) (lf 3383707))) (node (node (lf 10805829783) (lf 8265123215508996046876) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1117002666804314170) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161194654) (lf 134702523875376) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3522869)))) (node (node (node (node (lf 286731) (lf 3162443) (lf 286731) (lf 286731)) (node (lf 12953329823) (lf 1026915279751708712) (lf 12953329823) (lf 12953329823)) (node (lf 125907571875973) (lf 1035951066443415610) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876195) (lf 134703731048522) (lf 1876195) (lf 1876195))) (node (node (lf 1269899) (lf 85764591550475) (lf 1269899) (lf 1269899)) (node (lf 2751782921) (lf 1117010363385823272) (lf 2751782921) (lf 2751782921)) (node (lf 14698520779) (lf 8855464086054305038408) (lf 14698520779) (lf 14698520779)) (node (lf 15973761194) (lf 7010456379322219577356) (lf 15973761194) (lf 15973761194))) (node (node (lf 1812111379) (lf 125351036928011) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 123151745237044) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 9150666050922397696102) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 792716003158392854) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421711769747) (lf 918820090991247388) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211759) (lf 1026920777309962294) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253867162) (lf 1103475377529241626) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 1071947978161913894) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 136347495333928) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 7822338327135587500096) (lf 118210990497987) (lf 118210990497987)) (node (lf 1892455) (lf 7010438362724686807048) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 117656804573224) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 864785690750517292) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 8265105231896812109908) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735783) (lf 8191120057635816423436) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981046450943836164) (lf 1117002668079775816) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 1144019866924613684) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 134699301928968) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905708437688) (lf 828752501724708890) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888187405) (lf 1026906483658801180) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287656606) (lf 8412670160794827784246) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332690034775) (lf 1103503965234642976) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 891809489148756016) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 139646432919592) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 8855446067257749012544) (lf 4899528773) (lf 4899528773)) (node (lf 1071983720075411622) (lf 855758701897170952) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433745) (lf 100059182432267) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 1116987273641410604) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 9371981933915436531796) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 5903633724897170210836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159251) (lf 1117015860944044043) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 981902372551442484) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 134699570364428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203706269886) (lf 765699903489130528) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1302559) (lf 9150485866255372320796) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 963875879145439290) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 1103489671985922086) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195179) (lf 891817185193279550) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 1144024264971190312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416009) (lf 8265096218100487585864) (lf 5436416009) (lf 5436416009)) (node (lf 7584129065) (lf 7010429357724455305228) (lf 7584129065) (lf 7584129065))) (node (node (lf 5435957261) (lf 136348770959412) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 8486529189186280128556) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 8855446081551400173658) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 765693306419363860) (lf 2023603) (lf 2023603))) (node (node (lf 10805747849) (lf 963856087935942684) (lf 10805747849) (lf 10805747849)) (node (lf 3959775259) (lf 1117015860944044084) (lf 3959775259) (lf 3959775259)) (node (lf 12691900407449987498056) (lf 1103503964429336596) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260681) (lf 101166076264484) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 9150593952646429409308) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 1008922871206674490) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843297) (lf 1103512762401538096) (lf 1843297) (lf 1843297)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 12953329821) (lf 100059182432296) (lf 12953329821) (lf 12953329821)) (node (lf 8412670172896167502018) (lf 1035953265466703930) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007363) (lf 134705073340504) (lf 15504007363) (lf 15504007363))) (node (node (lf 80999653353768227677749252) (lf 85771235573788) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670217) (lf 1080987063388209192) (lf 3288670217) (lf 3288670217)) (node (lf 8043708269824413548682) (lf 9150620998433449492552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 6272613637970259607564) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 131950724382778) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 136347495383092) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972369429) (lf 1103464381204840456) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 855766397941694486) (lf 16712130775) (lf 16712130775))) (node (node (lf 711654513434574986) (lf 1026906483658752028) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823216672815) (lf 7527136373262611120182) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305051) (lf 134700509823002) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 101166478917674) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 1035927976698888232) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 8855355995265201438784) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 6493992579054663139336) (lf 6912794663) (lf 6912794663))) (node (node (lf 385041) (lf 125351036780555) (lf 385041) (lf 385041)) (node (lf 3288702989) (lf 1026915279751774252) (lf 3288702989) (lf 3288702989)) (node (lf 1695823) (lf 9150548947436481200212) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 792710506137124876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10537312389) (lf 1026937272601968724) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091763) (lf 1026930672914726964) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106488855) (lf 1103466580496564236) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 855785094605422618) (lf 2089087) (lf 2089087))) (node (node (lf 88521223397525) (lf 7379562406379015110684) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 8412724203990356328502) (lf 1581121) (lf 1581121)) (node (lf 69825498701855) (lf 1103478676735262756) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326241) (lf 1071953475720052784) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 1035933474257109032) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 9150611986836148224064) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584145509) (lf 891787498379329544) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695883) (lf 105557411659787) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 8412580083304722071596) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 8412724221582542372950) (lf 16040845519) (lf 16040845519)) (node (lf 16175186096) (lf 6272586620770541846548) (lf 16175186096) (lf 16175186096))) (node (node (lf 14429905047) (lf 1117018060974129252) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 1080981565829988404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 1103469879568367636) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 792721500716531744) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 8265096193911231774748) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 1035933474257109050) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 1103503965637296166) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178801) (lf 891820484265033796) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 1117004865827602472) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514207752328) (lf 9150539933640156676168) (lf 110514207752328) (lf 110514207752328)) (node (lf 8121098313) (lf 666609716033650700) (lf 8121098313) (lf 8121098313))) (node (node (lf 3288604689) (lf 1008906381418037302) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622121) (lf 100059450884148) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 8855464099248444571744) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 5903651740395191353366) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 828750302433935496) (lf 1080949679992406044) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 483373) (lf 1117018059967332404) (lf 483373) (lf 483373)) (node (lf 1558297154224275530) (lf 1103473178237517846) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 828755801064947750) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 9150611967044938924060) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115943860034904068) (lf 1117009263874179130) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332287299617) (lf 134703731900490) (lf 53332287299617) (lf 53332287299617)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 10625612834976808796176) (lf 9372026939125384740892) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840311491) (lf 1080981565829988410) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101313244) (lf 134702925742142) (lf 15101313244) (lf 15101313244))) (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (node (lf 1035927981531652230) (lf 1080980466318344232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 9371909869724328706120) (lf 1663051) (lf 1663051)) (node (lf 13282160192310947151912) (lf 6493929530858903093260) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 11879456909) (lf 109960491499578) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 1116992771199516724) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 9150666047623862812768) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 6493974572352735019030) (lf 8523817079) (lf 8523817079))) (node (node (lf 101165808386184) (lf 7379472334386467536924) (lf 101165808386184) (lf 101165808386184)) (node (lf 434221) (lf 1117024657037197364) (lf 434221) (lf 434221)) (node (lf 121510733439179) (lf 1103490770423824406) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162383) (lf 891813892429758502) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (node (lf 12953329809) (lf 116553870114856) (lf 12953329809) (lf 12953329809)) (node (lf 8412670172896167501956) (lf 1117019159478976570) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778560549) (lf 630578719991365640) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 100059182333963) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994520702000933650442) (lf 1144039658134208552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388872717) (lf 8412724216084984234060) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584177088541343790) (lf 720652911562194956) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 12013756563) (lf 1008911876090232839) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 963875879145439284) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 1103475376321282056) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781975) (lf 6272613645666841002010) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 8264961085922410414108) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 7822320307239519846454) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 134702523744288) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 855785096081817648) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 117653516009512) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 9150539929242110165056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 765686708812726280) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385055) (lf 131948911853579) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 8412535047308448284716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 9150593983432754987092) (lf 5302214727) (lf 5302214727)) (node (lf 17114718383) (lf 855760900383555596) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 1008923973604081750) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 963886874261880884) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 1103478675124649996) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310388959) (lf 891797393983979546) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506840682645) (lf 9150449837458353291292) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691323553) (lf 9150611981338590085174) (lf 106115691323553) (lf 106115691323553)) (node (lf 105785658228184424395685918) (lf 1103492970386636836) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162407) (lf 108863999836230) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 3260783) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 954873077803057192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 9372062987713613070400) (lf 5436416069) (lf 5436416069)) (node (lf 7584145481) (lf 5682263784414951669772) (lf 7584145481) (lf 7584145481))) (node (node (lf 1695903) (lf 119852807651339) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 7896161321232462676012) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 9150611998930776129622) (lf 62127843418185) (lf 62127843418185)) (node (lf 1666396739890462770) (lf 6272613642368306118676) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026205551422750854) (lf 1117024658043895920) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 1035947767908483124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 134702523645972) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 87966836457504) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 8265105201110486532124) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 1008916274136809530) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579551) (lf 134701583564842) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326257) (lf 122052099637328) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 10805829789) (lf 864785690750451752) (lf 10805829789) (lf 10805829789)) (node (lf 112713432342661) (lf 1117012562409111610) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101296800) (lf 134703462613062) (lf 15101296800) (lf 15101296800))) (node (node (lf 352267) (lf 3441023) (lf 352267) (lf 352267)) (node (lf 2751782949) (lf 1026938369496236072) (lf 2751782949) (lf 2751782949)) (node (lf 12175256455500754599946) (lf 9150593976835685220424) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040681643) (lf 6125012663782550487052) (lf 16040681643) (lf 16040681643))) (node (node (lf 792721505079361672) (lf 119852807700491) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132504104607919) (lf 116553870164020) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698602707) (lf 9371981942711529554020) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 828753600967917590) (lf 8523800679) (lf 8523800679))) (node (node (lf 85231410240267290920763402) (lf 85765799706652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 900819985864540214) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 1103469879971020826) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 999900283486847014) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 125351036878888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 1144050653250650170) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155788370084) (lf 666607517547266056) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 112711552966797) (lf 116557292929064) (lf 112711552966797) (lf 112711552966797)) (node (lf 783720904639398026) (lf 1117024657037197352) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793849485) (lf 9371972922318135263308) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734831) (lf 828755799320117260) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801187861) (lf 1008916274136809479) (lf 46732801187861) (lf 46732801187861)) (node (lf 100067571941522) (lf 1035933474257109044) (lf 100067571941522) (lf 100067571941522)) (node (lf 1098999269653364884) (lf 1103489669972656136) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 206716307161176) (lf 7305631313796454940698) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 15944730714125) (lf 954848888547131420) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551833759) (lf 8265060179407863906358) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832738461) (lf 1103492970118201376) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 999900284157935664) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 126450682773544) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 8855419045659984740416) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 792708307113869320) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187979) (lf 139646432772107) (lf 1187979) (lf 1187979)) (node (lf 96768634421388) (lf 1008900880973905964) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449731143) (lf 9371972926716181774420) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 76971720179724) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044239291965446) (lf 1117010364661170262) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841255) (lf 1080980466318344244) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 1103490769752735756) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204243271902) (lf 747685504442744864) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 990879889489084556) (lf 8265042150715703230492) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624272032) (lf 900825483422728250) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202833862875) (lf 1103512761596231716) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 111063023157322) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 1035937872303685672) (lf 56628540153895) (lf 56628540153895)) (node (lf 4899512329) (lf 9150503904843137646664) (lf 4899512329) (lf 4899512329)) (node (lf 6912811049) (lf 6272559594774731063308) (lf 6912811049) (lf 6912811049))) (node (node (lf 1140957193) (lf 126450682724363) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 9150548925446248644652) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487368) (lf 9150666042126304673878) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2007219) (lf 7305631310497920057364) (lf 2007219) (lf 2007219))) (node (node (lf 10805764233) (lf 85765799608348) (lf 10805764233) (lf 10805764233)) (node (lf 16711688377) (lf 1026943867054456884) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 1103492969312894996) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 765702102512386084) (lf 3178761) (lf 3178761))) (node (node (lf 12819112095) (lf 9371927859933582409756) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 1144024264971190330) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 1103489672657010736) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359031)))) (node (node (node (node (lf 548875) (lf 3195211) (lf 548875) (lf 548875)) (node (lf 15100813471) (lf 1080958476085461032) (lf 15100813471) (lf 15100813471)) (node (lf 125908377247941) (lf 1080987063388209210) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 16442392656) (lf 15369789635) (lf 15369789635))) (node (node (lf 1400971) (lf 85765396856843) (lf 1400971) (lf 1400971)) (node (lf 26940786647049) (lf 1026940568519524392) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198019) (lf 9150611991234194735176) (lf 13893198019) (lf 13893198019)) (node (lf 15973564586) (lf 7305604284502109274124) (lf 15973564586) (lf 15973564586))) (node (node (lf 1812127763) (lf 126450682773515) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 125351036928052) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569875) (lf 9372063008604333998182) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 101165136740374) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194837147) (lf 954848888547082268) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 1035927976698921014) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253801626) (lf 134702523695130) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227925) (lf 828759099868315690) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 139646432870440) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 8043699256020504772672) (lf 127007083520195) (lf 127007083520195)) (node (lf 6913024071) (lf 675614716802023432) (lf 6913024071) (lf 6913024071))) (node (node (lf 7527046286980976582794) (lf 117657073008680) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 900814488306352172) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960038027404) (lf 8412679184486756958292) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507192058063) (lf 828759097855049740) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10537312403) (lf 963886877818667092) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 954873077803057204) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1103503963624030216) (lf 1761367) (lf 1761367)) (node (lf 16712106168) (lf 828753601236353050) (lf 16712106168) (lf 16712106168))) (node (node (lf 2214830101) (lf 1035913683047759900) (lf 2214830101) (lf 2214830101)) (node (lf 1144019871287591070) (lf 9150539923744552026166) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701915) (lf 1103512761327796256) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 909823887121399856) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 88253503491431971867082756) (lf 900825483422728232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 9150593972437638709312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108012517094375590) (lf 7305793433487435923464) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695889) (lf 100064886702132) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 7527136367765052981292) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 9150666041026793046100) (lf 16040714443) (lf 16040714443)) (node (lf 7583965233) (lf 6493929535256949604372) (lf 7583965233) (lf 7583965233))) (node (node (lf 14429642899) (lf 1117015862219309152) (lf 14429642899) (lf 14429642899)) (node (lf 135802505322663) (lf 1008923970718318644) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 1103503963892465676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1148553160883421374) (lf 828759099197227040) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214846491) (lf 9371846795140289593372) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 981890277923356730) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 1103490771497566246) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244331) (lf 909831583702794302) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 954875276826345512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286921) (lf 8412670170690432434248) (lf 5973286921) (lf 5973286921)) (node (lf 8121000009) (lf 7231790286609372577804) (lf 8121000009) (lf 8121000009))) (node (node (lf 2214731785) (lf 100059450884107) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 8855464070661142249516) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 9371972930014716657754) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 891794095449096212) (lf 1859795) (lf 1859795))) (node (node (lf 12416458901) (lf 1008892084880736284) (lf 12416458901) (lf 12416458901)) (node (lf 34638576050203) (lf 1144037459110920244) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987481672) (lf 1103466581167652886) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293449) (lf 101166076330020) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 9371954881531346681884) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 1026937269984591930) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 134702926594110) (lf 53332690018385) (lf 53332690018385)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 3892740136) (lf 15100813469) (lf 15100813469)) (node (lf 7822338331541218279556) (lf 1080989262411497530) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 134706147213400) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000833945388945089052676) (lf 1008892084880637959) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 1117015860944044072) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9371981927318366765128) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 6493974566855176880140) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 136347495383051) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 139646432919604) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 46734814781461) (lf 1103466580228128776) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 891795194960723990) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043492070650799079562) (lf 1035913683047710748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96111964126363120197550110) (lf 8412580088802280210486) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 134700509888538) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 101166478983210) (lf 3211543) (lf 3211543)))) (node (node (node (lf 872488965) (lf 3342681) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 1080963973643681832) (lf 15235063971) (lf 15235063971)) (node (lf 127007486173379) (lf 9371864829330008408128) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029808365639) (lf 828752500516749320) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 647185) (lf 125353654517800) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 1035922479140732972) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 8265123246295321624660) (lf 5436465227) (lf 5436465227)) (node (lf 17114718439) (lf 882806691430170636) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295474325) (lf 1080980466318344199) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957927) (lf 1080973869248479284) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 1103469879031496716) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 101165405175834) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223397517) (lf 7527136358968959959068) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356162593) (lf 8486511180285328752694) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451415) (lf 134702523777060) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178789) (lf 1071953475720118320) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 94569074278532) (lf 1080969471201902632) (lf 94569074278532) (lf 94569074278532)) (node (lf 5973286983) (lf 9371972915721065496640) (lf 5973286983) (lf 5973286983)) (node (lf 8121016421) (lf 891787498916200456) (lf 8121016421) (lf 8121016421))) (node (node (lf 1302663) (lf 105562444922932) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 9150449846254446313516) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412365) (lf 8486511197877514797142) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175186096) (lf 828747003763834900) (lf 16175186096) (lf 16175186096))) (node (node (lf 100615985488019) (lf 1117018061242564708) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 1117010363385823284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 1103472078591655956) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 101165807894560) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 8412670146501176623132) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1080969471201902650) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 1103478677137915946) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211569) (lf 107758045757508) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205152082650513412) (lf 3506553) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 127005875364007) (lf 963886874261880872) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514207752328) (lf 8043744296414825070664) (lf 110514207752328) (lf 110514207752328)) (node (lf 8121098281) (lf 666609716570521612) (lf 8121098281) (lf 8121098281))) (node (node (lf 5436088337) (lf 1080963973643681803) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446959) (lf 864791188308672564) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107603027) (lf 9150612004428334268512) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 6493947550754970746902) (lf 2040053) (lf 2040053))) (node (node (lf 87970997764232) (lf 1116978477548240924) (lf 87970997764232) (lf 87970997764232)) (node (lf 483357) (lf 1144039658134208564) (lf 483357) (lf 483357)) (node (lf 1558297154224275482) (lf 1103475377260806166) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 828759099599880230) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104918) (lf 9371972895929856196636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342723) (lf 1144030862041055290) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401457315920) (lf 16443179088) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 94561490010152) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 1117010363385823290) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958095008) (lf 134702925807678) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 900799099506311300) (lf 3359103) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 1117009263874179112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 8265123239698251857992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605658472488) (lf 7010438364923710062604) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 10805715081) (lf 116553870163979) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491159056) (lf 105557411708980) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698586323) (lf 9372026976508780085344) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 7010483406417541988374) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 8412490002516081475612) (lf 1269787) (lf 1269787)) (node (lf 434205) (lf 1144046255204073524) (lf 434205) (lf 434205)) (node (lf 121510733373595) (lf 134700241387542) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 909828290939273254) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 117653515960360) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1144040757645852730) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 630578720528236552) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293049477) (lf 3892641803) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 1080990361923141672) (lf 11745468587) (lf 11745468587)) (node (lf 1495239061920055308) (lf 8486511192379956658252) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110621361578709332299202606) (lf 720652912099065868) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161240211) (lf 1008911876090232843) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 981890277923356724) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 1103478674856214536) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 6493974574551758274586) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236565) (lf 8412535038512355262492) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117047) (lf 8265042165009354391606) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101304989) (lf 1103486373048336416) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 909828291610361904) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 119852807700520) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 8265105220901695832128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726941383) (lf 765686709349597192) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647199) (lf 131950724382760) (lf 647199) (lf 647199)) (node (lf 96768634470564) (lf 864785690750566444) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989323) (lf 8486529211176512684116) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452495) (lf 855760900920426508) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256632915856606773254) (lf 1026938371845161046) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 1008922871206674484) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 134702523580428) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310388927) (lf 84668301574170) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506840682637) (lf 9371810766343270563868) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288670369) (lf 9371972910223507357750) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658223678075989245982) (lf 134701180911652) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211559) (lf 108863999901766) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 125355869642884) (lf 963880277192015912) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120437257) (lf 8043699260418551283784) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584145449) (lf 5903624713299868942348) (lf 7584145449) (lf 7584145449))) (node (node (lf 1695919) (lf 119856096297012) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 8265096202707324796972) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 9371972927815693402198) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 6493974571253223391252) (lf 2023669) (lf 2023669))) (node (node (lf 10805764245) (lf 1117024658312331376) (lf 10805764245) (lf 10805764245)) (node (lf 12953526455) (lf 1080983764853276724) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 1103486372243030036) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 6494001601647080685604) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 9150548916650155622428) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1026930672914726970) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161194702) (lf 134701583630378) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3375413) (lf 130849266401360) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 106113677910173) (lf 918828887084204072) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377215173) (lf 1144034160575987770) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 134703462678598) (lf 1859683) (lf 1859683))) (node (node (lf 614411) (lf 3506559) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 1035945568885194792) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 9371954905720602493000) (lf 13893214411) (lf 13893214411)) (node (lf 15235375275) (lf 6272586616372495335436) (lf 15235375275) (lf 15235375275))) (node (node (lf 1204243) (lf 119856096297018) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 117653516009524) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 9150666049822886068324) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 765694405394120726) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590831888008332066826) (lf 864776894657495068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244527) (lf 918834384642457654) (lf 35738356244527) (lf 35738356244527)) (node (lf 120410684874907) (lf 1103472078994309146) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 1071957877524906022) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 126450682724392) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 8855337980866691924032) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099004218327990436) (lf 5682272789415183171592) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 6346382602072256233604) (lf 116553870016523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 819749693805723692) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 9150666036628746534988) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 765688907835981836) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801122309) (lf 1008916274136809483) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557072917) (lf 1080969471201902644) (lf 3557072917) (lf 3557072917)) (node (lf 1098995421161226388) (lf 1103490769484300296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712122612) (lf 720660608143589402) (lf 16712122612) (lf 16712122612))) (node (node (lf 1946378261) (lf 963856087936090140) (lf 1946378261) (lf 1946378261)) (node (lf 864796144030826654) (lf 7896161326730020814902) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8265136760400524181660) (lf 134700912476192) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293467) (lf 855780691592855600) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 131948912001064) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 9371927879724791709760) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846534) (lf 101164197281800) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1187975) (lf 94567328546860) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 1026915279751823404) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 8855473099850629562452) (lf 7449862223) (lf 7449862223)) (node (lf 7584211025) (lf 999876089399148556) (lf 7584211025) (lf 7584211025))) (node (node (lf 84023517546408279781031942) (lf 1026943867054456839) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 1117009263874179124) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568553951430) (lf 1103492968776024076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204243271870) (lf 828755800662294560) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 990878240020267148) (lf 8412616103305648078876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624206496) (lf 918839882200645690) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025195679) (lf 1103478676869480486) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326247) (lf 12348751952) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 1080973869248479272) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 9371864833728054919240) (lf 5973352521) (lf 5973352521)) (node (lf 8121098341) (lf 6493920523659648335884) (lf 8121098341) (lf 8121098341))) (node (node (lf 2214731789) (lf 131950724382772) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 8412724198492798189612) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 9372026971011221946454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 720657310145576980) (lf 2023651) (lf 2023651))) (node (node (lf 12416458903) (lf 900805692213231644) (lf 12416458903) (lf 12416458903)) (node (lf 136352328261814) (lf 1035951066443415604) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691792317210438565960) (lf 134700107169812) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211529) (lf 828759099465662500) (lf 3211529) (lf 3211529))) (node (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 1117004865827602490) (lf 46734412161093) (lf 46734412161093)) (node (lf 9371954918370892693662) (lf 134701986218032) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3424567)))) (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (node (lf 123708011454623) (lf 1116987273641295912) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 1117015860944044090) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 134705073340496) (lf 15369789603) (lf 15369789603))) (node (node (lf 1663115) (lf 85771235524636) (lf 1663115) (lf 1663115)) (node (lf 3288670245) (lf 1026943867054456872) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 9371972920119112007752) (lf 14698537163) (lf 14698537163)) (node (lf 15168258218) (lf 693631313797922828) (lf 15168258218) (lf 15168258218))) (node (node (lf 10134659219) (lf 126453166161978) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 126450682773556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8043744303020015894674) (lf 1103458883646619656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114800375) (lf 101165136805910) (lf 17114800375) (lf 17114800375))) (node (node (lf 120407060603027) (lf 963856087936040988) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148527) (lf 1116992771199549494) (lf 34638576148527) (lf 34638576148527)) (node (lf 990912328639266970) (lf 1103486372645683226) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277077) (lf 792726998811541546) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3211609) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 1008906378532012072) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 8265060184905422045248) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927751) (lf 6272586614173472079880) (lf 7449927751) (lf 7449927751))) (node (node (lf 139275) (lf 123154362794024) (lf 139275) (lf 139275)) (node (lf 3020251149) (lf 981879282806980652) (lf 3020251149) (lf 3020251149)) (node (lf 990904631520952460) (lf 8486466160781729382484) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192058031) (lf 7305703363693911605260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295408787) (lf 1008922874092453972) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 963880277192015924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 1103463281961631756) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007261) (lf 7305703371390492999706) (lf 2007261) (lf 2007261))) (node (node (lf 2214830093) (lf 1080949679992553500) (lf 2214830093) (lf 2214830093)) (node (lf 9371810785588483047582) (lf 8412679167994082541622) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825498701911) (lf 1103473179177041956) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 96762929479728) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 1008911876090232872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 9371954901322555981888) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720617126) (lf 882780299124572168) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302667) (lf 3892740107) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 7822284272944942678060) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 8412697199984778100822) (lf 14966972615) (lf 14966972615)) (node (lf 1974510) (lf 675621313334919188) (lf 1974510) (lf 1974510))) (node (node (lf 12282224791) (lf 1035953267949748324) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322647) (lf 1026938369496236084) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553853078) (lf 1103464382010146836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162371) (lf 7305703374689027883040) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 8412634117704157593628) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1008911876090232890) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 134701315129382) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260715) (lf 104459510874174) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952419553286) (lf 1008918473160097832) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 110514274869385) (lf 8486457146985404858440) (lf 110514274869385) (lf 110514274869385)) (node (lf 8120999977) (lf 7305577262904345001996) (lf 8120999977) (lf 8120999977))) (node (node (lf 3288473609) (lf 100064886734902) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461164236816) (lf 9372026973210245202010) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859763) (lf 909808493958610964) (lf 1859763) (lf 1859763))) (node (node (lf 12416360585) (lf 1026906483658653724) (lf 12416360585) (lf 12416360585)) (node (lf 532539) (lf 1035953265466703924) (lf 532539) (lf 532539)) (node (lf 1794139) (lf 1103469879702585366) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 999900283352629284) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 8486529180390187106332) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 1035944469373550650) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018337) (lf 134703329247300) (lf 53332690018337) (lf 53332690018337)) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 106113677893777) (lf 105557411659816) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412634141899923931268) (lf 1117018059967332410) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 5460866824533992112136) (lf 1859779) (lf 1859779))) (node (node (lf 81000834017446539126980612) (lf 9060122664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 1035953265466703912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 9150666034429723279432) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897071) (lf 828750301761896460) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 136348770959418) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880016) (lf 900825483422728244) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48933972254741) (lf 1103469878763061256) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 909809593470238742) (lf 17114783975) (lf 17114783975))) (node (node (lf 981871590655615114) (lf 1080949679992504348) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 96114251527134608588390430) (lf 8486367065097252634678) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853197) (lf 1103472079396962336) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 999900283755282474) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 105557411708968) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 7896161332227578953792) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 6494001586253917896712) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 126452897726504) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 1080958476085526572) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 8412724220483030745172) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 909828289194442764) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 1080980466318344203) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 1117002666804314164) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 1103472078054785036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640414) (lf 101165405241370) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 121506840682651) (lf 7822284264148849655836) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362477601) (lf 9150593966940080570422) (lf 4362477601) (lf 4362477601)) (node (lf 105785658228184424664186958) (lf 1103486373316771876) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3195173) (lf 104465953390654) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 125355869642914) (lf 1116998268757737512) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964745) (lf 8855473088855513284672) (lf 48933166964745) (lf 48933166964745)) (node (lf 6913040457) (lf 74772696924168) (lf 6913040457) (lf 6913040457))) (node (node (lf 1433735) (lf 109960223064116) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 7822320301741961707564) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434573) (lf 8855446079352376918102) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974448) (lf 7010456383720266088468) (lf 1974448) (lf 1974448))) (node (node (lf 118208171532435) (lf 1080990363735162982) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 1144031961552699444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 1103473178103300116) (lf 66526426882133) (lf 66526426882133)) (node (lf 3285391) (lf 855771895499833376) (lf 3285391) (lf 3285391))) (node (node (lf 4228112411) (lf 8855392004271011168284) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1116998268757737530) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 134702523826218) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244337) (lf 108857557385286) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205152083120300038) (lf 3539321) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 819750800901554310) (lf 1008922871206674472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514207752328) (lf 8265105225299742343240) (lf 110514207752328) (lf 110514207752328)) (node (lf 7583899689) (lf 8191020978444014092300) (lf 7583899689) (lf 7583899689))) (node (node (lf 5436219409) (lf 105557411708939) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605737) (lf 1026920777309929524) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933443) (lf 9371972933313251541088) (lf 5704933443) (lf 5704933443)) (node (lf 2007269) (lf 828747003898052630) (lf 2007269) (lf 2007269))) (node (node (lf 101165808402580) (lf 774704901304713244) (lf 101165808402580) (lf 101165808402580)) (node (lf 532533) (lf 1080990361923141684) (lf 532533) (lf 532533)) (node (lf 1558295504352788506) (lf 134702523662358) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 792724799788285990) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 8855473069064303984668) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 1008923970718318650) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585320401457315872) (lf 16443179096) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 87046201075363972919820304) (lf 819749693805658152) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747322053) (lf 1035947767908483130) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958095008) (lf 134703328395332) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 1144030862041055272) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175202411205714526218) (lf 9371927884122838220872) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878283) (lf 675616915288408076) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879456905) (lf 116557561364538) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 109955995090996) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 8855473108646722584676) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 720658409120333846) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 9150359765465805717532) (lf 50031738724379) (lf 50031738724379)) (node (lf 368669) (lf 1144050653250650164) (lf 368669) (lf 368669)) (node (lf 122610245066955) (lf 134700241453078) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 101166210482214) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 15101075617) (lf 119852807651368) (lf 15101075617) (lf 15101075617)) (node (lf 56630687899719) (lf 1117024657037197370) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 5534689829625983565832) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479093893) (lf 9328607272) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234467) (lf 1117019159478976552) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 9150593979034708475980) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503584176538181550126) (lf 738667310608580620) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7748434236364146507923) (lf 1008911878976176192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1008911876090232884) (lf 12282388643) (lf 12282388643)) (node (lf 121510330671253) (lf 134702523547656) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 828750302701420570) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236557) (lf 864776894657544220) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 9150485880549023481910) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832804045) (lf 1103489671583268896) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 101166881570864) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 123151745237032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 8855401031261475225664) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805726941351) (lf 8191120055436793167880) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647215) (lf 136348502523944) (lf 647215) (lf 647215)) (node (lf 96768634470540) (lf 900814488306401324) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731147) (lf 8855464092651374805076) (lf 7449731147) (lf 7449731147)) (node (lf 140203773452463) (lf 891789697402585100) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777031044682629126) (lf 1026938372113596502) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669479) (lf 1026937269984591924) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 1103486371706159116) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310257855) (lf 828752502127362080) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 720662262378037388) (lf 7896107269240841109532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194036617376) (lf 9371981917422762115126) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025195735) (lf 134701180977188) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227943) (lf 1071965575314260038) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 1008916274136809512) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286981) (lf 8412634141893413404744) (lf 5973286981) (lf 5973286981)) (node (lf 8121016393) (lf 6051198665889813790732) (lf 8121016393) (lf 8121016393))) (node (node (lf 7600842271574581133446) (lf 123154631229492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 9150539918246993887276) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418129) (lf 9150621006130030886998) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007267) (lf 828750302298767380) (lf 2007267) (lf 2007267))) (node (node (lf 10134659209) (lf 774704900767809564) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184567) (lf 1117012562409111604) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 1103489670777962516) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 9371909845535072895004) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 1080973869248479290) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 1103512761998884906) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391797)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 123705863954589) (lf 1008900880973791272) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853765) (lf 1026943867054456890) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 1103503967784779846) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155211) (lf 85770966990876) (lf 1155211) (lf 1155211)) (node (lf 3288670247) (lf 1080981565829988392) (lf 3288670247) (lf 3288670247)) (node (lf 120410282221763) (lf 8486529204579442917448) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973761226) (lf 828747003226963980) (lf 15973761226) (lf 15973761226))) (node (node (lf 1543675923) (lf 123154631229498) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 119852807700532) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 9372026978707803340900) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 765694405930991638) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590957989897410068490) (lf 900805692213329948) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 1008906378532044854) (lf 69823350956091) (lf 69823350956091)) (node (lf 999920078253867210) (lf 1103473178505953306) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178773) (lf 891803991053746214) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 131948911951912) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 9371846814931498893376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134155788124324) (lf 6272568599774962565128) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 7526974222789667537028) (lf 116557561364520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 94561892728876) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960038027460) (lf 8043744303011894837332) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 765688908372852748) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836931262867980292) (lf 1117002667811340360) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387137825643986964) (lf 1116998268757737524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002017000365523092) (lf 134699301863432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708437688) (lf 720660608680460314) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1946378253) (lf 1008892084880883740) (lf 1946378253) (lf 1946378253)) (node (lf 1144019871287656622) (lf 8265096208204882935862) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1826911) (lf 134700912541728) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 891809488611885104) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 136347495383080) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964805) (lf 8486511185782886891584) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720846502) (lf 855758701360300040) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302673) (lf 94567328596012) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 1080958476085575724) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 9150621005030519259220) (lf 13893198023) (lf 13893198023)) (node (lf 7584210993) (lf 5682272796012252938260) (lf 7584210993) (lf 7584210993))) (node (node (lf 10671546515) (lf 1026943869671735392) (lf 10671546515) (lf 10671546515)) (node (lf 100617327796375) (lf 1144030862041055284) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 134699570298892) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204243140798) (lf 765699902952259616) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 990879889489035404) (lf 8855337961075482624028) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115221553312) (lf 954868679756480570) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025162959) (lf 134702523793446) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162411) (lf 122058139484248) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1368199) (lf 3539315) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 1117002666804314152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 7896161336625625464904) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584129097) (lf 828743704692031500) (lf 7584129097) (lf 7584129097))) (node (node (lf 3288473613) (lf 136347495333899) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 9150593961442522431532) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 8412724223781565628506) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 828753600833699860) (lf 2023635) (lf 2023635))) (node (node (lf 12416376969) (lf 954848888546983964) (lf 12416376969) (lf 12416376969)) (node (lf 4228341787) (lf 1080987063388209204) (lf 4228341787) (lf 4228341787)) (node (lf 12691900403601495457864) (lf 134700107235348) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3227913) (lf 792723700276658212) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 8486511165991677591580) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 963886874261880890) (lf 55530505183301) (lf 55530505183301)) (node (lf 9371950412022486253726) (lf 134701986283568) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522871)))) (node (node (node (node (lf 548883) (lf 3391821) (lf 548883) (lf 548883)) (node (lf 10805813393) (lf 1144008871808172072) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182341) (lf 1144037459110920250) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892579) (lf 134706147213392) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 85765799510027) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 1035951066443415592) (lf 2751766537) (lf 2751766537)) (node (lf 14698504387) (lf 8855473093253559795784) (lf 14698504387) (lf 14698504387)) (node (lf 130857051963562) (lf 693631314334793740) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403094675) (lf 131948912001035) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564880044) (lf 131948912001076) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1744981) (lf 1103463281693196296) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 999900282413105174) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 1008892084880834588) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705591) (lf 7379562420672666271798) (lf 69823216705591) (lf 69823216705591)) (node (lf 999919527894007962) (lf 1103489671180615706) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326229) (lf 855785095679164458) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 1026920777309929512) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 8486421113790339317824) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719))) (node (node (lf 253969) (lf 123151745089547) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 1008900880973856812) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960037978252) (lf 8855401042256591503444) (lf 120960037978252) (lf 120960037978252)) (node (lf 140203907735759) (lf 792710505600253964) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670547) (lf 1026937272333533268) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 1008916274136809524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775720983) (lf 1103464381473275916) (lf 52232775720983) (lf 52232775720983)) (node (lf 1999068) (lf 792718202181648410) (lf 1999068) (lf 1999068))) (node (node (lf 1946329101) (lf 1116978477548388380) (lf 1946329101) (lf 1946329101)) (node (lf 1144019320927797406) (lf 9371909859828724056118) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701903) (lf 1103475378200330276) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277089) (lf 999895880608383024) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 1026926274868150312) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 8486529200181396406336) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 882780299661443080) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 9328607284) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 8265006130714777223212) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 8855419057754612645974) (lf 16040714439) (lf 16040714439)) (node (lf 16175186096) (lf 6125012668180596998164) (lf 16175186096) (lf 16175186096))) (node (node (lf 14429708439) (lf 1080989264223535204) (lf 14429708439) (lf 14429708439)) (node (lf 135801968320663) (lf 1035945568885194804) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1103466581033435156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 7453277327278972731424) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 7896161312436369653788) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1026926274868150330) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099727) (lf 134701315194918) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309867) (lf 891820483728162884) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 1026932871938015272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490503876) (lf 8855392028460266979400) (lf 13490503876) (lf 13490503876)) (node (lf 6778593321) (lf 7453151215494289850380) (lf 6778593321) (lf 6778593321))) (node (node (lf 5435957257) (lf 954863185889493046) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 9371972904725949218860) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 8486529217773582450784) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 81369766690836) (lf 1728691) (lf 1728691))) (node (node (lf 12416458889) (lf 1035913683047612444) (lf 12416458889) (lf 12416458889)) (node (lf 483381) (lf 1080989262411497524) (lf 483381) (lf 483381)) (node (lf 52232909840411) (lf 1103472078725873686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 855774094523088932) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 8855464061865049227292) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 1080980466318344250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 134703463465030) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 1138821) (lf 1138821)) (node (lf 123705863938193) (lf 109955995041832) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670170696942895236) (lf 1144039658134208570) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859747) (lf 5534653800828964536328) (lf 1859747) (lf 1859747))) (node (node (lf 95118293082253) (lf 3489988619) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994466657705893576714) (lf 1080989262411497512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 9372026963314640552008) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574767) (lf 7010483400919983849484) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 900825483422728199) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564863632) (lf 918839882200645684) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1531272257522516036) (lf 1103472077786349576) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114783959) (lf 82469278318614) (lf 17114783959) (lf 17114783959))) (node (node (lf 981870491076804746) (lf 1116978477548339228) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96114251522628260181950494) (lf 8855301946572114755638) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853149) (lf 1103473178908606496) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 891806190077001770) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 109955995090984) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 8265096213702441074752) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526599) (lf 828753600028393480) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385035) (lf 126453166161960) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 1116987273641361452) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 8486511196778003169364) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 101164465651724) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670533) (lf 1117009264881107028) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 1080976068271767604) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 1103473177566429196) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563640382) (lf 999900282681540634) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 86322065875085) (lf 8265006121918684200988) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 9371954895824997842998) (lf 106115691389105) (lf 106115691389105)) (node (lf 105784551419033653416149022) (lf 1103489671851704356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260709) (lf 909834889216999492) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 1144019866924613672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528713) (lf 9371981922920320254016) (lf 4899528713) (lf 4899528713)) (node (lf 6913040425) (lf 999873890375893000) (lf 6913040425) (lf 6913040425))) (node (node (lf 1695879) (lf 116553870114827) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 8265042159511796252716) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 9150593984532266614870) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 7305604288900155785236) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 1117019160485757030) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 1008926169741606964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 1103475377126588436) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 891800692518862880) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 9150539909450900865052) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1144019866924613690) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612319) (lf 1103489672254357546) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260721) (lf 1071965570347958342) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (node (lf 1035923583015338118) (lf 1026937269984591912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490503816) (lf 8855401035659521736776) (lf 13490503816) (lf 13490503816)) (node (lf 8120770601) (lf 8781316788803793485836) (lf 8120770601) (lf 8120770601))) (node (node (lf 9731940489) (lf 105562444922938) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446953) (lf 1035927976698888244) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933395) (lf 8855473106447699329120) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 7010456384819777716246) (lf 2007253) (lf 2007253))) (node (node (lf 101165137297544) (lf 774704901707366428) (lf 101165137297544) (lf 101165137297544)) (node (lf 532525) (lf 1117019159478976564) (lf 532525) (lf 532525)) (node (lf 122610379350219) (lf 1103486372377247766) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293453) (lf 855785095410728998) (lf 3293453) (lf 3293453))) (node (node (lf 35736342749213) (lf 9150620974244193681436) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571876035) (lf 1026938369496236090) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585320401054597152) (lf 134705074077790) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p38584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42143c15155821e05128a9c03308414546396836ca29f07a4073514d806a10828a5c23504c1443621c85528fa31f4415150b580d6014c04247898be20822064c78901911e7625d90b48f2b21943ca478780c60324031878710e21e748868144a2931b4427751478776080a8a2c08b216d450e07381030212073a8a0c8050ed544fe8698208a27b0f5c24547c38f86032289dc2d720dd204e4408812a273024c17180e6a26f018c064878310fe1dac03c800704c944d618880e6a267018c89950a38192428c0a3513380ee0024214513180de0b94073512f88ca13b2896c07d21720822892c1dd01124492895c5f109e544a61dd89b8a24f0ccc83d512582260ccc85b512381a60c72890c331076d447e01d809ca23b1dbc3e951198976018c1eb9118a237018c88cc4590855445e06487870ede01e284ec235058242723c6c78d0191445639d839ea227018c0a3511185060c5419883b90735443e1c58202a21b0cc413e510b8bee4002884c76f10391d6e031875aa20f1e0c064426584ca09c2882c063051200fc03a510386e60e6a880c76f0fb943fe031804108d601da87ec3bb060943ee2fb84f2a1f3074406780e10e761a941ce86cb21ef0ee418e507b80c642a442687cb04de0054003907aa153018c3b987a121511f0e3e182748fe721943f950818192420410450f5a14a1ea23ebc84d0fad1ffe43887fea1e708dc163480f8fee203a878c059057e43be11b825a8f0b1e14064508b86e60324845818aa003032427990010f0543b617486d4a1d7040c18a50e9a172080a84bc235212d439e1bb8c1aa1cb018c075809900ee438e3b7877aa1c3044c0a2429d86e60a7286fc5010b6215ea86ec5b119f9418e0379062a1b70b9c1d950d989f6147a86bc08b0539435635986d4a1a742943da47d590ca1f52868c8230fee1e023bfc7d7109a1dfa867c10305820c52856c08f02060b0485647618ec2208a3afc84d0ebd4336172827ca197089c30547658eca20aa831c2e520c540c681885fca193086c30550c7911220fe441883ea18b42943e9487790f221da3c5c78b0191209e4418826a1871c342da8740a18307c41db5069820241a23c8c79111021db285fc4d90bd5422611a825a92ff0ddc4bf47d1819242243e847cf90fe1f3a85ec2330c7a09da85dc8710f8d42e63da876f90e21dba85bc0650192428c0a650b581fa03223edc7d10fb60c0a3bcc8810ef142ce8368302a15b016405650a18116019c11990ad053e1f1484fc8810fa11f0e85087c68ec7019c856476181921d8c3c647578f861f2c3ab87610ed6203484f48098f0e03223adc0c90f061e1c3ab875b0ed6202484fd09f00f142c64388808a15f1f2c426880ca15b08cc13850ab87ae14ec21750a980ea00140a247db91021f6a853d0a301911d763ae80c8a14b21c43ce50a38f3a428643887868ebb1d743c447e18ec21f8284fc0090855427602c825aa0d3023c0e090688f3321fc3cc509b80ca00fc079909980ea41ae064906b0ed5425e178806f067e09f284ac8650f551e7e1278cd88ebb1d743cf8144a0ef41dc3e1509383b60512848c87f0f85423e1b283ce8f4f22043d3480590fe2012846c0c921171e9c844c8810f09421e1e183b2a10b1d5c841c7b10409420683587b0833b02440ce507f819e0c5283ec79f10ca1f2283dc14500ea41e63cc907790fe1daa83ac7b320e722043c850718ec21f2a132c7cb01921d843c5425d84ba008c13241a181220682837c23304dd068608e81a0a0db03243ec906b90fe1e0a834c0570159419e06780d1076d419603782f120c708d413e5061804a00d412d505f812206821d8c4d50bdd0ebe1d880e1075d4176358874ca0b71c9c1b28159064e0d723f7c6ff080e169c29447678ece1fba11fc23f04821be282cc52120af20ac39587658eca21ea442d04d0ed31da4442505582b20d7a829c7030e811f9e44187e68ed31da4439872a86cf1c6c37d83670e5d4146381872aa09f406401b504d8e1e1d023f5c8870fd5412e2fd88271106214a824c13b0391411e37f85030b5204ec2955045910a221c3f2504389f61482820c59d0e6d40fe38c872c90db21b4371482990f220a281ec7150e9940ee09186f8907b2094443883ca073042418a472d8df61cb2417c887105d40de189830b01cd40d617682aaa06717ec818c87710f22152314c6fd0c5140be3878393066940b627c851ea0570084019841aa053151c29f81268aab0f842aa5027984219a45265025a04a397422b8e5aa04b11b422d8e58a0471f0c43f87d8a04313540fb85470bcd407e03884430e461102000c009000a000425e84550a7210a40a3901d9016406e432879e81bf036406f8036a03308e411d86f8a02f01c42678440a02b1b5436e82e920271364073501183da179a398c7170e61403e25d84f0a01b00cc0a0484590fe2112399c6fb0e65402e37d87150e5d4026070822aa00f01ac0838084a00b13b4801c805200321fc40c45e985d21b222aac095099e12622a7c5550dde153a2f2c5e901c617927ffc6e91ffb16ac39b4ffb847a0aaa42dc88310b53fe62d187369fef19247f54ff58e7e3fce4398ff1910e2212660c125033532de65b8cc10aba337265bc5610ace32da7f7c7090e553fb62838509006d3fae11e82eb05093fa62d885010af13f9e27184e9194d) (ReplayFast.packedGroup 6 0x982912c779100d3ade07b80eb01ea3ada911c3d708be4886215921fa28201e2660c4d503ce14fc6608589043e179a438c0650a7621c480e814ca43b010c03280ed243221b490dc7990eed48660d88098a42f0b4c1dd839aa42b1bf41305213808203d414c846b00f1484630b868ea41f16940e7520d8082114c215920ba28201da904c5990b46066c01080aea40f013c057520583de04740cc4cc18b123302901c6cd0c6a1a82900c71f0e9947fe04c919f040947f60f08333028947ee28585990b8e163a8fcc11703ce06e40cc518b87b2151c8c5512f85ae08cc89751f781e2011c251809ca3eb0abc11887daa3e71dac03c50fb85ae08cc1b9833321f5438630f90e0a3e300cc08c811b089247be31f86450df147b62d391eb8dfe1cda8f4c08f0399479e144913aa3cb16a439b51e387ca0f8c37c508b81160b6484547d181160b641b987d0a3c3117c31c807b23bf41dc138506f866641bc83e826ea3bb0f7c20d50fba1f60a8a8edc6b70e954766173810907860c528ebc5b104094756117910520ee09ba8e9c4d50891474625f8858a39f01b40fa80e6a39b0efc18a51cb8076119425180772393438c04d51c7904613ca8e2c6c10e95470e1df83aca1071e6484151c18c2218a28dfc6ab0d2545be16b82330116019c40490bb22dd46f61748314a29f01b48a751bb85b620228dcc4c110b146de1b981dd031546d60fc9012a3671b248d8c6170d2946be28187eea35b17e427651ab87a610a28d4c6ad01cd469e35087f70f99469608a8162a347018420d51a18c62110a8cfc7790f6546761388019085545e626c9178a3370d541a686f8a3330b4431b91978d9e1a82809c2f5202546563088694a3271e4c3bd5191a0fa09d28c7c46f0bf201f48c6d0b90409462e26a8440a2f31d248bc51898f3a0632097c7930ef204ba8c3c4a3013504be0978383013146162fc8204a307051c83e8276a30311bc03e517f8df61cda869c5f50a6e08148698146a2fb14ec0a6517b90b2420a8bcc2f50d9145de28e8130a2eb068c0a050f9855a43e28b9c14721ea06328b8c3d9089145be1378331075945b6299916b8c6211228b4c76f00f1459e26b83d90885444607a846f222143ee87d87d2a2cb0f4c21551638e3e1d2a8b0c4d701cd1f6e16787db053d457e40c84eca2bb1d2417a83b4a2ab0ee41d651078132441c3bd47678ede01f2371c7670dc544f61ec841ea25f02643bf829ea24b071439b43df87be0f7437c511f83be216288dc075222741e484951118da2130427751078ede01d23d5c1ab0f55440e42b85faa1fb13ec1f6851ea1f742ec89d50f9834602b23d5c1110f550d8689d87c92036424a1acc3590de20d82857d0af08551e1e0378786a1cb01bc88850bd899a43e2855c0632205099603382648f87019c3e1500d80be40323abc0690ead426e0ea909a8f570b643d547cb80ce1f2a14ec08b0539428607b912e910f12fc87d488385a643f2440c08d227921fe16e912490f301a485e4871898a42aa437c08721c921b60ea915490d707548894869897a446a433c087223d219616b90a080f3018c03c407580c601d203dc06300f501de031807680fb018c03e418b8112062a137c06704dd0276043809c853f022c14f418d811206320c7c089031d10ae034842a8133021c04c4487811a121a214c069085110be034842e885b01a4216427380ce09ca13bc06704ed09c6033827084eb019c13a414d80ca05320a3c065028d05260328148829701940a5414580ca0512242c08d0909122604684888137021c04d42a381160a8a245c08d09150a8604582a090c321e4436483190f220c23f6c8790fd9205e441881690bb21c442e483790e220da3c9c8710f25216643f91068eab21fc3aa481190fe21823fcc87f10211fa63fc87e890af216442b484390b2210a415c85910551d6644387588fef1fdc434484f8fee213a41dc7f71075208e3fb882290071fdc401484d909a219a42fc84d10bd1f0642687c090972194425483990ca20e23dbc8650f6d006e440801a8ffb22043fe47bd91021ef2371c86f0dc51d6643586e280371d6400d47558eaa006a874c0f300c643a28adc37303ba0b641cd513b80ce44ea849c11300ca424a896c1d32259433603790cca06b024c81a47318df61cc224cc095093102c604780b08c571bf43154ff780de3fda13ec06f04f90a160378284850301bc140427f80de09fa141c06f05050aae04982aa9ff7024c7fd452b8dfe14aa221c0710885058e0368162815f023c05740ad811e02b2059c08f016518be37e862e8c5b1bf431645318dfe14c2296c6ff0a5914a637f85288a5f1bfc297408580d60212397c6fb0e5d33060488cc0833702440cd4199812206620cfc091033d11160388444888f01c4223444180e211028acc7170e59405e1f09016a00f014c8034feb80de3faa874d0e900e9455e156825aa25b022408881a50315440e2fc846f2259438630e8036a10b0b4c07c83bb06011eae04581dd06e61eac0c55069855a41a2837c1dd00ce0ccc870444980e211223f8d0a50fe11eae3d582a28fab17ac2f6850b0b291eae3ea87aa902b42a43fac84d0fe91f1e16e806703ba440c3e3906e8f970b740ee837320de0e7c3e3c7c710e21fc23d2c7f710291e7643f87a48ebf006c3af87ca8f0703e4046879d0bf2)) (q (ReplayFast.packedGroup 6 0x5a4971905986ee23c2486c02d01aa058c9738169121a4b8c48e490d9dba226401680d525ce05940948163208e241c47a808f01221c240e5859f0b4a243448784fb0ace4162973cedd1132023c04881c7043223fe47f837d11ad3a560d881a51d294b9635586d8a5c71c643974edd870a235a748cedd03623a42970c1a5034e39c2752c1ab1d494b7e175823d04fd4b7687f92dba0f2051296cc2e525a529ce02d80b087df29fc53983ef14c54b5e12182450df14b5604582cf0f154b4e11a827ea5a3019c1178754a59f04241e28314a59b18f421652cb82262c6a964c08d098a2162963c2dd03ca2022962c5f30b854b0e08182bd01614b060f88198a57f042495ec1eb01cd4aee08492b983da039a95bc2e305764ad611b82aaa56719cc3368c96a5631984333865b19214abe2188036a55b127c24e8e72a557482c21452a9a18e15ea953c4d70e954a960808e78a43f12f422c921f08594a8e01d92a1893e026a94fc4590859435e2bb84848eff0ac404c877f21ad4a763248284a5330b9c18a5293a21213ba8a8c33122a14a2e8718098a2a30f043789150a51303dc25d8b1aa2ef012c8bb528781260bb407350f585e209f23c8c4690a3a1e4403b50a78246417c2ec83aea147043c0898e628f231e440984c078246417a58dc06521452c560ed818b21ea051a57dc061006d2be639286f893430b3c11882af053d266e26586350855265e07280d304fe008c04249958da20c124c9c1ef023a058a211c4cf084526260ea90a7029522260f882ed075922161728318863f040c0584317863e034418b4861872e2212418c5ab0156073a31dc63b106228c43388b78906319ec3368a2a8c772e0c2feca2f0cea2dda29ec7150e3618ec29e837b06ee17f44188af92512265a418c37706f60dd4372898d105e2c9a2fec7150e3618ec29e837506f60ddc4d087190e2e1b9437785fd1646263457d85b5072e430c444888d104e20fc42b87370b5216ac2cf8b21163e301c59245fd86f20ddc1bd836b0bfa21844be45fd86d60dd41bd837713424a244cd8995131216d41cb90c3111a215c58a83cf079207f41088223252617f41db89930abe0bb4296852b131e169c4184b15861e2674332896893432cc494489a095f30dac113928690c308641e583cf05ce0edc06781f103ea07240e381790b56013c058453da53614f2418c2c7081e02ba29ec71b0e321c543728b1b0a7a0e041be898b161a2be41c98831162216d48618889111a209c41f88570e6e16a42d5859f16162c246038b0e906314f41be8381252e262a29ec7150c762c6c582853d162a2f5229ec385134e1c6c5c483230e322f4438b928b0e021b942da853d0e7a22244468827107e215c94c87368a7b1c645e885b50e021bb437286990d1e1cdc24185a90b3e2f3c5e984f90ab23fa442088310a7a218294cc5a90b56167c5e78bcd17a6301e27c85590a3e3fa424e85fa962b2c545824bdfa50a16d44128ff10e792c561c29297134d20be2d287368c771c5494c929b163604a438d87190dca18ec5868af9160a0e4c1c0898b02761cdc58585a5180e2c4231dc71525324a6c58d8b1502521c6c38c87010dca0e141be89a717122f4409d8323179e1cdc27c859f0b4a2f4c5ea85b1250a15644128ff1105e1d6439e853d8c7614f258dcbdf06fa2c6a94cd29925370dac399529986ee0dec1ba81290e361c6438a8afb131a2cc4591839702762c846038b27252f1694864529593560e045e7528589f215642904c0789f2301a58ac71b0e321c5438b928516294a4e2ac85b5218617f4948c85711194a161bb837b06ea04a45958b8116ae266c57f836b043204ec1cb83cb079e2d2417384f9076e07e45fa8b6d180f156486185211052222a5fac5a50c092c5638b8b15070a0df44d98bd906d64a1438b871918021c5461281290e02086409d83cb17ea0e2427c8521104a3fc46038740a50b1c5c9428b1518220e141be89b317b24a3e10c928d8b4a182a945c71b0e2a2c541c2837d13662f64944c21906d64a1e1e583cf05ce0edc0fa817c980f1c646008715184a1bbc2d785bb0b6a301c60885990b2247e43035285a50e308c2b3856117ea30048239284a50f1c64600855917ea4a1c09d9284a50f1bbc29585a9250b2c541c289b2a507168429452818e361cba93fc117033149f631483eb0a3d49ee3798628a4f31414294442387c2110a20cc419004a108a93bc3db083549d62d985fca4e7166c282852aa4e313e4937c8270a3d49b6282852ea4c7167438186110922163c931868ea4d705643938556a4d31c9c1ae5267881a14c2932c1090c0607b480a52638d3216bc39e52618de618ac314806107ba106a92fc5030a554976393815906b9496e2ae9058a4b31844347525790a617ea92ac72702b21542929c40d0c51494630a8036a49f0bb41d9524d90ea1caa925c59d24931bf439b52478c2a184c01b52458a0a163a89ac30922691ae635c80e6843f087c10780e6a48704ec2955241861e0f3291fc6e70d2148f618786dc9227184431548eb91d60ddc489523b861e1b6291cd0df246f210491ac8770e5515f627d857ca1830bb4860523380ce20348589071101200441385231811a131c42c522f811e0404073522d8042096a915c59d0b29467e101919f013148a602d80ae873f0dcc1cf522780ba) (q (ReplayFast.packedGroup 6 0x25d4128896886af194432683570e46058a629d367187e157462953678ab21584621536585ca09fa800c6d320014bf631e92fca6c706ec05753618376066a9afc6fd1ff11da63b4873ca6bb162c0cd535b83aa03e458d535984b618b299cc3311111467e0d8889d81da467a447c8ab111e04ac44e5333a6664ce29abc1b1034a3a5a9aac1e3268714ec0a35339a6724d0a9a9d27308354d461bf8302a69f0e04180534d80e2007401492151b814d260d89348a697022c119801aa69303b404d53478e4e0d8a9a2c5a924bd4d0e03580711cb211b472d4ea1808603b4750527b8b4e104c93d852ea68301c403787230ca5114622b8450a31b463403a533f856e02723b0c76109e14cf6383872aa6771d9428f533980e24caa99bc0f5051a0b4442c8b1b0ed6001403a53358ed601d2999c07100d6117c8125331846609923b1c2d70ec5475614491d4a65f0754104532d8d761d32995c47108e63f72994c80b2162406c404800f028d11462288e54a64f183c31551938de61bb42a9465585ba449a328c6550dda1942795c5a724bd3a860d891929d273a4c79581ab1d413a4e0d881a51d254c963cc8144a64712b439b53218e061cf24c4c33305ba262298fc0ab096d4c761eb8484a597076c965531b8b361cda8c9c09b232604c2910c019000e488298cc49b08412406020807707ee1ff43b648dd91ba0ddc4805225a44a026a98bd1050ed609b442c520d87a6483298ad10106054c4e3fe83f4a2071c5439647418e82440c44648a991520df444e531185760c52987c59f0e6d4c3614682891ed94c2e038806f2613183c32951338ee2202c22c9132a60f1a2c346864ca42f075c90b47578eae09c2982c6f30dee091a981c59f039d4c061e9844f08514bfe11792fd85be09c297dc5a90a514be62769169a2d2207297bc4d708854bd635e92f38c2e1932978c4a925df0f6c24c52ed819e03440b185d9076d4bae08881ab03194ba6390874ca5cf162482f52e18bb2417a93bc23f04f91dfe1b982b124ee062c00280150efd49de3d690950fae1df414e80070131488e2bb818ea22b079417091148eff0b3c3bf51df83b6044c0a651bf87d21be28d8c0cd01960f6c02f8036a2e7162c2aa515385ae09da886c1210a86058a82ec1e1029941660ed8113034a45ca79cc0ff01093b8e77186a09e470df458b4ee78d0e1be276ec1cb241e045c82f4edb843e2fd2755c0a309653a663588e8d8e3a1d2a745c7270df1257638d872c92431c9c2a846df8e420e943a7462583d64a1a28dc6df0a36189225ac491096924663078628921f18ac314806124ed241e30882a50d2123b62d98578918b0ffc2088036917f00848a948a7812a024c8d848a18eb222641b888a112121cbc45f88a712c2199446448bf918a25743348964914f19ec33088be91431d6444c80950126228438b88a711da2324338919512b523b604a80930cda19ec8ca88ba914f02540498965118a19d48ca89569143229c3ac889911da229c483867b06ee2282483c3710e5e4164453c759113224641b888a70cf61ccc48e48cfa3be01e23acc759120e233a484c09501261bb434a49038e3a417247ac2b71d55239e04a80910b3e164a472c02f04f91d661bc875891c31bcc31548cd8b5612ca44ac6a90dad21f67738edb034e39ba306c5991d310dc61b8836b1e723c8c43e860d0eb30ddc466460d8c1a1d64412c08f003e024c017826105911d6646b80d7005e09f41e283bf011e024437e8737104a071c4738758904b04a44128709121224542cf88e112422252470c72b10ea209c1bb88e120862392476c37711d9239e74688e706e63a2a46bc08f01260b1a44cc08f01260c3c163487d86e20dac79c88f51e46233c43e8edd113121f64848f21121e0924886812911ae0c8c19787e910fa240c453510d811e024c04881c7078a0b1a791c379120d245604780910b5204ec0e64909811e024479149078706235a481cfef0cfe15842b389030cd2242448389150a063ef6391910c9f2f168492f4ee3909a1e2a4aac6690cea2552745c08f01223a2c4734e99812a02442e585929d1b024c7468e99034e06ac7714e999d1a023c0498e6b034a3a62791c5a50442072a768c0950122166c7914ecf9d9e39840d38ed09e73416448e4f238a0a1652790c08f01260b2276bc02f04b53a2e74583331d9e3be40d88e809d17023c0488f211dae06c47454ed9a42a0b22746c08f012602447468f2303623b62774c2c701ae032c18e4e9f8986488a748c2c91253007c0178260924f025404991be921b19d433688c491cf023c04888d391a64b8477481ab1d3d234e7488f28912b0ddc473482b905621ec7f7437186e22434412c37b0eb30ddc44a457b8b6615ea290c03b00ee438c4334371921a00b406a816325ce24a41b88929005a03540b19047121a035c0478091075a086447c81c7039604a42cf85210c1b0ddc4694521812a024c192870906ee238447388e509f6159c29088250eb2183434a49218ace0ddc470437186e223de10c83ca86e33ef48238093012223e447b8f9706e23ce247cc08f0122169410d81ca91ef23e42b38921071623da47cc927071623e27dec09301223cf47cd83731f794b9e047809102da05a40e34929805a03540b1890d25ce08640b692e306ea24a2973c02d01aa058c0478091038e) (ReplayFast.packedGroup 6 0x3204637946298e331c4a34946498e332c4661856318e151a62ae856918f9519e2208650a8cb322c2ad8cdea8c732e42af8c78a8c31c0c3848705178d437e86f85b124ad517e26884d3284d198e33c866316fd2d465a88b690b622d725a8c5b50b662d42a2eca1d06fe2812a2dd45b0cf219ec50f545b945e19fc59d54598cf619a45be545789b24042a2ac0d30bcd47a604891e8a51302349445453842e073c07f817aa8a30b748ea544f81ca034c18c544d89b21d32a25c13120ea08127ccc5a91f3150ce09d9432a8931bbc39654478ca6193ca22c4d70881510e80c825a9f3b015c0564f99827614c27a6cf991e9a17dc7ce4cd58b663352a20c251049e283aa1fc7250c361be2a1ec251049e2852a1dc4e10bf550e62dd8cd8a86f093451954358e461be29acc24b152926361268a28930326044c64a0b84a2093c505498da6b226324c0c37d070a2602578c38315e12aee595837f157550ce10c81cea8631b94373864ca85f168c301542d8a7639f250bc24f142d50ae2da873ca4a318bc315841524a143b687686dca8531c8c21c854ca84f1c543a54981870626024c6c97d06fe26328dfc3e7237d509699386510db64e1483154238aba159c66c43e9806a00941f4535987020e1c55843e987d20f6c9ac542180b202baa0fc6990da926464c88381163d146e28d851ea83b1a6436b541b99f61564671541987e640b2a0bc7230c99225e2ae89e29127224c1c28377112d224e449837b11a950560b2854ea8271c7c37c53e98cfe199c54e498f86f6263a9f3d3e927cd33562da8cd4a75b504c9d652358e0648d2a09c37d06ee2f2aa08c37d17b70ddc5ed540f83e20eca92bc83f24ad4f5e1bb93d6a81b086c76e540ba8162c62593cb1106ea2c9aa05c375165d50261bb8bf8a80f0ddc5ee540586fa500e1bb8bd2981b0ddc6065401961e0dd459253ff86fa310262cc37d18b14ff6191832ea7f705642a753f98b5645fa9fbc70f07261cfa9fac20b01cd195e38e8656a7d70fa49f54245848a08dc31552378e06159c91b88eca7e7143c01b53f1881224629f7c1ef023a066a9f6c3eb12314fae1ed8628a7d30e141be89c2a7cf267c1c08b2e9f57183c7d553e5870a27da9f1c05305951c2e385869b0e7927ee1c289fa9f571c5c3264f539f4e3d4c2fb8faaa7c308441e54caf8b6616d46574c6f8ac215ac63748ed89f623b29efc50f0df120f627d857d107a147a9eec35102f14f6e0308260a4b713e492d53d9804a09829ebc37d17b94f562b38522a7a746940c053d1861a0b2a585cb0b06ee0df45e74b0b96160dd459053cf871e300a92dc12b0e0e496a9e6c061096d4f2e12c862ca79328040958cd2935f0e144d753c78cf24caa9d7c9a7275d4f161bb8c04a7872c5c1bd899ca7831c543a753bf822e0502640c5650ace156464053bd83ce08aa9dbd3b70be617e46d849a786fa0e141bb89a693332c4c1bd8998a75f4ee49d753bb8ace15645ad53b987020dd44c553b79b5e17dc70c53b586ea286a9d9c36d1bf94ec62b2856716794ebe4c6837b16094eb658e8375160d4636079918ca5f303dc97c4edd8b4a3b723bfc2d30efd21863878860a3ff03b48ff50d383b2434a8f0c29123c1422e0ee908aa31f03dc8c747d183ba1f42855c0f721554dde07b9376a6d303cc9b4513381ee44ca4cac0fd13294b1e03392c6a75703cc1024bdf8e1a2f7a962c4bf2589487e07b921ea14f07e4853487183c621c21cfc2d9073d480e2659202a0df0b7483751f189ae47c29c9c1092725404e0479012a67f011499f534b80ce4d2a228c45f08a1488e0ef9222896b167425a4bf584362fd2966c4cb25994ace32d92b2a30f03c48c352bf85ce4afa58ac113162948262d29208a433010c90c51cb81e2472a14ec2d90539221e07d8886910703e444153a98986220243cc2db10f121be01d886ea6d712ec9b5498583e626129d3c1f326b94d260219348a63f16ac98f4885820e221294ec2f3253945760fc915c90db0194436486781d6219a973c1f325cd3ce60278f389ff70bac7fd53a58c7a1d5a9d1c377122d4e8626c939f85de039a9cec4e50bf54e6e1be837711f94e6611a827ca5d30e94974539785ca0a0a9cac031004209829c9c3c504554e4611a8280a4434884139538f8dea194a9c6c0f50ead4e2e37b835ea113014c84451a5a34a060a3abd2210ead4e2626c81f90e9217aa8a9c23322a54d5e38f850b0bb2153294ac05d028126f694a837506f626f2797c66d0cc23062752d3571d4a3cba689c5a10a551c4638887070e1a344a9bec1090c1119be337937ca70f19bc33186791a114e16392860f0c994cae99586610cf629aa995ca6f0cca3262812d32b20494e0e083831c939b2ce4639812b13994cae22f932aa7031c9c2a3835ea6ff4df4649867b14d14df633e867915414dee1f983f114c14de632c866f0cda3262958cc932562323a883c03b220d0ec629f83b0a5cf0494973501380d603fc809537788de17e42795375a0fa052a903c0ff240d097e11b825ea6e714142c8527f83e649fa9b8c61b006d4dbe5bc936d86ee30729b5c3d5093a1212883c0eb220d4b860f88341023a058c860905f0a164b8438f854ca6d3076c8419092a6cf0134231862307ed2616268858b0bd5259e4b3936712fa093c4c25367849609344cc496792ce)))) (q (q (ReplayFast.packedGroup 6 0x1da538cc9b0cd229c25e7c1d516352d8e5b18e3b261a3d9a590cb2106ee2f3aa03cb4506ee2fc29fac35f27af048437c53c781a2033c1d953b59f960d6a724ce4900b61b7408180b1266f16ac924530b8e4e4f7a954c6950d5e0aaa56ecadf0ace2b728fdc6110d2a43bc3154fcb864e3f2a570cae115de1594573505583ee0602565c377159541161b68eb382a205ea5b1ceb316c53fd6a6886909f970ca401b4fa785e609fa724ce491f4b0b0436e4edb8e063fd23b4c7030ed132be033933697432f741cb8ba08bff13842ff4b6d995e2db2760c41b0c2618aa724c05b01563922759c293050e38fa724c6fd0c56184c8f2841a99870644099820b038d32ee393850f06521be209bc5a91fda00dc09b852a987330e41ba837d143530e6a638a1c843f087ca68861117f618aa614cbe906ee2cf20e6c1cf039a082c82f4bfba56e1b725e9c15502f52ecea048b4c972b1c9c82a4a5f94be2fea466c0ab11992e066618bb2843f184410f862a96db32c42dd8cba96c73dec9868e4896570cac1ef4aff95fe0df41ba8b1895ff501c5974a6187260e3c5ca4a5f86ee2d3a2abc7ed1115087e9eb9159043d13ee08c811b0df1087e9eb821f29a20a9c15286110dfa1b2413f80e3249e13ec194871b17a61be227dc21f0266534415286c909ae13649eb8611043e1bf4a2484fb0e32155c08f86f889f7534415286c909ae13649eb86110c52087c01982bf04b21a2c34c8a55185216a42d285ab08361cb437884fb14be061409381c702d611fa52fc37706fa2e0452f44fb8e5a1bc4a678b2b0e6611fc0b78127030a30e427d866514c113ee57f8b4916c613ec5b64c3996022dbc5a584fb16c930a68bf93d697a704841b14b8997b619eca634b8197a64aa45e84a619432288c51384fb145122a60f685ec8fcb085c9fa466383d60eca10fd4d1256e096415380930cc6087c01b806b00de4c2c38b872506da22a439ed4c51ef60a44724421f8c22534404982a50d164adc15f86630d7a18a412486990dfa0f74530864724ee0f7c19d872f0c221a64a688093054a1a2c12492b7057e198c35e86290dfa00ac1ff840307ba2984323927707be0d3c19d8321080a0f645c0821f0e6e167c39e85530bc91cf62ab8c6f1f9e3f347e28fa91e2a14ec369845718fd087e12485a5043e483c0e58129065e0ddc3f28ff117123b7452a85af185247ec39e4c299852294239ed3210e7a1c346024c29985619ec6144b8983e618225c0d45b29822d047d38fa5093e3aca530c40507ba100c1ff83d90056194c38087170e4a1c8c1b693b514c2169410f81cf1872163c09485af171241145c04c398b4a00ac10f81cb1dba07cc61c4a6198de3f147c48fa91d823f2c7e68457051e127c5304c3980563b6a5c0c3ff276a0ddc5f58c2b0cf230a259fd05f038d198ea6882bf04b21a2c15382a50c221b2406984d901be135c31483ff08060f74202808514aa198c4ae9025265629b464b86691939198e37e832b0cc61be252ac59f0b1d198e071940d0a7a198c1be940714aa4f1c61c4a5f94be3182331cb81167e198c9954b81970e2e043348a32a9a3184437e869509a618a41ed8ffd261e1262822d0450e79297e52f866518bd2cae5968a1d0cca2caaa67cb81146619945c24c4b823e154a61ccc61187230b462094771895533611987d0967f2d945b78b3b16962cfca3bc5b328ed340654d826b1a01532637e882ea8230ecc1ac4edd843e039c04f8edc99d3144c2c847058e0a33a29ebd3b528224f5c33d94c8a8170ddc61353b5a99a502c33d93b51439533658b83751659532e1bb8a4ea9930df4a63c3771479531614782991c7d530e2e6860897130ddc197832306fa2e2227dc39309f553065978b8305fe28c2a5fc7cf0f6152f604f830d058d52ee00e802b00d601c4210847ca9730b8c18c4a138cea284aa5bc21b0c0952d6391864ea9671c0c3838ceca963196c3368b7ca95f0adc88354ad8da21d82a55c0d1019e0ed2a54c6030c16174c10f54a787b21112a52c65d1a21528e33986750cda29b2a50c2e70769527e409881aa93b0e0c50952a98e1a16ec28092a90e79526e06985eea93315846595497a06e0f3aa4ac6d32165524e39186f926e318649b85239880e12ba629cc53188948d6861923511152b8e2b0856715c5431e2b0923889f716cc27d90c72099524686884eca91f196c33a8a96a86f1ac436a4ac18192212c2df498d84a2263250bca17070650da50bca171581335e2d985b519ad52363c2881326d5522e1be8c5ca91313442f3516180e24582a43d1e3089117ae2a8855309aa17aaa42c2f324ed520e314948180c2096a7facff50e5548e63839238a8ff039417792010bce1d42a3ec50d2825495e92b8578a8f7143437c5479a0e6201aa3bc3ed09c2159482590d8908303b43bc92189053210441490d886d70dac80554758b6a1c2aa39c8c50c5151c63079462a7631c8c9d8546fa82e51b6179827ca8d710e423f54698d6640daa32c60f0c59518e21c9416a76310e43295033a0661caa9a3c159268d4cee011803508352be60ac8c6e8af71bf43078af889f713ec2bd4cc3977a15945d34c81a6761caa599cb33167a2dc42b28b4c966732049d8856b1665320659b85691689295652a8669189d2ebe5d7856917492aee3348aba98e313442f64c6f98e2) (ReplayFast.packedGroup 6 0x53baad3cacd155e093c504559f8a0649527cbcf970b423dae02f85289e4f185c7b54e8fab3e3c9c74755a58a0614a2ad1c6a92421568639a81c8ab3f06c4747559d85ba09d2acdc6392ad12f6662f8bd9072e2e7287ac23506a243d29d2c4cb2749566629c950cab2f03ac03c53cf83ae03ec3c64eeda9fa1d3a298c5a70a613bae62393cf19d93b867708d8b036234e2770c1ab034a34ea74ece9d1ce93b7e73d8ee1034e3bb274eceeb034e3b7a747ce9d034a3a3a793c1ab1e4d34465618d1115422aac32c8aa6942b2a84518825114292bf6125824d16f12b0eacb9599153e198454e4aad955a2bf41258ac2955b093c1268aacab33196c3368aa4ab2f19a433a867b1a0d510e02994429a23344468686651a11344632f86711a21565633b8d0c91cb2394073557d807e55f2ac9c29900f9564601f8076ab1f0a0c13f8347047d563601d8098ab170d941b855898226051aac3c11303194b5e96b82aaab0b13442c592eeab07134497755818aea066a880d101060155fe16990809dff075c77f557d852601d2abdc7b7041155e629c856caaef00ec03b551baa360822567c377159d55d60f98198aae71f84441506d85aa41b44ca50fb9ce239847318e6921f639aa595c03500662caa89fc1d5227e0512ab8c2cf06094616401878093a7014c31482609393274c4e585b3139127be07d918493474e540b14973934625cc13589eeaadf08f4175827caadb33dc66285671a1155ae26783e1089155a6919842b2acf004c00c8264a35b11548d65565899a1a9aab1c06500ce0cdaab0c2f30505557e2e48602aabb05640c0531581ea4c5403c4765a05a1d9499e46b18d621932aadc061229a098a30cc6191f962e52aacc4bb09dd48d62b092348c33186421e8652aaaf1c7c3a585d92aab134424c48478b7e06343d38846aaa7185c32755519fda14a2aa7c6ad0d21553610883a3078d552e24b858eaa93018475c55158aba5452aa3c5771e654e36168938caa8b079c0cc50f9a36e43e414e514981fa4522843c1eb210d550e0df819aa22f018c88b55418e6a1642a9fc03d0222069407994ed831a53b403b553d83c614dca6c553b89924c02a9cc4bd0a724c02a9bc3e10d22185c224553589860f5c21455338222074c0c655318bea07649d5552f823a4e9a3c8c03d0f2154b60ed8146a2fb078c8be552b87a6113ca94c51d07e9549e9a4921b10d954963088690aa471aac34853738b364dcaa90c0f500f147ce14491f2aa3f1dc403b4325864a0cd2a8ec0f30406546e85c8076aa3301c4035847ea5a301bc03686f50dda0d7a8f9c03f25a247caa8bc53b255554568289271a4e221d2a89c76f00ed54462068918aa1f19247d35133897a44ca4cac2d513290e7e0ee839ea48716a492152398b4e48e2809c1f920254cfe077933ea43303b490c41958b3e065293cc59b24f1439617290e4a62f019c98b50bd85c242f24c4c06713111d76032875ca653019499450af8c7a42bc97e550d83aa5362a85c465008201da3e4c7c90ee201d40038270a55744cc22c901b10d6005c00292aaa5970224965550980a6413aa83c30d060e039aa82c71d0d8e1d32a81c05f0835540611494fc8d731adc35c54ff85d24aeaa7ec3a9074e039aa7dc229079953e62d9904ca7a3027c9e854f7a5320c62107c6030c16083c80a54f59f964c2aa79c15106bd505e21f86b3282d53c637786f1024d53be07f80b08c27184c20286288eff03bc3bf4ec19d8218baa76c7a70ed953ae32386f8a9d307e41d94ba38e4a194a5c0cba317012e863928fed17413fd62d492489e7b185412b862a974f183c4878ba698c7079c82f4bc98c7229aa1f4cbc918c5087e79e83e9122618447fa821f29cf4adc36c54e18c2a18aaa3dc68b0da94f7e393947a8e23096448947058e221c12414c82911d93e5635792990db13e4e1ba8aae9edf07cc0e34f6b8d521a427b4c72327bd23d67c988f51ed13ae604a94e09d4f3a9c7ca8eb905663dba753cea7055e0adc7574ea79d4e0ac47b554e59f963a2a5e8c37717a1538e06580d70629531632894b5202d33a633f8667155106560ca8ce89d17142c7455467a96a519a3eac7d50b254da607294e4a5330b8c1748690a3f7184499386a9256e1a4279ecf3d249141fe308862b29c647ea7adc0e120fd3cf62d585a9298a244a78ad3c7253139367ad8e4d1f9e3f3479e8f150bee4da2a72c0d306290fa637e91e507d1461e023918687d31bf439b821907d1520e37a823929050fa691e83e8a98b184448794c49c9307c482f43e98b56244c1f4813904b600d430a841b0c510fa62cf85ab122639240e3922d20be07c41e692b707d148b6018922ca9c7018431454e187b600da565c3831595537e5b38377181553760a394db801e2162a6cc10f028d0fa630886910d2a1ab41f48498a9af03cc10154d5a47a096aa69c3e709312ebe3088ff497472ebc2b58ba2a937033ca4d54d182b22e5493494cf85e209fa638cc710b29530626a84429f4b1bf49874191832207240f481269c93530402c8fa51c92096c30a8628a98f14ec9654bc998560e2c5e454c58c22496434a823725513e967d294c19c9218baa24c50f024d064e0c98590974f1aa492c4ba397462e942b38ba6a81b1c945d0cfcb0df129865308ba097170e3c5c55409982a16d4602530d807a)) (q (ReplayFast.packedGroup 6 0xa5c1458e3c926b0a3c71b490f87020dd44d4490d82261dec3bb877d214a1e743db9093221e062a47fc0550109236e48784189193129c2bf95829133226447f889906ea0ddc46d489991322324ae9890c926724cc2ae8567128524ce499856112691ac637986ef0d613a967528edea4cf1034ad249578b42499a486c90d117619ec4ab490d921a23227b2d3ed20591f5606c80d5012a02443ea4f2585b21d72772c08f005a007c048814102e6072a74ec6f10dea193274dcee51d3606ac7924e9385220a6414b8f649193574c46449099d263a72464c90911912596378938e92c3399c3118e7292132424396495b8bda16642ca48c992b6024c464865f0ce225847938964abbb02540498694abb7069c10255d9a16210aaadec71d0c2e56f2aebc03500660caaabac0330a2248acaba858eaba7024c04a9194a797105c9e555d18bb2458a667c6fd199d52de1058d872a1a36ba611c46b08e2117c7038c231c151236246868ea8d3154426a8552a8a7024c04782c70eb1226644c8758a88352c45ba866116ed4f160178093003e023c76c8758a3d31bec37f91e916854d6621a8552a6830f048ae526581ee03d46f64273845e0a2413952259992093c54251e9a7762d4a8a1ca2916d6093455b5141a8824d6457650c98b8e39223cfc79f1511333e160825c997337142fc8d9c991303cc03b4c798dfa014c130823704ba3ce480382c698e71bf437f8cbd14fa093c5a24c59a28254d2611c061118d2f0e1178b3d85a209c2547c7792691258e9db89631b5927fe40287fa92c717d42fc8e1492bf12a421049598a8e55aa4aac0f12a6a127c912494f83c253624a3c0f72a15251624d88be927f1bec37f8c79167a04ac4e849398bc2476a497c6d521da22ac37286e9202a039c26b854c91cb015489e48c78dfa1bfc89e48b58dca1ba40f681e90aa122ce39a860a91631b9437481570aa207b40bd48ab8dca1ba403680710aa5146636a84d708fd0cde39a8518841f53fc36a420b8e6a1bf437d820b066e22ac4588a25152222cc545812b0ace19b44b88a89041e2a3a455c6330df64f145ad420fab9e083a319c7350dfa159c33d867519b233844a389450a331b74932860a866f1bec37f95d11971082e4558337041615a42b3863311561bf437d88af116a04ac31d8a2b0a32196c51648b58dfa25d4336865b12f214644bb48af943e04ac4b646338e6a4324094873523d21bf445a8a67152a18cca47420b866e22ac09486fd0df628c44648aa1118e04ac4bd88af1a222a9c32e8a6f0416239437286e901a610d480a854c91cb1bec46388c921da24dc36e48af8df622ac518812b12f6231c46481290dfa18cc53785650cde2a6c555821b115d18ce09487350dce1b9437484390aa61534326865302ae18ca19bc3371156197c33a86770ce224bc09486e50df61ba447290ed0daa1b7428c896116fe257c09589ff041624dc21a84d90a9924de39a91428a331b54373934128d61acc041851891cb1bf437386e50df61ba44b18d11087251ac2a9854d0c9a194c041815902ae136417988e484171b943748157041624e42a8493196fe0ddc61145198dce1b9437484390aa61934329815902ae1462497c1290df624bc59e89311932327409589d1115e43b436a86b30fc922be39a86fb039e3ce40c1817b02b2055c1b686d528d21b72371c6b50dad146635a88e4866f22ac39a86fd0df60cdc2b4856516f233ec09590c913f10cde455851902521cd437e86e70dca1bec37488af16f22564649895b025627e449f85530a9a050c0fb8159066e1934329863389b20bcc49b86330fca073a319c0ff08fd0cde37d86fd16f22f0c1918d111a12571413587131ba60cdc31986e2927f1bec37e87350dca1ba421c8d111a12432467d893f0aa24954ae28bc304d6373c6ec816d0bea17cc7a5493f8df61bf44ad895916f2151c49c821918b124e639a94532b4207cc80a48af915604a439a86fd0dfe159c334867b115e24e42a3893f1912273410d81cf1e7205ea49fc0710cd21bf437d86ff087255b468889552b9e174480a49398e6a1bf437d86ff127210e4301956c92731cd437e86ff191252dc4e648af8e6a1bf437f88af191243244e648af8dd21b942a688af0aa524de036815911c922be0fb806d0e6a1bf423f816b0c1633e44a78083202922ae37e86e70dca1bec37f86e9115622bc49c8cc9126e19a433f867b198a31ccae995d7198d22be37386e50df61bfc374865f0cea19dc3388ccf127e250463c95d919a522ae37e86e70dca1bec37f86e9115629fc4578a850cda19cc32d8a8314c62a04aecc4392baf154c326854d03ee136435a80e70dba5756083847eaba71bf437f8c7308723312ae8c6fd0dfe32cc33a8a7aab9f1cd4ae6c2250c1554ae025952aab971bfc4f18b53025632c2707c5390a6e383a836c0fd20d957263928362ab8f1aac36a55c5aac24e5c36b55c38c2e1aec34851e58dfe4792ae0c2f124ed56fe27d8036ab7b1aec32654f5a9ea00daa7fc4d929fd56ee38f85e30e9d56e626c84d1242156de38e86bb0c9d56d628594d2864b09ac19255b38dfa4492ad8c0f505321b4cab855af8bee081aad6c06301ea0b3c0645227846a489a880d57d05264402ad5c72702b2154a98dc6ff263556a62d99320a897043c0ea944aaaa316a4aa854ef809e) (q (ReplayFast.packedGroup 6 0x3cc6d654698df636240a7817300361cd437e86ff2226182c14b862314fe2a842b38a94a2270c3c37d8d8906da0cc40a78117022a006c6cd8c231b0e444cac851d79b2e446c6c04d89829e045400d830f06221bf49ca8dbb007e3624013802d226a475c9d9c0730301475e25c86cb026608ac6fe906f8be2339c6fd4d8981c6053c08a81171b261bf49ca8dbb003600c4184906f03f237fc00d8027005a0c24018814f022a1bf49ca8dbb022e364c83792bf1b4603cc6be81db021a00cc6c4876b0ee21e648eb9355028e069c6fb85331a8a112415e8f26a3af076c80d90950f6e051c8eb818ca0df35f437286eb06ba37cc13e8dcf051208bc8375225a0361dc48f9cc2300ed4116a8786d49c73135c36a4d89984656420a7c14f003601cc37e9395021a0c3c6e3803f11620cc40a8817f1b0e31cc0a2901b0ee2308c14b807a98e70cc406180b703c24754702833f1bad22c637d93b2829f006c0398027005a1b94374814f1162054ca349134829f006c1888309061e1b2c37e9395004e00b439a82ad029e17c430586032576135426884b918e605b467d8d5b1ada00fc6734cfb807a082c6738e0b0a723612673c0f708de13cc66fd10900ed31ce03986fd272a0434018817f02a2047413e8d931bf636ec6fb8df91b9e022407b846f07ae47ca0a7c0730df61bfc637844b029e1bf49ca86eb0dd231cc093816d196336ec45a8d6298e74ef40d181bb10de34d469e88b58322082a0a7c6fd272a1bec0a78191208a36ea275c14f032235dc29c8dc083231bec37f819109d615642b08b4c89d7064437d95e918e5064637e86fb032231cc2ae8cfb049e2a6a0c8c6fd0df61bfc2ac85612449053e37e820b23d2356c6b68d590bf21e7a00dc3110042006c042830f0dfa4e54013802d0dce1b9437d86ff06121b5427586b301ce053c0c88653116a11d421c836d1b7637d46fe8dcf0c460a2c53f8aa1151b157454541918daa053c3598027005a00c439a86e50dd61ba432490cd066e154c546835d02ea05dcaf281911c1e2efc7098d871ade38649db853b2b952efe4b186330a7214d46c44a8d8dca1ba42a98031219a009c01691b5067e4afc4b9cdfd12c618cc6be8df70a7637fa319c6fb0dfe32c4544863319bd22d637286eb0dd257241af81f102ea049a275c309006209fc18886d50dfa4e540868033004e00b437286eb0dd213ac4b98dc51b6a18e46e084d70892039c19b8dc702ae22d42a881f91aee36742f193471b7a03ec2fc8333227e38e45df4973861e0c24018827f09d60c44010801b151a374c36a8085004e00b437e86e50dd61bfc19b8477117e25cc1b1835f236a05d470786391af2375c6ae8ce70415383e6c18e0d1ad2383c1054dd38df60db46fb86391b9d2a36018827f0daa00cc013802d0dca1ba426b844901ce055c2a881f92bca07cc0ba8d7d1b9e37cc6c9822f051641ba275c309006209fc188802100361b5404286fd272a00cc013802d0dca1ba454684d708ea1124073833702ae1544af281751b7637d431184ea951b1bf49ca8dd31b820c24018827f0622008400d8085004e00b437286fb0dfe1ba419b84771b8e22fcab689730aa635dc29c8a8c9ba7009c0168337061200c413f83110042006c04286fd0df61bfc23b88bf12e6577c70694b71ba525ce0b3815102de05ac08e88311b26368c6e78dfb1bfa358c0d285f912e5577e27586e50df61bfc3748553151a339c6bc8d87296f0a2c5408a970ace2a9a673c6d5004e00b429d85391c32375c80a91b503e608bc1458e0520de366a546cce70cea2a32275c6fd0df61bfc54e956d0516375a00dcd2f0dfe1bf400d88bf0936577ca5b830f2bda054468c8331021a009c01686cb0daa53fc69984bf03c605143d1882309d617cc698401ba96e0c3caf681511a32019419886fd272a347c0868027005a00c41568d2b009a1b5431194ff1a66078c0a2879b0ef21ef48fb8d15057a348c0458231003609541e9828b1a5a543c69054b7abbe347418795ed06620c4408686cb296e045408b8d191a36076c0a287a3104657aaaf6c6fb06da349aaf5c1332bd603ec27a85f91a6157ae01980210dfa1bfc24d8421015e34ac2518d14a96f0c3c18886cb2bca345c68e80fb0e6a181c69988870bee207440f90a50f6e076410281a5296e364c08e817ca96f1bf49ca86fb06da0cc40a8886d1aee31cc09594b71b0e57a62ae8b70abcb009c01686eb0dd240540fb81f3024d578e86884ee9b57127c0d88daa915f22bc5314c238622112caef95e51846381c705845f11fe34baaf0d2df25b20b22611d5e12bca577c22587350dfa1bfc36a8d2f1c0e308c20c88c72bc5579623595e4abcf133484d55e5abbe57846974ed9806a009476c521ba436052aaf0d5df08960c4404280551c0e577c2338e12abbf118c22595df1e72578446384711a55231e02d88c6abc3115c2388d2cabbf1b5422587350dfa1bfcaf084192bbe578e259868b059157862368e08abbf1cd437e86ff0832018425983db083d569607b95912a1636faaa9c6a92aa54fb658d9329271f005c2144e3ba71e0a441458e3aa71f3d9c14b8e3ea21f4e5cab78f269dbf084c3044e938426181271ec1f30b02067271cc38f07262e3a4a1c123033124d64a18e93126a250c7498e3897170e4c5c54e37943a282c52b4943852a) (ReplayFast.packedGroup 6 0x308c01582490592006c37f8311061e0ab4259801d115e050402f892901d6148443795770ed627349608d47034e35046d34d479a82365a4e6c0eb010e018c7018dad139a075c0d38d990d164e9c70b8e1505c2133442c4d418dfa0a5c3118a5794ae0df451549298dfa352414b862314ae0e044ba401d82e60594494801d115f068c4378d4e803b1bfc0a0801d00be22ba494c6e50dd60d74ab78d7d1a8a37cc6e780eb06665142457c73503d64a1c1158d4f0c0603ac29084d1139912ce6b68c2300560924164801b06220c3c15684b28d6f14e410544b38126353c43781a3036206ac6d68d992582079c0cd93bd1bf60e5639a86e50dd61bec1b6816d06c6557c898414fa1221dac882402b98461adc07b802b072a0aec76c86fd1252053c18486cb115e35042598d492a161dd441184ef097212fc25e8d53269a4aea259c8af0daa00ac1ca86fd00c2098411a8d3f0d6e1cd437f82bb1db21084259802901ee24a40a783110612134c8a788bf257e0a4469b81d10caa351a6a0c6fd0dfe126c6a08d8d80c210826a0cd4100e63524020923f09023c9c96c92f71a7e352c11982d723c122be35b802b072a0aec76c807300361bfc1568d8d1b6e128c43781a3252a359c24088ae9b6f03dc2904d8d81ee1bf437f80611b95353607585208d6f308c0158d4f0d6e0e524e6ce110942381a35bc03b05760ab479392d91baa378c11982d705220a7c88e9596872b37140158d3d0076308c075830f00ee1dd441182ad10de068c290849b029e1bf437f83110d96127c2518dc31b7e0f6c1ca84211b82017c25e8d5b09e606ac2f893bd1b190e56038802b1a7a00ec1648093029e1b2c36a8dc729fe372425f85f319cd00ae160914d00560e542258465118e36fa1cac02b229a353416082bd1b6e022c0a7831106121adc0d181bb038236346ad803d022201c404780630daa135ca7f8077245e453c95f8dc90ed607446bb8dbd097e1e643ce885903160e540a246b7805601c48a68d4d05820af46db808b011e053c031801b0dfe0c2449f8d5b007a1adc011923f09ae53fca87922f1b9236d403b81d1097e0b5c83546b7862202bc0158071229a3534160808f029e006c36595a50daa12fca7f8dc8805745346a682c1029e01cc00d86ff06221b2c6e084590daa00ac23d86b7115e356c49fc057028122be37e86ff127e273433a88ae8d6f0b046e086cb06120c4400d814f1a9a453436a802b1b7e0f4c0208459097a0af46db808f00c6068c0dd81c11b1a356c088807721161db46de934b03d6421c6da86b7226100ae22c84bd0582023c37e86ff00b6257c6e195a5084248a401581a303760704a7f8d8d1ab63724088803d0aee077ca7655a58dfe126c05584ef028220746ad876f2619257e02d86fd0dfe257aaacc49d23ae544e40d93199026121a8a6c2c11b89353616080f71b89053e184830f029e03cc0758d9d219e34ea0a7cc23029e1bf437f8309061e0ab46a68dc51c0e433c15d80611a9e3b646e5d3190a4135360a7801b0dfe0ab46a68dcb229a369c6a4886f034606c494a8d66a29b0aec76c86fd0dfe0ab40308421093645342908d3aa29b1bf40308261046a08b401486ff05763b64210849b00360ab48a692950a42350469f8d3505ae00f403b876b0f9e0a7a8a6c6fd0dfe3b64210849b0e6a0ab40d181cb10de34fc8a6881d0ede52de148807ca29b1b2c44384ef1aa644b625c81f3117d372e37f8d9d1b7e34f443781a30362356c6c4c05f028135360a786fd0dfe0b046df805b1a9a257e1ed895e9a9b053c1608dbf00b60af46db808b1b3a018c00d87350dfa1bfc37483090d96370c25d8d4d00ee001401e8d5b028206fc0d180ab1b1a165484589450842074c6de860b07b236243d7878d031a0b6c2bb8dcb271237226c4cdc1101e208c88c88870c62372413f93891b11353625d877510464ddc6e3414f86120c3c15686cb07d601048a6814f0582371423280770ede1dd440e8d4d23ae370a6a6c2c100ee1dac3ce8dc5057a36dc00d86ff06121b2c4078823110e37242688d4d296e126c98f80a909ea13bc0a093a70be213046ad8d8d1b9644b49c483731b7935362ba858b1a9a3632a5bc4990aaa00d41e88dc11e4e09fc25e842b28d318e46da4d4d83a61bfc03b953f0ee2356c3db80570282068c4f78dc6829f0ab41878309229a01041f5801b0e6a1bfc36584b7029e353c69e846505763b6403b87751046221c6a9923f09b2475c6a684990aea162c69c81cb03a654fc94a8d34a3af1274aac414f80360ab4611804123ae053c6e251d780821bfc03b886f0eda068c0d88779252a47dc6b6514d808236746d690cf08ca34ec0a7c14f23ed31b639d8c6ca227355490c8d369d2328b41bb8a4a9b13372c6e08db505be0a449d249458dfa1bfc011914c917f1bf418891352272023c748414faa261dea00dc6fd0df60c3c36593950036053c08a81171b120db40b98331117e371c6bb8d8d1b3a424c3d1901b10461dc46e280f30dfa1bfc23785f92b4a251427a48bf829e36240b9801b296e1bfc37e91d7117e0084019841f0e6a053c37d830f1b1205cc305844b09360db419881150036043436591132b2206443b587750f32208c0a48d751b0a17e427a51d7803600fc18786fb1b120db4198814f02e6045c08a94b728d20a5c8eb54b781ee))))) (q (q (q (ReplayFast.packedGroup 6 0x17e42798d27103605a43bc8d17243222d468a82c11a3d01ee015816702de358c0fe802b061e22cc0b783091bfa0ab445a8dbb219e0aec6a28ddd01da06c4021912e80570d8403d802b00360c3c15686cb111e231c1ca8bbf1a96360c90e8d68977f03ec123881d103642943bc91131757075429c814a918f1bfc0ba80510282068c6a28d7d1bee37ec0ea85f9000247fa447c6e50dd622c4259886582ea0d7a1b0c07b005600743658d191a5a34540ea80ed1a6214e40a587a3104634bc123c4bd0bf21154279407b805607f400e87350dca1bac37d86ff06220c3c156807100f60db41b183611a32345490e8d171dca34c43058d2f0bf234c437486d5236a49541238d3286c31bac372830f0df600ac03d836d06c605d41b04633804a110a1b0c2ad096607f439a81cf0df61bfc30583950bf20d8469b8d550362082c4ec855d13e10d862fc80fb03fa1cd430580710dd20c4415686d509ae226445f91b503e249541b044b39aa2361c90e8d6e872b353c6b6921d1b090d860fe8361021e487477090d31aa50d866b882478a6e18ca03dc1fd003a1cd437286eb06220c3c156835f2bda35146be921d1ac601440428dfd0c1611d46fd84b71bea17e42518baa805707f439a86e50dd60b04015807b06be36ec145860b1bfa28d42fc8dfa80f71bac37382c1057a091c37286fb061e0db41b186d506220074160807b00e20af400d84d7117e07c41298d191a46346c145836084a701c40478735009e3ce40ba8475006e56841f084af240d01ee038808f1a3e35dc0ba8dc71ab61b541058537236a3722015cc230dd60b0415e81fd003a1cd437286fb0dd20c3c15686d500560db41b1807b0516347c6e090130c16154c5df8dc680f707f403d8d191a4634bc69681d505ae03ec25e959a80f71cd437286e902ea404c30585531c1e13ac31c88651bc900ae37286e70ca61bac1af8dd31b760a2c51c401d80f603cc129830f0df60db41ca8341067e0cc400e82bd005600fc00d82ad184656443b5876d0f3242443de84b323aa09cc06182df051218c4117913b04aa35ec31c814b0c46379c6f085331bbe135c8b844b38dfe35e443690931aba363c0df893e80f7094c18786fb06da0e5419f84b30662007415e802b007e36846cf8289227642443b5807a872b12cc18786fb04a60db4198801d057a00ac01f807300361bfc44788c702f624fc0df8c73052e0e52639c01d00e61bec1878253096600ac15e836d111e231c0bd86ff003624fc0df8331055a08c467d80f318e533ee6d28d75115e362a639c01d00e61bec1878253096600ac15e836d111e231c0bd86ff003624fc0df8331007e31cc6bf8d95052e446a639c02b0462007403986fb061e094c259817b0dfe006c49f81bf06da0cc41568c731b0e366c457c8af212531ce0158231003a01cc259817b0dfe006c49f81bf007e0ab46398d73053a1f4c3b791f298e7075c00e8073096605ec37f801b127e068c015803f18e60a5c8c64c7383ae00ac18786fb04a60db4198803f0be20644912814a918f0cc40b483451ab2357c6b28d5d01e60b648ea488f89660c3c37d825306da0cc400e82bd005601cc39a812902f60d14447860b1169223e6d78de51bae03cc16b91d489670c3c37d825306da0cc400e82bd011e00ac00d87350dca1bac1888309055a1b2c0b9816d096617c4109821b118e223c1b191310972180c26a8cfb1b0e31cc7028e13021e03dc6f2892981163c92447c6e50dfe421c14b888f257e174c8ed48c79abe355446395451aad231e118833121261e6c3d0909f20e20a7449444b384a61bec187816d02e60db4198801d057a00ac18882ad096635bc6af8d55032208c446381a30376355c8498b150f420dcc83889299aca0cfc8f38d5c918f4e4c9de81d103d6355c0a58d65115f1e6c84f829c8967094c37d830f02da0db4198801d057a00ac18882ad116a37946c38231021e31cc0a2879b213e12cc9c993bd03d6366c14e8e0489670af46f286e706120ab40dd8d9b053a3814a91908684a71bfc00d801d04a60cb40158d630966086c45a8dfc8967094c00e808f005600fc1888309061e1b2c259914f03d237f425c906f045512ce37f801b003a094c196807302fd0cb60e0893e84a700ac14b8da301e600ac00e82bd1bba08c401f8311055a01d43b687750f7a208c12a8253115e12cc0d1832d037e364c0e9837d21d10cb61968d62915f1b2c24d86231bea257c6fc8dfb097613bc2258459118e37da259d2290c4637d203dcc2300f50e566c88d7b1b4203cc88d401d805600fc124801b06220c3c1648c23003a03dc03b876b0f3212cc6a288af1a6a1cd46a8820b0322182c10d86fb06da0cc40b683951a6e424c69c48af8df60db4198873502d205cc6a88d370c16350469d44b3803a03dc611802b04920b241568521093e12cc187831118460ab443781a3003a03dc015803f00ee1db43bc91f70a421dac3cc82490592018c00d87350df61bfc1b68331115e24a40a0816902e6017c3058da71c1236046a0c191139b07540a5492998460ab400e80f70a42127c0158249059251ec6b548af8346126c04381b1035622bc6d58ee1274e4b046d88da5097e0794345885905c236ca457c0930dfa1bfc1ca8d971b361064105819129760cda1cac0932582079c9de8395033512cea3d8df8803b) (ReplayFast.packedGroup 6 0x3c247ba811321a603f47b8498d937e2632562c06f006e08d419f8331158a068c7268475263e3c547d48fcd1f363dcc07e8ad5852a47d2562c14102f92986015816103f20d4c0fa85509387140c2a8437f8d6e0de41bf8b0490fb3a3c43e498d931a2a524dfc24d15fa092c5b08b7b16d648dc5a349a3941e2bbc33a8aec92e72f64612838b178d25165e28c5b0716307a463c7f117360e5c5eb47f187260e3c5c847db97b20e4c1c78b928f5714fc2a2823e82e703f43ed41618c925582015c02b02e60582290c0232a1d0fa653083e884a73fbc5e241738c9255ac21182f3235e140c2aa85db0f3e0a0a0b0c02b0c9255ac179828302c21c9c26b817309361554ada85db0aa105ce290806f01aa00ac1f086492ad60bcc14181612a1e008c4478331046a00c426b80cf02e6094c3d587f11bca563a3f8c6e91ffa56d23d5c2ad028202b46f28ef11e1e3abc3f895271ea1094e0b9852100de035401583e10c9255ac179828302c2543c011888f046a135c06782530f3e1ba428595b50fe21eac0fd47f1855a4b3c75391250159094e156864905e60a0c0b083312a1e08d429981d1019e07cc29f958f1c0a371c6cd8d8705b20abc1b991df1bde1fc487241738a4201bc06a802b07c21924ab582f305060584a878023111e0cc4116853302e607cc29f958f1bca38146cd8d87053a43148ef41738a4201bc06a802b07c21924ab582f305060584a878023111e0cc411684d70d0e108c22581d1118e07ec0bb894502e6120497882531cba39447158e451cbe38cc71284bf01e225ca129c0631a9a3b347658ec51d5e3a5c07b825292e7043c49449458a165504a7248c780561924ab582f30506058439388c70a161542463c02b0c9255ac17982832a1e15543d5c0310f3e1ba47fe819e8a4301bc06a802b07c21924ab582f305060584a878023111e08d4116803109ae14cc21186cb118e1e7c374850b2b6a126ca1786dd20b63d6c1568ffd028214840bb819f03f51486198844b03a212045e992f103ce14843d58d4d1d6239ac75685f3007a12fc67347ab9c52390c7178e211c6a391c0d585f3162a0dd44df45218a421eac0a5879b0f46427c411829f0172031c16c84ef1c9d1eae7138e1f1c5a1eac7184521928a052c29080f701d63a1a290c0630a423a247408e8704a63a124a2c79b0f46406c84f88230ee20a7c05c80c705b256442778f76918f01bc06a802b07c21924ab582f305060584a878023111e14fcac786dd0036416c7ad48bf9886270c0958b2e91632b5456b856715b522be2a586f8911f3f2c93447d182ae05fa3cfc1611241064e2cf81928d6f0df41c18377158913ae2758ef5094239e2275c4a3093a39da259c37305450c2607b916923ad094e25f87d08057543c1208694803b00d4120862b0841006e00e801b00563474184817302da345c6988d19041614e429b8d2d1a6601c41294309803a349c015c30f061222c418786fb06120db400d8da302d635f40158d6300d6082c29c85371bee37fc129c1ed04a50c26015806b00361b94375830902ee05bc6ac8daf1aea13ac10585390a6e0d8c6d48db103f2094a184cdfd0056358c00d8da300d6082c0b5801b1b461b943758d7d06ba14e429b81eb1bee37fc129c4d5117d05a66e38d771b821adc6ad402b803605d40b88da28037007400d86fb0dfe0c4418786cb00560cc41b695ed00d605a40288167010a05046be844b034622c40ea8dfb01f617e44f787b91046221c12384f309ea37fc6fb84b9098212ec24d88bf1c0237e42aa83e10d52176c2244169861e1bec015833106da358c15681691a8a48643be87b7036207f439a86fd1bf6094c6be88b10c16082c65889ef0a6607444d14253a4321df43db81b103aa27bc4584169861e1bec015833106da358c0fe8735058236ec30588b5116100ae0fe87350c16094c0b4802b0612059c6fe84b301020d8465844b38df61bfc57c8b80861307f439a860b04a605a4015801b0dca1bac37f831106120c3c0be805102820d8479084b3057a02ac0df879f06ba22c46fd8ddd1b2637cc2fc8373171d1e7e0fe817d00a20214374879f04fe0a0c4a286d500de46d423b925500f51e7e39a860b00de1b9437486d50c9246d42a98972896757841cac6a90da905a60fe81690301094e01581fd003a006c39a86fd0dca1bec374830f06da0d1419f82531a3234c40bd8d29244e347c1ca95e104f2182c6979045032217e42a9879f23d10e5637f82ad057a24fc69181bf046222bc68d425382ea00ac18786fb06da0d142598d5503aa0cfc6b28d6f00de07f400d86e50dd20c446b683950a6615442a9814b09aa1e6c85288bf213e1e9c3da81f313de355c0d381131a6a0af402782531abe08b487c44b382ea1bec187802b06da0cfc1a2806f03fa0ab436584eb1b0e12cc70281d5021e21b415e82c11e721e6c3d18de51b8e112c84f882304620a746cd8e1301f6221c494912d1c3113ae0ba830f0df60db41a2820b0a660e5639a86fb0dfe182c637808106c213ac36a807b89ae01ea1b0c6fd229501eea878649006a1122015c01d0dca1bac37d830f055a00ac6908dd71b9e0db40ba816f06c635746bc820b243a14dc69f8dd920261b52015c02b00f605a6036830f003a57b40aa88bf097205640fe86fb0dfe0ab43658d31116631bc2258d2f01f6)) (q (ReplayFast.packedGroup 6 0x1ce41dc94aa9b3334d425d84bd097e39dc73a8e7d0f5655aa6cbc08b03aa0b5c14491d52136195419884bf098239bc7388e7d1cfe36561df915c9b2714cc7328e7b02f617e42a38e7d097e07642e14d91859e0abc8aa91008fe314cc29d87f09b1f0bc469a80310246363c37c930b0e460a126c7c03105e2190469982849b1720146998ff71fd639d43188d87934610b26c2c2f703fa020c0854d818a8e39f26bfc4bf221516064ad85ee837b35fc73482d103f213541768d35076e1d2473f87370b0238f482f81a1037a483c7fe810d1cc239942f385550a6639dc04684c726b535fe9738d35047a35fc94e8feb24221cdc8b985ab1c7935fe69a8d7e8f074b9c03881f909aa4a1c07482ed1a6a1e0c7368107256e38747338d811cd247541988d83a38639ba6c0d56f1aff4b7c392834b0c861be26bdce6f212e399a3c1d2e703f234d43c18e77202e162c2a2905f0d1a40ea3c1cd7b25ce13540fc92871a6a1e0c73d4d7d87aa121a3c1c0e900ca12ec04680c90f6e024c2fc87830412068c1dc92c1111200840198617281935ee0328423298239dc0198e7b2582068c3c14d79903a206485294dc9aef01ac08380e69aeb483ca974d7383ae0b4c42c4d6b81160b644044d699ad235ac6b6c16d1cdd2d8605d80c5097a12ec25f84c11cea39dc73e8e7f012a55aca7f8b611cd935a673c816f02b201b425e84bb098239d473b8e7f012a0f84ab590171ad21c943248081276935ae70e8183068a39a41488e1d02b20cc405d84b91cf634d40c18349067a0d047388e79097a11bc73a807d290e1dac31890912b3935a625c8095097a12fc2608e751cfa39fc1f08441010646d26b2c2891abf39bc1a28e6895f70f7c57d4d579cde0d147304d5581fa113440e86d323ad354e4c68e609aa304149528e1d1a760a4c01f8d449a970efc73747f182c639823dfc4c11cfd1eee11e8235059100ae01782351cce283c11e8023010a090423a862d12c235248988e73009a39ac116802b055a09543dd87bf0f9e1edc3f881eb03ce39c414e8e628fe3074473c8e7b006a399407d85f9152a082430485d10baa07e42248aa31ce209e43f8402b846a08f40118e67141e021412084750c5a25846a4888500561b526a4ce6b1cce39b416182af1a91283e120823d1cd609240698105020e39b416182af141e11d431689611a930a545084a0f847a39ac1578e7b1cf239942fc80351a6a11043d58609052a283a6a3d1b52859351607b80789a8303f436984f29a77115473d4d39855e0a1c1814d37868a39ba699c33f1cdd34c68498e629a5b0f5c1ea8e751ce634a623a88fe9a4f019c3c682650f4a00642454d2381164cc268dce6b1112398a68bc1771cdd33ee31e84cb216242ec215801925f932c607e82df051a11649d24c7381f207645ec4c5b897a39e2611cc2309aa07e40358d3505da4a1c08292e71cca07547308547034248144c9858106aa148496b4c438c6e0a3c3b187cd0fee4664612c4c11cf12f663678637051e0b445e38011234e09c25e3c2d100ce0994859822d04660ab481a8e6a97371b3c31b80c503a20b4473c88111cea01c42678bc717b239c45cd9287184739ac8d3876297b307940ee8e7d0b16398a5e3c6cf0aaa126c2779199177f21344104b9b9cf2204473a84cf00e21a6417b86db0d9e2e6c73181d303b6077c7328e611cfa151cab5816d044a1cc473d9273196e2aaa5cdc58b1cfa078c0ec8e611cca047496080d111321f925c8ce650216075c8da8e70919f000c00888ce96c318c40f684d500e2192473482d1051e226435f80e71cf2041470e8471172639dc5b08b909727023425d913696c304145b08480972313540f6807111321afc07381051c3a1924734828f05a234d480b85470a7e398457c91ef20f639c48a88e6e971f01f470e4b8191921cda5b0c8c91a6a1cda582c163221a047c8f74af9a24e3982577c7390bd92bb696f8e6a95af0a4c733481185aa03f425e806908ae204456b899505320a3c14a8e1d1cde39a47338177212e399473881d715da266c009878d0fee480a576c2d5101a21349014ad795ae0a6414782951c3a39bc7348e6702ee425c7328adb877639c256bc81105aa1b4407e935090230b543ec881124052b167378a6182de38744d1c45d1cf521e64d181d103a607640eb8e631cfa39c44c985410a9234d443c95c11cd121e64c9854725c239ac73a816f1c3a39ec22e853310f239fc17a89c38e920eda43cc879259a00249054879899618f4119808b05be01b40338d35215e10ac1468289101a42c44078e6d1cce41c43ba8879066226fc404816d241a01dc7328e730072074c0ec81d71cc639f47388091023a264c2a48541077e406485383df006d26fe07989a382da3992431c2e10982110422185330a8e18c473e8e7b0e76079435292c51096218a4c6c16f1cdd22c63668e788a43027c0e744538d721b620b0c1611cae11647ed4161889a114c72e402b8c92135c01584492ad61482015c8b1005607e40f5903f0c120582458c64909ae108c221852187ca1a520b0c02b03e207e40fa81eb01aa01bc365843102c20d4c1d1833f0756270c53086f30a16143c34a85550a4200dc11a8ac50aaa120c0c0817d08ea05048e0931f03463c544df898d1ea63d3415788b106ea569a4c6c98d134526fe7b68f471e62) (q (ReplayFast.packedGroup 6 0x37fe198956f1cd60b6c04580e104fa008c0e880e3019e0904042802b089639d473d84cb0a7237fc9f644b381121d721cec0131cd610bc31892de8483387407980e1048239fc1ce84b3052e399c9cc92d91c4e0cc43188e7508be389473e81f31cc6424c3d1901b101e1dc403b800910d239e2259c39d048239fc70e80f31ce2074407080631c2a0cc48318e67007e558413e956f00ea19241168e6b0ed61dbc73a82d91ad61f3c2648e7d03e612cc7314e159c3a03cc0e88e151cce00fc88d80751cc61dac0f987991cfa052c715c5371cf538561208e7f1c3a03cc7138e7508be389403e8e7d0ed607cc40ac7991a610e761208e7f1c3a03cc73881d101c6038473682d307760a6440a8331073a42a439c87f50fc2485c8428305055a1b2c7fd86c91cd619241b98e751cc638940f98e7c902b387414c8e7107760b4c07993991cce00fc88082af1cd63fdc7f58e750c621a2c74f8e76848338740798e7103a2038470a82411cc607cc73e873b102a39b43678299073a220c19887dd27321dbcabe8e66902b387407982411cc607cc73e84cd1c2a074407080db01aa018c69a8815052e399c73782352732389496c8331068e0cec73a86430df2049457d8e7321fe4b74a6d876a902b39f426688150662418c7338e29a136232eab7808b1cd520567388e7d0e76133434c80f303a242a43fa884d217a18c43a892d91196426c733439d81e60eec14c88150739389e070864925a53896079853b09924aac73c4e2185760c62120c6991c42090411e86909c43385470e8c251c3f044c04481d101c21e1a70ac0e11c3a02e416d82e105aa39ac7388e6d047a07d40f88e611cc64adc733803f052e446c707c33104f909961328e0390b2001c99a4c4380e22264073928705e20b9c7358e69188639b25c9c2df052212e426a84cf0d4a39f473c8e7708e203dc5c985b909e5359613c8d350c92192c73f8357047e38746b28e6103ea44326b2c2351cce00fc14b823d1cd60b6c04582f1005e00a46a480e70972135473e8e7903c611c407b91169a9307ac0fc8e652bce39f21abc23d046a0bc430d802f0046345c04283571cea10dc23a91cf0c5a25840be87bb239a35221abc023010a112c11e8e6b1cfe0b6c13c861b006218c421284cb1aca10b47018e6103ea0d5a701cd171cca07549948dff81f639e26b2c0310a6624a46f34d47847a39ac11a8e67005e00a46ff86491aca351c73a4dff8a6600d46cb8de31ce9377e11e8e6b046a399c2998035005e00a416d8e7f179246d473e853b1cea19246cbc4d708912f2616d8e7f059e39b46b28d96925307d40b148db866201cc03484bd01ee24a43b5876f100a424446d8bc91cc237e4734833f25be39c46ef8e6a9bf3117c148863924412f2603989290ed6201446d845f084a0d14734847f05222f22494c45901ee564c03e95911cda0a447338e69046a418c1a289291cc1236e25e8e1d0c62116421688db1bcf378c7304de5aade39aa46dce1d08b203dc3188869001201dc3ba8823223239dc25e842d241a39cc212816d1cf611fc73291ad0a6a126c73e95830c2e49cc46d4de38a7239ea6f0c4d11cf924a607b82e508ae226403784bd06620cfc1a3833b04fe39c431881e1241a39cc4948e672b221dac402879910d2005c0a2492983c234d457d806104b6043415d89291cd5377e0f08d6a9bbb398468b817d020e0b941988365063a39ec3658d171cca39e46ec90451ce9376607d8bab048e208c3d14dd38212453a6e5c06f069e1be41ef81211fda14526bec4bb1af9370e1eb842a9b7f46440a54dbd889611ac22183d91ce536de3188db39b5639e26d8c3bb041136ae1758e6b01160b9473682f31cfe019416680fd09821b4477148639cfe1b4426080fd0c620b3407285330872218c730806503c2369c73482eb1cd64b546d4c84d0d41369e0f080650666369440490b72176005413b4da5801e00448c14863887a218a6d1cc251cfd36860ea81d71cc20d447384d658c9239d407480d3019e03440658d651c3a04146bb8e791cca39b436982cf055e0a5418187e31046091c73d4d658c9239d4074803f08be0a5c03c876b0ee635943f08e6d059e0abc1818d9b8da639e26b2ce791aca12f42608e750c9239fa6b2c1091cca39e407480d3019e1e64402803f0c62022c69a8d651cea116490f88691a8a14cc00b87710f6e366c06182d905b639c473f86410c8e367c730853b028a39f4198874922ba17b41dc87889b3f0d440b1811f27ad366e031909b10b239840e981d71cc639c41a889929acb04247328e79007e11c46a286310ed61dd484888231aca39a43248e7f0d9a4ddc73d4d6584620b5c1448270960b041c70e803f1cf203a40678d35018e12ec25e84bf098239dc73a8e7d1cfe0f842a394452ad6112c582864906623594734826f1b3341dc03c4d97820e38740848e651cf203a40688d971cd2366c6cc827e9b3703a40838e1d1cf204247328d971cd203446cf8e751b3609fa6cfc1091cca041c70e81d50116018c73c80e901a6033c22c92ab0a7656442998e7d0ed61dd43b78859104635ac16d8e711cfe45e43a486cb225617b26cdc0e9020e387473c81091cca365c734803503aa018c0698d350886112422585330f5639ecac88e7d0bf21dac3b8876f0f3221143db8d6b0296170c9978e710662) (ReplayFast.packedGroup 6 0xf6473983d11cf212c427584bb1cf2118c1f18d171cca39ec2fc84ed103a1ffc9b38e67200e39b436986dd18d106a626a8d171cca530422085330a8e39ec73081a91cd2192473f8899048239e40e8c4c103a1090605f82cd05aa0a2a0e8c1d500ca0f8c2fc86cd08da35e427941a9848239e426a8d171cca02fc44c81a903a20b34168828b9aee39b20e8d4c10c62135422085330a8e39840ea81d11ce20f8c69192cb1cd61e0c73142419cf2345c73284d50882151c73081d50a66530431880bf018e130473f81a903a239c43a482f5224236fa0e8c33326ea56720d4c28b051e399c8038e6c817f06a470e80bf089639e40678e7b11fe118473941a9817e036e2388e78817f39ec06d8e691cf202fc25f8e7d03f239c40fb8e61066607b473281f321460f1473a84bb1cee0f842608e7f07c617e48fe913f0f4634c441186cb09ea126c2aa86a90bb6365a05fce7907c612cc73280bf1ce207d40f881f91cc2398c8518e7d1cf606a486940bf9cf20f8c12080bf0966399406d8e6900ce074416e80c90f6e262473081f71cfa17dc6bf86cb041234c606780e107720eec18e8e6c9313036c73480671cf20f8c05f81d105ba202485d833304ee00543ae40bf9cf20f8c06d8e69011202fc73181ef03e207cc7308e711cfa38ac6d344b39cf20f8c06d8e6903a207a40f381eb096639821f1c0f701f634c2120c631078a39d473c80db1cd2090470e8d171cca0f8c23a8e731cf618dc2fc8e7f1bb20f1473a8e7901b639a403381d1131255ac2998e1f01922164425881909da126c2aa85750bb616fc73e4e1f81b639a416b8c658d1639aa4c4ce791cee13ac1ea951309d90f8e68b8e65078a39d473c80db1cd2038c221844708460f641f185331cee12c404692ad02ae39844c48e7103e207e473185971cfa15dc63242419c3e036c73482dd04da09a47388e330481387e06d8e691cf60a4471680031c3d3766045808d1bb239aa43fc077001210aa1e2c87f078938f622691aa878b39e41e28e6103d239940fb8e7d0bee39ec30484550a6a055c63e487f9cf212f41e28e6103de398c04481d101b639a403381e91cca03ec0fa8e7105ba03244258809216207dc73e80e301c2112c6bf86cb1cf614d4962842d259a1ce431886c91cfd12ce7388e6321460b7419984b2878b39ec73c84bd01b639a429c83c51cca345c0f381eb1c3a398c73880f710fd0f1673c81d101f617e41e28e15a14a1ed44f7838104110f1606d8e6917560f1470a4e35931a3872719d07900f938be16b8e2e9c5b036c73482911c5a39f4239807d0ed61dbc3cc92c71ce207d40f88e611cc614dc851952c9c3f036c734806703a242640448e6303de07c470f4e318c2e1a2c3274e2d81b639a40e881f703f2398432a8e709c3f2be47384e15866639c26ecc68b1ced351e2388d469acb03e407a8d319cca345c70e43c583a207d40f881f91cc2428c9a18e7c848307d40f88d311cc1036e12080db1c3a34dc6b240db81b609040f48e6501e6018c0fb8e7d03ea39c41e281d100ea1dbc6ec956f1cd635ac6ffc4bf1cf1376669b824081b7090407080db01aa34d401f80411cce39cc11a827f04fa1c941a7815b15f509066ec824086af34cc73842419cc2387412083569a8f12fc88b43579cca07ac73881ed1cfa079c73180e106ae09fc13e8e150c620cc473f9093099a0b843d08e1f0fea213407a8dfe86af39940f58e7103ce398c1e280e301c2036c06a823d1cd60dcc3f2821112d60e0451e42419c3a0f1407983571cfe385411a8e67007e01d43b58799048207440f88d472146051a1abce1d01e60f140e88c2506ae38b40018005007e1d7473382d505b638be73692b71cd538b61e2835701e607447168075001e4b6a716c063078a074407983572236426473182e103e239c26eccd651a2e39941e280e302fa0cfc1b28e711bb200ac70a8e7f1bba39b436783bb0db6296a6eccd1702fa39ec7308d65066239941e28e750a722eac3cd87a10f4e1fd46ec8e7d0a9e17d476f8a889bb335941a3833f0662345c73283c503e6428c6ec823d25be38549794dd983e6398c7388e6b06e6456c8db8a43040217445234d659a2e39941e2956f1cd635940fc81f31ce2398c0e38373035225aa6b2c3c52ade038413e80e3005639d46b28e611cf614e468b8e651cfa153c2fa86091511359673581f503de07dc0ab8e711cc639f473d83730a6a290a1e2cd651cc226341e24d659aca37641e24e278f46203c2164d65aade39ac04580e104fa008c1418065019e0f1468b80851cca112c71386491aca39fc73d8e791ce20b6c26086cd01f617e48e393ce9c4f038413e8023019e0f14042844b1a2e3994ab78e6b01160a0c31881d11cea39ec29c8e7901f612f421693ed10160b6480d8e71028e07c48514dd99c4e033c13c83310286345c7328ddd1cda0a547338053216a09843078e7b13a611d473a8e790da63762713c0cf01c24b4c13f82831cce0a547378e6d06ca1eec18a4e25863239b21e2ce1d019e038414b82991cce39bc736939925a60d1419f8e61048239941e292cf063a0aec7934e1581c209fca878e7504fa0cc431881d11cf6116c0aa8e610a72052c3d1880f18b610b26ffd0bd1cd9352629d842c86af1a6419880cf01c209f4ab78283046a39ac733808b05b637fc6a483571c39)))) (q (q (ReplayFast.packedGroup 6 0x122c6cb83d71ce9220601680191c8621e64ad8e688e870d0473744e38e8a0d541db40199c8e0062244c2911c6900662a58e71003239bc1a08878803312e4069854b1ce2390c7348067023a398c04480b90f1620243c69071109a42c43d287431cfe12242678e751cf218f4271801925fa0a3c73686a10d96352c18e44e3897234ec2154489823a398c04480b90972390c73480670f1a1e943a18e771cfe12e404480b900ce1e343d288090ede42c43c5884d24b212242bb8e7d09aa39d473c863d07ae1a8421584e3090d122625c80330042122c24483d707aa126c73a8e73083a112c23a887fa96e38723a1c4b909ae13642698e751cfa1d0c73b454b9c8639a4033811d1cc6022405c81dd10fe391c2a584b909ae1364269878d1cea39f473b87a50e8715dc440454b90fe391c08e8e6303ba390c73480890242047c05c802d017e34d42a5863123de39d44ad8e971cd61d0c3458e7d1cee13242bb8d269d2f02e411983730ec61f14740d09f0545256e05f828f052239b46bb8e1c8e871a2434586bb0df21c8c4ad87428a9721fc723811d1cc6390c7348121023e00cc747854b1d4e39da2a5c03310fe152c7428e751c8e04747318089017207747218e6900ce047c0908e8f0f1a1e941eb8067017e34d424585750e861be43448e968e871d0c2a485ee8a9721fc723811d1cc6022405c81dd1c8639a40338033023e0484747878d0f4a3a0484a810d1a6a39f47568e770aee488c1b98e6b0d121be424583d71cea152c6cb4ead9cc63a9e033868b1d2f53347354e8f9a6a3a3c73e84c9098a39d473b88af9b2e1a1c4574e8f9d0a3a2662d8e749d0b151c6cb4e8190fe391c08e8e6303ba390c73480670112048408f80b91a6a03246ff8e7d1cf212f425d8e751cee151c8f7956a90ff21fc723c3e31cf121fe73f8e4702a604747318089017207747218e6900ce39443c5884d10fe39f431b873b0172559243fce510066474c73a8e6f1c8639a431e8067023a398c04480b903ba20243b790b102de298443f8e1c9ca3047c08e84cd0996131c73e8e751cee40a4ab54e479cfe390c7348067023a391c391871d184a18c473f8e6303ba022405c878b0192213484a87b70d4e1cec73e95b903ba0434013802d017e039c2f785ed0aea17c4112818f1cca0e3c1044e478242047c69a8e458c2e1be2721cd371c85192e321864b0df102e61668031017209f47238e7f1c8a39d405c80c7021a02fc69a83310652394431886410d761af46df930b0242144c73085ef1cfa45f43d1880f1a92115c73c4e5181720b34727c03104fd391e05c82cd006209f41708e471ce139360198031253a192434383291c99391605c8e4506ae0ca405c80331a6a0b8416c8e7f1cd619243448e4da616365a723cd330171391605c82cd1c8700c413e4e2d829a4074a9a4e1f90e239826dfc64129d502e673482d11cda02fc01682cd1c3e35dc70e82dd1ce2009c95f8e6501ce39e416b8e6b05be39fc06380b9006600c469a90350d120c341d6924f06524c2c3a48dbf0d7639f40908d971cc2545c73a4e1f9cd239e416b8e6b05a239b416e8e7105be39fc05c82cd021a02fc69a84d91cfa387c1db908707660cc41948e6507720efc34485f727ea0d5489f8e609c3f0b7c3608e7e9b7f1d1434486f89b0b1d2c376868e8bd3079443c83411ce116f670e846f0be6361473683e30b7a564403e8e6705224b6473445bd899e12fc1f1876b0eea211441184f309da1b2c366849b1cfe15542f485750e7216f26c2ce1d08de17cc25f83e32b2634c68848d4098d3130473b84eb0fbe0f54a894b9383b235fa5c8c63705be0a4413887cd10461fdc5c9443f8e4a09e4327414f8c361a6401a8031017e34d40a78e6102c6443421f8723087208fca33414f89820f8c31880651722053c734823d1cd6022c16d86cd1dc5053e5c883e3045a00bc05f82df18d2022c0468e6b1cee0b8c11b84cf1cce35dc70e8289029e09c2634c2df00ca13041f1822d017e202485d8277066639bc73882e723852e46017802903c607540f08e7d1cca39c426a92be95db0ba435c80e7063a136436f486983c21dbc03283e31ad639ac3b588050286003c00b885905ba0b4c7348e6d15da387496f86310c9221a473a4aed847a3774ab74adb83c201941f1895915b61dac3b788050f32052c0a28533001e005c3f18e7f00f639d425e88691ad618c45764adb87c62626238807692b3078403283e300060024002803f028a399c3d190a525b2203c31888691cea192473f87e389820b844044783851a5482322c80f1ce6112c2fc83e304c639d403484bd048e0f4c98086cb0da210ac29a8e7f0c6239f434591791cd639c404581d7077655fa131c44b0bf205cc73e84bf1a8105ce1f0844b0bf20f8c69a84810da6350427a84c1093639fc34385550f061a2c8e085871cce39ac0b98d970c8a40644e9417380a61b4c0388d350a8a539480c929d04c639a4156828f046605ca3efc3e31cee13ac25d84ec8f0707f403882f711321f7c5c887828fbf0a5444c8249089601c423a8e7312c21f7c7388d8523691f7e36985f907c60eec44187dd0fbe1f8c42e87b710461a0c99784f50c6239844ac84ea8f0707f417b8e1d02160a4c8da8adb215512ce26b80bf05d222646bb43c585b60a7a145d329085106a60d483e11cee) (q (ReplayFast.packedGroup 6 0x3a40848e791c3a39940ea81450eba406c00187711311063e0168027017e039c00c8e61006234d40f181d503b639f47328e631982048c325827e829b022c00c8e610172043401881e1029a39b40c78e6905ca0a743ae82a1984a39fc324827e853b0b9414dc0311c1d063e00c8e6103c2022c03280b90666063c25c84d509ae032473e8e7f0fe644520c4c95b20f5053600c8e6103c2022c03280b9021a00cc14d8e77031239a4199829d029a202425d8e78853b12e426a84d725aa39f41508e7e8313062473181250246006473081e100ca00c469a864b053a039425c84d509ae0a1496a8e7d1cfe0cc4150c7f522290a7669a81891cc6048c092864b053639dc04580330062112422186870a66112c263829d1cfe0cc494e429b8312398c0928123006600c469a84cf053639a43258449088614cc225854b053b006473081e10172043482e879b0f42406c84f87f50ee20e6c90b8e651a2e387415182a1000e0bf403c429b899e063e00c8e6103c202e4086803304660ccc0a687d30545053685290bb029a45b48a94189803239840f08389053604340c28189031e138c14e8e69051e43ea271c4d5099e39f42bb8e76853b022c05c80191cc20784032829b030a138c064901b25aa21340198031053a39fc3438631232d1a1e00c8e6103c202e40868033006211242998581a16e152e1988280853b0bcc324829c89c7006401980310972138c94e86490652512422444e3897239fc26684c71cfa39dca9b86910dea40a20c4c0191cc20784045806501721ea484a90a50192062473484e305e6368a271c4b9003239840198031053a12263248da2853b0a1422483310a66477a0c4c7ad0fea1f5c3d490bb04660ccc14e826f05fa456a00cc0b9021a00cc69a811d023e048473180890032138c0c48e7f05d20bd417782f31cda39c47358e691aca0dcc03384890a9639d47428e7d115e39dc91184c52119152e00c81891cfe0ba473682f31cd2152c08e8e6305ea39c41778e6b06e608cc6b280b91cde05bc70e8a6100fa1dac3e782a28a970a3471a44898032062473f82f31cd20bbc73582e91cda0bd4738811d1cc618c41478e96831300640c48e6d05c60b947358e690a961f142c0863109121d8a2c0c54b0032062473682e51cd2019c08e8e6309c6022405c8e510f0a263473789bf1c39152e08e8e630032062473682e71ce20b8c735837305ca39a411980b91d01062600c80e50242047c01980311a6a0624734854b1cea192c224815f0501152e0c48e691aca263470e84cb053239bc08e8e6309c6022405c8031068a0a043188a610eb506261478d6509c6006408e8e63011202e40c48e7d099a152c70e86371a2e39940338d650f161f846918e6b05da160473845c5902239e22a5c4e300ce0474731808901721e2c838854b1cea380c97e454b89c6019c08e8e63011202e4404876f00320394019815300fa112c2204189984a019c6b284e300320474731808901721e2c3f09071031239c42a58e1d1a2e39942c0c6cf1105152e2718067023a398c04480b91012006407280330a9639d45628cfa8a97151c22484410c62112c89b418981ca03441768e6b04664bf40c48e7489c7006407280d1023a398c05c8027005a02dc0ef81d303ba39f47328e71236a345c95f82f11cfe38747368e69051a062473a89a32749062605f8c42803304747318033004e00b405f8e431cd2006407380e91102062473f84e31cee160473a85c51cca374c736854b03be39f42a3844108962e6a2a5c02d004e02fc00c80e70b8a399495281891cfe374c73686d109822204074854b1ce2390c734811d1cc602243438bc68b8b062473f8c25023a398c0e98687031239fc0168027017e006407380e91c8639a4033808901721e2c42685c50d4d1a1e0c48e7f1c8618dc73445c5823a398c0e98e431cd2062473f87390c6e390c734811d1cc6022405c802d004e02fc00c80e701d222042a58ea71ce116060c48e7f110200b401380bf0032039c0748e431cd2047473180b90c7a132c2c044e3831239fc440802d004e02fc00c80e701d2390c734811d1cc602e426384e31cea18f42c0c5811cca074c757458181d2345c9528d3b274a3872271c4e30032048408f80331a6a1604224871d1c8916062718739031239fc263802d004e02fc00c80e701d2390c7348067023a398c044811f017214cc8148e7d03be15dc064884b0b89138e05f854b1ce2138c0af83b689c7138c73a81891cfe131c2418881005a009c05f801901ce03a42a58e711c8639a408e8e63024202e401984490c623ab42c08e7c89c7062473f8e431cd218f47584189910200b401380bf0032039c074854b1ce2390c7348067023a398c0448121023e02e40198d351a961a1c73b8ec509c63a3c37c8689076e39ac198815f046644ec3e290bb213e204c40482a30312349a271c0bf0a96138c7384ec59a6a02fc08f81210a9639c43438e770c6247bc7588e748d0f1a1c27186f89d6322040168027017e006407380e91c8639a408e8e630172130c75781d31cca345c9528d3b0eae3872757cac52ad13ab604481df1d4f44843e14d4b805a009c05f801901ce03a42a58e711c8639a4033811d1cc60224090811f017200cc69a87390e8a1d2437c8e7d03be1a1c73b84c50aee03243c6884b0f4a17142998d278c2e) (ReplayFast.packedGroup 6 0x391c3224489803239840f181491cea14ec05c810d1aca122473f86459bb22c6a244cd65003239840f181491cea14ec05c863d051e06f21cfc0191cc202e40f181491cea14ec0868b1a837b48ccab3842e831f1324a63414d831e06f473f814d1cd2006473081db0112052473a80b9021a391c73c84bd1cde531c3ae8e7d06620ccc6ca8e70831f39b46b280191cc2076c05c808900ca0e7c3c6884f029a39a40c78e6f066639c41988489037a39fc05f89c31cfa0edc0a48e750032398429d81db017e1ce42e183ad078239942fb8e78873f0064730814d1cd2063c1998e71066239b424481bd1cfe052473a80bf0992270c73e418f9cda35941cf818e891335940de8e7f029a39a400c8e61029239d417a8e710666316c0c741bd829239d42a58489029a39a400c8e6105ce39c41998e470379122672384888b8b360c7384489829239d4244854b8b8a39b2244c0191cc2053473481bd1cde0ccc7388489017e470a0dec149037a39d2244c1491cea132c00c8e6103b6022405c810d0662391c3ae414d806205342448d6526ca39b2244c14d073e00c42a5818e873f0524744414d80620534150c2f1053b34cc13e429b8e92526a0e8c3b922b906f6265818f8032398404481db021a02e43ae414d9ce2052473a8c5b003205240c2814d05e6391c32086311cc2076c0448e7500ca02e408680330042009c0168031017e34d43c5878d01921fd4407901b053645f48ef8e7d0a66136473c845708560f5c73b818f0e7217bc289940d04f9063e1cf8c64829b53c474e864d0de6049a0a4c1d11c3a063c31881490662006473080b9004e00b40a68e69066639c473781bd016e078c0ea81db1cfa399473184d50782222495f8e6b1cda08cc146827101b742443b580db00f906f60a68e69003239840a483331ce202e40c78631037a074470e829d066202fc73782a1238639b2150c0191cc2074470e81bd031e18c405c810d0066359414682a109ae1f2480d81470a66110422588cf226d0a866b281bd003239840a483331ce22f6473f429d85ce0bb47368e6b1aca0a34691414d83a238740de818f02920cc400c8e6100ca00c432490cd2ade09f473f8e6d1cd60bc43678d65053239c40f0814d25aa0e2c3f0957083a3063c31881490662006473080311a2e39940ea81d11ce20ccc7348db304f907460e880191cc2345c73281d5037a063c013802d017e10dc0418e7901ce0f8c17a82e705e239fc7368bd91cd1074600c8033004206a404280d30882407c2878550837b07440de8e7083a3063c0a480191cc20ccc0e841bd837a387425c8027005a02fc14e80e705ea368a14ec0830352098e73c84bf1cf906f60de84b902920cc40168031017e098c0688299052239b48988e6884c709f413141bd837a02ec06284b9031e18c400c8e6101720434019807d08961104299814720361f240e8c4891cd106f603980c50972052419880191cc20434013876b0f3242440a385331cf212ec26084bf16c239dc73f8e7d054239a41998291037a39c47378d95021506f60c78631029200647308027017e0ccc3b18e71250e39aa0c7ce790066063c22181490662006473080b9004e00b43228e7d03a20a740ea81e103b639947388e63257e39b40de86871cd50c2602083e3061213bc73b849b22e51a1e70e83e30896564c36982990ee61f849a895b0853b00cc0c784490032074470e83e30886112c2998e61017204340a3829d2512406c73b8771054201f4131c2911cd10746019818f089239ec221844b0a66006473080b9021a00b468b84751cca39cc0ea85f903a2051c73f87a30966208c73682630fbd19161f18033031e110c22584490a1e14cc00c8e6100ca02e408685af03c612fc14e8e1d1a2e399473d85510c122c6c6bc88870bea1c64475866112a10a76019818f0886112c22485330032398405c810d028e2c6c80d80032a3d063e00c8e610172043425c84d5099e39f473b8e7903c602341f18b1b0032398426a8e2b1cf905260a484d51cfa006473084b903c639e41f1810d0172133c73b808d0eb9052673c8033031e110c318844101720f8c3228e7d1cf606a470e8687029211bc73687a120360a7483887711cd201dc00382768d0f00cc0c784411cf6052480d846f0ee21a9a322c3e30066063c22186310882143c29980191cc202e40868d3503c612fc85b80891b4a398c73481230c95063e225818f20361dc43228e1d0d0e39a414e8e6d0d4f3594ac942a19a6a13047268e7e853b00c414e82e505411a1e3228e1d031e406c3b887a120e2112c05c86a70d0e39b405d829c8c8b063c3d18823089600b468b84751cca39e47398e7b0bf21f7c3228e6d053a12cc3df4687889602e4148868700f11a9e14687830d0f001c137418f889600647308033017e34d43438e710d4e02dc06281e303aa076c14e8e7d1cca398c7368d170246049470e818f1cd20a340a484490eb647bc95287a9988639fa0a4c0191cc2043429981488eb70a7473680b9006602fc69a84490c6247bc13a8e7f0f9a1b4441187f709e61a942f88aee831f0bc40c746a78032398408681448d0f0064730810d03c20512271c291119e1f0a14ec0191cc2043414e82e905ca0b9c1718e7f1cd239c4735863722a641c43d091fc873741f48a9429d8032398405c810d004e00b405f80e71aee))) (q (ReplayFast.packedGroup 6 0x378473b402b8056034c2678e791cee06a47368277086e401c47f8e7309624ab4a32896108c6319a13bc02b1cf21b3468b8e6509aa39f42fb941f0c1233fa0d4c02b099e39dc0468d171cca135473e81d91cf217dc36683e30972034c34c82f705aa1b6c0d48aa5118210dc3b088ff255906a617b8e7901a6039414782951cd2399c2178437216900ae44c806b003200ac0d48e6d051e0a547348e6700a608d401b83d907ca274a0d4c8990482345c732806b017e041c89c8d77226239ac1738e69011608cc4c68e7100ce39840eb83331cf209dc1f190bb0fc500ae44c80bf035239a40158e6d020e44c2015c1a91cd200ac68b8e65054239c40eb83bb1cf2130436782f70d3239e436d88c3118241b20d4c8990482345c73281a91cfa07642e28e71098e39b46b286cf0916220a263c1a91cfa345c73281d9099a2264120806b017e041c89c84c71cd5171626688991a2e399405f8c731cda0b9c6bb41a99132090468b8e65035203140eb81d31ce2398c4588c22835322641208d171cca06a47368d650d9e122c4418e71184a2f62245c067113201ac00c87dd0fb242ec918827125fe39dc1168e6707c2014c01b41a99132090403580bf020e44e46bb8e6b05ce39c40d483331aa506a63b187c51026041c00c80bf091617143e581a88b8b1d8c3e2909f04660e3c15144c79c8e348a245c019017e1f1c0d4ce6320be15d42c58e77098e34b4245417385a212f422b86391a82207485890bb233903060608d171cca075416880670da6359444c806b08da35fc73e81a9010611d42e284c1097639fc73b91b502e639c4ab988208b8b0b4403390008183345c73281d505a2019c6b2808d0182004473b83e1099e39ec2368d41103a35e485d853322d609c2145c4bd03aa115429c828b00264fb2145c4550515160626982e91aed152e73280bf03b2074c73e8e6309a235d42c585e68913345c73285f91cf50a2e0ea85390515113625e844d22c9052668b8e65097a136473e8d3b0bee350205ace751cd20b441f184b9102239fc26984d91cee39f469d959b03b2399468b81491c3a02d4a9a442f9cda1b4c6b2827f046a08f47338ad51cd50a061cf8e7b08de135469a8e6d085e112429985470f563984353876b0f320a0413f833105e2052c0f08e70885f39ec23783e3006a0f441ec83e11ce639dc25d8fa71cfe1b44aac439fa72e39e41cdce6f068b0cc41a2833f1cc22b6c7384357807e03a464480791cca0a4c0848e6c86a3006405f85330a7239841a88162853b0a346b28766850b39840f08af884530ef452941bda582398a0a6c1d71b61052629a8e7a81730b9414e402783b24b2200cc1491cea316c73c80270032399205ac80f0eea01f2013c1491cea05347348d3b005a009c0de8e7f016a39f4a7f8e6d0172345c70e8639271902e60de8e7f029a39a405a8e7d004e00b400c8e651a2e53fc70e828d1cd900660de8e7f1bb2391c11480191cc202e40868bce837b02d473e82851c8e08a40a48e750032398405c810d005a02fc0de8e6d1cf20d5c73281d5255638746bb84d11cee023458d4357850a06f47368e7904520064730814d1cd2391c05c81491cea18f46d38e710786042469d831d259a1b2c6d4880c837b052473a814d1cd218f472382290032398405c828f037a07547328d171c3a32c473c42858452053473481491cea006473080b91c8e0a1473f863d1b4e39c4173854a850b08a40a68e690032398405c810d05ea0bbc7388e6b03c20ccc8a24229829239d400c8de6829b052473a80191cc2378c0a68e651a2e3874142863100323984032822905ca39b46b280b905d639ac04582f11ce2078440490b10292361c73a414d845202d473e82eb1cd6022c05c82e51cda359400c8e6100ca0bc473881e10f1a1e940a688590f62039408680bf07762c6c0f085330f12179a0a6c14d1cc6052473a85750b164ea473b4285803239840a48e751bc608a41728e6d1aca006473082f11ce207841758e6b011602e408680310b0108a605a8e7d029a398c09281230032398405c810d004e00b401880bf1a6a391c1cd83571cfe36fc6ec84d9050a039c19890b703aa07847328e710e92363c2f6822907650d5e1cd8e79029239d400c8e61021a00c41cf8e1d08b2393c318842d1016406c13e833120ba0d5a1cdce791c8e053473181250246006473080b9021a00c469a839b1c3a345c73281d5073e39fc6df8dd9050a0cc43ae439f829239d400c803104fa37744088e6c8737006473085331cf2391c05c810d00620e6c3c381e11ce200c414e439b829239d422c80b51cfa05347318033017e02340018e7700ee13442c584990eea179c24d88230be213b205ac031016a39a41cd82f11c1e02d4734839b05e2006473081e3029239d429d814d1cc6049409180b9021a00c469a917d0f46203c72390b7011602340098e6b1cee10bc31882850d1a0d4c37c439d8c6209fa1cdce71029239d408680191cc20e6c8be87a3101e429405a8e6903c614ec03280b91c8e42dc6b5839c873702d47348331003239840f18031050236dc13e40b5891239b40a48e750c8a39fc31e839b003239840f1853b017202fc1cf80b51b4a369c19885c4873f391c1cf439b829239d400c8e61021a0b8c1738e6b1ce20ccc1cd917c8c8b006473081e3029239d429d80b9021a) (q (ReplayFast.packedGroup 6 0x78c730414f85c638820a4c2e326210376ab790630591036e22c8d448183119427583d51a8a1dac3fc848680db0a24117803f1a8a09543e087728057004c70e802b0c6206a40158899017e18dc31c8e7f1cea019e17491608057004c70e802b00de39a414888bd005601b403340b5807e3662036c72500e201bc4b2806d06be39d40098e1d11b639e2033ce6f0056019c038806f0ca2037405f8d95077e0ed474c831c80cf004c70e806f1cd20a440368e471ce20b74142402b9132004c70e8019017e34d4015806705220a5c05a8e691cce39bc8989063046a0d1c84b84b90676391c57d8e7308d603049068e74818339cc7388e7f09aa133c21b8e7d0ea612c42758c6c80cf00ac73f80131c3a02fc0338e69018244e47358e4701b61d8a033c067005639fc44c80bf2262053c73a8e9d1cf2004c70e845f1132006469a83e30292399c83182350e4a2bec739844d0082203c3ba8d44829f12e400c84d5087639e473e823f0072037c13c814e847f004c70e8e7908e21b341f18d450eea208c27985f31cf5019e0098e1d00ce06a61cf8e6882e708fc13f41498026387422f803f0972006405f8e9f00f239dc3b584d1100a39f42168d491aae1fc2033c02b1cfe004c70e80bf05be030489c8e6b1c8e1d8c848876b029239d426580668293004c70e8dbd00262e3a060c2df0026387425c8e4700ce39d473c86cd172208cc73592b7045e399a033c45f0ead00ae44c80131c3a02fc1748e7901ce0f8c23884d709a639d473b9119101e1dd403380b51d3e00fc73392d9005639a205ac0131c3a0a4414b8e6925b2399a033c8991cf2004c70e84d31cee135c73a9119101e1dd426c8e7d08e20f8c0158e690c8e01dc0098e1d003234d40028041007e39cc7339063046a2bec198834f1c3d00ae43f8013817e01ac44c802b1cfe0304318801300ce39b417481a90d66039a033ce790026030431880671cea00ac73f889900d602fc25e84570da602d417980e709a6052473b881d07ae5762009c0c10c62019c73a802b1cfe226403580191a6a03440838e6d1cf212f422b81731cd2191c00982951cce39bc0299399046a0cec01b8dbf15f60f441f38e73085639dc8588d54802703040158e7f02e639a43238641020e39b473c86d300ce39d422b84bd0c62345c73280bf1a6a004c73084891a82207441090b10fc210b444185331b3e39c2009c1731cd2041c7368e790da6019c73a8457097a03a4060863100d2345c732806b0032075413b8d41103a208440c90b10fc210ac226842d1106004c1eb8e731ce2216473b80551bbe3ae213bc0c1005639fc0b98e690c8239e40838e6d01d2034c31880671cea345c73280bf1a6a17c42fb8e7d04ee0b3c1698e6b1ce255bc3a4938906963a2c2f6427783aa115c25e806904ee201442c8013085509de36987d9077a0c120b9c0671cea39e40838e6d01a6034444c895b02e503060338e7511320304734827701a2034c083895b1cda39e40b9c48902e509de0338e75018239a431c802b1cfe226468b8e6500d602fc13b80b51cda0ba42c08e7901ce39dc25e845709b20f5c73e842b2006221a05ace6900ce226403580bf051e0a8407380b51cf10a8614780671cea18e40158e7f1a2e399417782f51cd639c43b19023110509de0338e75018239a431c86cb0352366c73641a980ce39d40158e7f1132345c732806b017e0ba42c0831d1cf2039c73b83b907c612f422b84d907ae39f421581d90bee55ec40540c1805639fc44c8d171cca01ac05f82f32ac24b7c7d392d31b4239ac0118e670182039c042844b1cf21eec0d486cb0da638920d4cd171cca00ac73f8e7909b239f42fb83e30972022c0338e7500d213cc6bf881f059e1edc736820907724da2060c08b00ce39d403480e9020e39b473c82cf055e0a5425e949480cf00ac73f81a904ee019c73380c11cd2283c7d340c1805639fc25980c11cd9019e13b802b1cfe12cc73681a91cf203446b284d71a2e39949698e6900ce0b44150898d1cc207540418423088e39dc29984bb1af10a8613b802b1cfe12cc73681a91cf21b4c6b284d70542020c221448b9b0239821f2c03705430f641f08e731cee118c8eb4277805639fc2598e6d0c9239a4060c28f1cf2345c732898d1cc239ec2fc80c08483014c87741a9805639fc2598e6d09ae226468b8e6500d602fc07382cd05e60bbc17a8e691cd639c41478233035218c413890bb0fba366c44141a99a2e39940158e7f05ea39c40eb82ef1cd6022c2598e6d05e639a41478067059a359473c86d311061f743ec90bb10b244ec25d84bf066639dc73e8e6107c23a12015c89900d6006401586310c6e18d47348e751cf20f8c26086cd0482399c029823525a600dc06883d107b20f840d48e731cee112caac4241805618d473a86371cd218c412080d1141e09fa120c02b0c6218d473a8e790d9a13041f186371cd24b7c73582db1132345c73280bf0352112c23a8e731cf617e42798c691042133c3f091311cda0a541578302835302144cb8632805739e473d81a911d600ac73a84570d9a0f8c26580691132345c7328247103a208c858842b085a0f5c29985350a7239dc73e8e610a961344120878c835300ac73a88111cda041c22b86cd07c6132c34c88991a2e399405f8651226239ec123881d216210ac21683d70a6a) (ReplayFast.packedGroup 6 0x78400886551cd1004613380131c3a004401f8e6704eb08d4015826981a209f2008c0c11cc239c40f080131c3a018c01580e92132099c73880c11cc200ac068808b0006004473582691cce08dc13b82750ed6424414e93991cd10a76199826e84ef00ac06880131c3a0a3413e8e6884eb00ac074801300ea3872134c2670182398473880131c3a0a4c1348e690666228a134c8cb04cf39c41338e6904ea09dc7398e790032022c735823d011a39dc01580cd2a92399c0078331018239840f080e9002638741348e6d028a41e4abe427784ea003c0018331018239840f0802b01d2004c70e8e7908ca4b6c03b4275818239840f0802b01d2004c70e806310b21dac73c826904ea39b49098e7284eb030473081e10026387401580e9019a032c00c8d3504d239b4737833b068e09b4733803f052611c488b426d846a2bea134c01307363872133c0c11cc239c40f0802b01d2004c70e81a985221952060c1a902b20302132c5f70b85030606081a9002638741328e69073e1c8c13a4265805603040848e65035209dc73a85471cfa076473c84bf1cf617e40098e1d08de4df413280e900c609a4136843914ce2e94496826684db2a5c5dd88eb04cf099c42c4269805603040848e651cf206a413b8e751cf617e42a3937d1cfa099429980e90026387403186310b7a39dc013826904da28d213bc265100a39e40d485330026387422c84bd0c7210b213ac265100a00ac0608e79035214cc06880131c3a34d41cf90630c62399c93b90cd0a8608b473a8b05253d099673d81a90056004c70e80c104ca39a41cf87230ed639e407480cd0196006469a846f06ae542c7338e7320c608d41a78afa84cb1dac0098e1d052200ac73c826381d2004c70e823fa30239ea060c02b002603020d4c019017e058c6af81a91cea18e411f8e6d05a2004c70e828d035239d400c80bf02c635a401580e9158a1d5a11fc019017e058c11f87431ce108fe0d48e75003202fc0b18d69066208fc7348639005603a40098e1d05ba042473281d71cf21164271423f803202fc69b8162835339e473d8019017e058c6b48331005603a406980131c3a34d423781a91cda04247328183068a0d041a4833d1cd239c4a4382dd03ae18c427142338ac2159c61e41a9802600ac17b80c19ada042a015c02b1aca09dc73a8233018213540d48e7c818309dc73a80131c3a00ac11f8e69051a08cc0608e6103c239c405f81db1cc6024403881e31cfa46d473f8e790da24a1c735826505a2359414e876b0ee642443f08763060634e431882ad1cce418422440c184ca39e413182771cea00ac11f8e6905a2004c70e828d003202fc0b18331053a1dac848826f04ea001c318956b22e239dc0608e72853b099473c82771cea004c70e802b047e39a41468d65055e01f4739844b07b21102132c2651ce208cc13b8e7500e202fc14e8e6103b6078c7318e7d012246d43d4429d9cf2098c13b8e75047e39a401580131c3a151c73d8e7d08de17cc14e881d1a81099611982771cea07840f2848a846739e413182771cea01c4015823f1cd20b440098e1d051a359405f82331cd6024c1328e73008211941579117119e1dac3b9808d002218c484888450fc239dcab5826f099e4a1c0738e7105de0ccc73f8e6f1cc226540b683931b2509961198e6b012639e413182771cea01c4015823f1cd20b440098e1d051a359403180bf07b20994404808d1cee133c94380e71ce20bbc73f82a30c62218c467844b202d0a8e11f8e690c6e23aa132c2331cd6024c73c82771cea01c401580bf05c60994221928701ce110473882ef10c5099617182771cea133c73b808d0546111431882648547004c70e80630056359411f8e6905a209dc73a84cf1cee0a3426a8e7d25921f6473c84d71cfe1b4418283b9046639ac05f8533054639c41758739249d0bae015823f1cd20b446b280131c3a018c13182771cea133c73b808d0f1a1fdc73c84d71cfe1b4435142a3805608fc73482d11aca004c70e806304c609dc73a84cf1cee02343c6884f09aa39f473c84d71cfe1cec9628e7a846739e413182771cea00ac11f8e6905a2004c70e828d1aca018c05f808b0466348c96a88090c621f5c426876f055e39cc1ec82e325ee110c73f80e50da241b415186a307720e3c8b78e7085c7004c70e802b047e39a4225829c855f01042328d4485430754732426584c600ac11f8e6905a2004c70e828d1aca018c13242639cf237fc73e802b047e39a41688d65002638741468263050a39c413b8e7500e2130425d8e7f1cee02548da426384ee39d400c80bf1ad2058c2a3826284ef39e4015823f1cd20b440098e1d051a359422c84bd0c721d5a11fc277047e0bcc73f802b1cf21b4417b80131c3a1b6c14c847114d909de11f82f31cfe00ac73c86d109820bac735808b05e239c416680d700de35940098e1d003202fc22582771cce08d415088111cea0abc73e82810c6210e413d81631cc207846d542af80263874031801903ca351c42c803910320f92150c0131c3a0a640154277807e0a4c03c876b0f9e268211fc23f1cf106a60d48e6e847f01bc01582f7017e2264073842f00263874238802b0da60a6417b823f1cea192421b86db14d908fe31880131c3a11c40158d65102239fc2698e772232203c3ba9592805700ac73641a98bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67c0f9858e873b0e741cf8a76877b025c15888f4876b478c220439f87de0e741f68a68873b4dec1f7439b86ca23da120c2bb04810d5e082862486a715b44198837100a1ed421480c5017608121a8c38b072e30ba1a4c469068b54c485c8c88868727bc83a9176868304443c8433d898a435a19cc1eb045603441d64333822e066a18bc11703ce066a184c10100af015c05743058d564802175c6950592134c978401380264e1c17586730cce341a175d3871a1a18849c394a485c738c479342d78d561d32151c6af23510a866068b68853b0cec13c930b15f50a1621c9308850316843054277844a182213ac09509a24ae2139c5b119d909be6788cd719e909b60f9948884cf1bbc37b835c84c73e9c3484255861e0f220b0c16108ca396a11fc6ed24a506f63c9813083531574a0c418986f22c42066c1f90bd903062488694817f12fc0f28858817b0bd495e40b9820601640588ffd215901d608b9542805703ec8e84019846a4b6412e94811231004e95892b326f23272008c6c909a61a52003c0110662062473480c11cc2001c015801320c6399c5e48de48027004c05e81bc8023062473480c11cc2004c70e80bd000e00ac0748019017e01d473682cf05a600447358e711cea08f422f9593035220543b54075831239a400380c11cc200ac03a8e71019a39ac5e48e67046a02e2066c0751ce2062473480cd018239840098e1d017a00ac0748019017e08f40d48e63223600e401f8e670576096a03ac02b1cf2062473480cd018239840098e1d000e031c06180e905c2256473f80750ed621a499241a9a58240d482f859f0a41062673780131c3a00ac07481891cce44143b687bd000e0b4473682dd1ce20efc0d48317055a08bc066803f04aa0b7c73f8961047e52ac1b687450e5908fe0608e610026387401580e90312399c882876b21221e6400382dd1ce2031c06180d31a6a0cc41a18339029609cc6fc83df0a6618c42248e748353004c70e80bd1cca00ac07481891cce44143ba8823000e0b5c73582dd1ce20b7c73f8e7905a239b406380d3017e34d4365868908e2221c2798e7d0be236543a493890bda0ce47454189800e0b4471740cd8056034c06880cb10f2001c0098e1d019a39c41698e6d1cf20e6c14e40bd800e00ac0848e6d05a639c41678e6b05aa39fc1688e69018e004c70e80111cea02f43b58d8b06a239ea05ec02b021239b40088e75000e0b4c73882d11cd235446bd4011800e0b4c73882cf1cd60b5473f82d11cd234cc7fb4007818200ac07480131c3a001c0c48011047e4a9425f84c1017a39f473f8e69050a39bc9a08e70802306a473680131c3a0a340088e68847f004c0d481bd821600aa008c1a91cda001c0098e1d00222b5a0d4c189000e03140608e61005603a406980d10196004c70e8c251cf239fc25f80bd1cfa39a47378d951ce2256c32a4189800e03140608e61005603a406980d10196004c70e83310352062473441a99cf202f662d8e750026387425f84c11cfa39fc3248280802308d401580d104fe309473c8e7f097a192473a40078022001c73480bd019b34cc0098e1d20ca09da05ec0c11cc206a415081a904c61dac40287cf0022001c73480bd047e39b40de834b06a6099c73a80cd1cce2684735823d059640d2066c02b254a034406680cb003234d411a826d1ce60e74226426780564a940608e6103c639f40ed8e630026387469a82811982192a0dec02b0352030473081db1cc600440038e69017a08fc73680e901a2004c70e8019017e06f47358d911af506f6960821d111106a60038e69017a0304730802b01d2004c70e80632132001401f875d1cce0cc413a40bd803202fc69a808d011239dc731905f0b0a1cda003c011018239840098e1d003206a41518e67000e1dc43db8e6f017a0ee41e08e6503aa535c84d81a3011206f205ec0131c3a02fc1518e67045e00ac07480d1002206a4003876b212209bc19882671cda364473582710182398405e8889262e076c73142a3835200440608e61005603a40098e1d04ce39b415183b9000e1dc43b982e30f6e1f84732830103aa0e1ca6b4007835200ac07480131c3a01d41318003000d0b8e1e08e6e8547099c73681a900220304730802b01a2004c70e80bf017a001c0f181d51cfa399495282630ed61dd48488823054639d46588e7f0e920eca151c02b018239840ea8e65254a078c73e81db1cc606a406980cd0196004c70e80191a6a330415182e31ce61b4c18442e380c20f6401b822d203209c42a2863122e10a8e01580c11cc2075473292a5002611c470e42638056030473081d51cca098c952400784ce39b40d480c11cc200ac07480d300263874031885910124264657876b2176001c299807d04e2112c2138631088e39d205ec0c11cc200ac07480131c3a022c04480bd1cd6398c99c907a84cf06a400880c11cc200ac07480131c3a042473281d520f639bc19883bf047e022c0448d1a847f0304730802b021239940ea8e7901d2004c70e806310b21dac11f41a98056034c06880cb12b500460608e61005603a40098e1d1ce2078400881a91cd100460608e610026387401580111cda0424732826720c6399c714829d802638748318277852e399a008c267002638740088293051a09dc73382351cd1004601580e9002638740608e611ce2) (ReplayFast.packedGroup 6 0x1ecc85287a710da46dc198956f1f4122760d2823501da010c44e890d01320eec15680191f692b6e56a853907763eba56bc2351e023c447438f0703a622741dd8f19137f425c7894347846a01ac44c805304c2231409181250812189c84489bf08ea0d841a3875b0c9628d496f8fa72a492b5678c85391fa1192eab79063058d0d1e0be86f9212e0d1c83193910c9622c61e688b089973c447da8faf1f72566429c84ca937f226411a805300d604744df489d834a010c8ab889c95a3010c0d592a092730f6c029806b046a3ae404a836105e64e647e589390812268a562d06305ca4e0c1b2817d21ea0f2a533c4c10da213ca265c4cb1c4d298604a84d3093221fc0374a3587fe024446281252819283e29c8e26925b08d475c832906c20984204892d12725492501c40904c1270e08d857b04c126fe46282609377014c13049b58a7238b24d1c05322950c6e08483c30635265e08d9294932b182c0f6860293234a546c4862c931b12b4914498980b2098243cc99106fa21e24c2c37b12ff0ddc4cf4965844a042a4b0ccb71a0633ac2ac8cd292b7187c153869092b338cc0a3495192a2076c0ea81e11e5125464a881d303ba3c124a8ceff1df1251603c87bf007a001a037c06f006e09fc13e85130af524e62698fa725de144c6df492daade4b7c39293069253144c093469781264e82306c089223d172629b87428b872dcc2dd8b52892f50e467e43b78b6616c464143b39fde3fcc9fb43578ad2159c56f426984d20212176c06b00a256fa11ec385070625fa110c133038d037e02a842081af061411080df05da0bd406b861d092e1a5a06bc1850442037c0b8817705da0bd4a9282e701ae05ac03583570d221a4c2c186f50dda187c30b81270e5e00dc04086d90025037e0b5817102ee04140f5806b076608ac1e180df28a6039a06fc06b01b212542e183b7047a165c26c86930d1e1bd4376861d024e037c1af423d892a1bcc28985110d661a5406fc23d1ff6037c02793e2876704140f5806b044e1724073860d0765172624a85c886af0bd4176923f0e6d088611086e7261d08860c2806b020a0d5c110859f1252025405e86908fab3f943678fb48443167c49481eb0b261654379869705ea02f43a487d504420eca494c0d9092a164c2ca91b50de61a5a1abc59f020a01ac0498357092a164c2ca91b50de61a3a2e4c5990b92164a46dc8db038d24860e381cf0b3e392247ad01d0e85236e98181a0919f022c16788089147228c79e88c49197134c97748c783e606723fac71f07b21fd422148c388124702460cb8b17d522f608290b491630db40be48af89a61262451c8a30c5122ae01980250281228e92382590c5d222679e9472910340ac6c4486990d22c4a43fc6f5065251ca43cc385137521a61ba8b2890c72fdc4da812b162d0b7660c837518ad0b6616e82d91ef120560f889429023231c4a2480d8d5657423fbd3c306ee0e144da47f58bc24a9a3f9c11f12511fc67f08fe31d9a397c24f8d4c833f067c2ca47e9872e430a3f1c39720991f7e5aa837717fd04f63848703176d04d609a813d006d1d4e0e987528fbb074ca9f434980820d22145c0fb0515091e07d82468fb31c34a15448f891e55d23ebc08b2b591f3607a95928f9713048a4478b81c21e2a3bfc1dd0efd1f26261931c8f8f12746be471388e21c4a1abc06b06ad1f1625e8e3c8b0302542c0437f855a0dfa3e1c6172b6d1f0607595768f7f00ecacb47bd85ce421a3ddc5352a751eb60d295328f570d94aa647058e521c123d4c59b24890c260e08308862f06e418b47a58e3e24e23d0c5031f2d06860f781a08f2301aca84478b874e51fa382c7030e091e26193943e8f0f19cc9f4476798f6321c2da8c848ec31a3c34a84d7273d1d7608092288eb704049b1426d8b1609b23abc05d209d1d4e07695da8e87076cac440b9858202e23a0c5a30c151c66158958c8e2700fc14b8d448d671bbc9c544518d6610dca12416188a20584389846908c23962389cfd708de394a0b0c1611fb11b2627b86f324f91ae62da87408d4f16a482443258e260c92351c3130db91a36818933c8d0f17748ed46558b661d02325c7171f564c2499382f32731191e041809f02151916240917108fd18f628292428c6704f4207852c8bdf0ff429445e98ad243f20b0c1611fb9061e67a81871405171639185528b87039c2ee86c11b0916f62ee91c48b0b1aec908454b8c22087c275c4090c51138e34a868f05de1b22107c20f0db913362d38528898f48b494a42f18c1e50d20b9c35d06be0bc40b9439f873e1d3a259c37715a10cbe3f4832e8913011c1fa9185013510be2b0933c87cf097487982608053136417a874907ce07e40e5842f00521224048949706ca0eda244c74907ce1364244860b0199122624486eb00520bd40fc874907ce072c21781cf0122136425989852366430484783bf2a0e3fec5ca44b3822e4322258c3771499122e1bb8a4889130f9c39b443ba8162e0a038cbe706ee2cea014c3e7039610bc1f3874903f2136401485ef11561cda014c07100de00a43a481f905ea162c1db8365079e4b445d19179061e4aa2217c2f50e9253a2213c4bd25550fbe0ea820487cf167c2d2938887cb1bd4194832728e50f8ea7e95bb0d71057e490926b02be4aba1cfc3cb079253fc3a6419f8332)) (q (ReplayFast.packedGroup 6 0x1c9445e87bd024a477419d834b078e4eb2092c7bd00d6014c11a836100de09a404280cb01a24b4c1b9864104c2061c392825b06d222f479c8403006e0bb4a068831024a3a944b689d10cf61aa44e747bd8f7a01ac029823506c201bc13480850196034496983730c8209840c388410e4a096c1b488bd1e7205d419d8afb0df2477409288311d4a1aa443189790cfe2802431c67d0cf225ea420c40517411ef61b48fcd06d2115c7e2436980de014c042837301a24b4c320823504d21c9406588bd06c201ac13081870f56192c1b481ff0482503419d83290c261cc40be8d89105e31ba1b4c06b00a608d41b0806f04d2021406580d125a61c941b9864101a622f40c387ab0c96098412d80cf0f7a0f7c37c82ed1fda05f41b48c6f0c1256f4a4d47bd86763f2c194873102fa184c94a8edd18dd1eae1a781590482372a1b9c23500a601bc134808501a20dcc969479b8b0e1344a69477f9c4e051a352ca67177e130416a86d10d49192e393855323261bdc28844dd8cd21372296ca79195a19c4654413d8e0e04f2289c4bb093e13b4868809c8a234f7ca7a418f8112063a037c23500de014c8e0826089cf0ddc51644dd98420ddc5be4347826a14b217ec1a3274d090637c81ff8a2607fa101cfbd0a1a4fca0ffc511006d07ee2b38a82830f014c130860f13a50516366896080df08d4037939112ba3e9c9b286db1a224b7ca92406f88ea08d4029806b068e09ec1b989a307fe1024530825b00de0afc8ca406f846a01ac44c89a3118a0434029834708ea0dcc13d83ff081229847e586410e4a0cc4318824108960d84037814502ee05d484b8a35024e080c4a8850f05fa07fc77b4145828a01bc11a806b1132268c462810d00a60d1c23a837304f60ffc2048a611f96190439283310c620904041836106ba46d4176820302fa02f436287bd1f663ebc4388fb6828b014c11a806b1132020c1a3847506e6268c462840d0c8225741f58361197609ec0a282f70e4a226435486bb25ea039c3d58cc3030e1dfc0fd8385071b2d64a8a8b8483ff3bcc77a84c303fd07ee620837d1695061e33d818706ee288c51995151449061e5288a432a2a29020a2c2f704f61c9444c92f501ce1eac66193e680df0d1c4d1806b1132020c120872500a611d41b983ff1f9601bc0bb835d0d7a02f2037c053046a01ac44c808304820d1c392847506e6268c1ff88c51f96096c156810d04f610245308641066218c42258361146a08840c386cb0da632ec176806f02fa2b1484b836512a21aec97a80e703f617942f8887909ce13741c6864b028a1e6c769464b8f46429440787b50c9608146e18f568f373c0c741804323fd0e3675289091d3607fc76781a51df5061e0358053046a0d1c44c89a307fe3f2c4628241030e270c0be4187846a01ac44c89a3118a08841a3895d081a020c120805308ea0dcc1ff8fcb04f618842258175212e0d9409389290a1e061a0ffca0f0289061e392863111321aa435d92f501ce07ec2f285f10efe3a9448488d3097a3bac29c8ecf10c61e6c1c6838f03fe061c77c479b917e1574620477f93820df44ce464b9f623d5479a8eb50bf21d4a265c55d0ace2a22101c24104063b521b9c235270a09821a3c235137611d411a806b04fa0bcc44c8627081223141a3864c83ff03ec279881d10322174340855d127a277449d81ff10b10d1e1208083046a014c1a3813304b6015c3254347868e53c2120c899046a014c03582412ade09f417995252295090613081511189080e11a8129068e09041b984cb00a6280c7808f111e3225447838ad7022206941dd80f929de0afc1018f0d0f661e9c8db44cb82d605dc7894373a1ea26fa120c129068e226423a844b046a014c035810725b2418c1728241003242743188261270a0ab41ff8409118a298408681511e3a3c0478d8f0d1d0e130c0d58dc3100e1e9c3bc91b724323c6478381eb07862bb486d42fd85fa01ac029823508ea22641a38a030896043c1b9906305ca0cc4130938510fe0ffc530835d02ee25447b18f5f136a3d821b9c631068e11d4225805300d60dcc0bb8ebf046a3f3426585391f85132e3bf84cb03563cea3bfc743129e3d02265c0430f361e8c3bc880f04b60ab404c80bb01de10b47d743739e5a3d8c7af8f5d1d463d640d5853901de0b4c3bf92cb1e9e130cab7892d1ec10bf60358053046a11d41a38a030c62112c0fe8951113a0dcc0e38e95127221b456a890d04062b6c265950d12e23b0c7d6879b05fa210256ac10f089608d483182e500320cc413082ad07fe4e1490e8a611d8e26d47644939868e3a540fe847500a601ac56b8f011e363a1c78c90630482044403480ed125a3c3484584c31e390dce0298347113a07f411a8a03213a53bc90382bf0346072449c85a50b523c047888f191e1a1cb436e83cd07760dcc4b08bdd0cf628f249cc44b08ea18c40298347113a427448681fd12a221b41018adb099654347a08fd10f46416440785752a6a10b47e984b925e121b60fe89510f6a21b48528ad529b1243605d80f91f5e14e471395988997043c0298347113a07f44a8863108ea112c1dd8adb1e6e3ebc2658b1512720e2c7168fb290db043c3da87b3214a1e9c436959906623d0cab791b71f3d22760fe89511faa3c7c7a2810f034a2274765909d1f6a0eec07c82030f6a) (q (ReplayFast.packedGroup 6 0x4c9c03086fd1132056414e86130a06567c4f489dd0bd607e412a429d8d8e2e9c44c8919264e018420189dd0dfa183c2098019043e056412a857b0a22265c21f86b50cc605ec9e3808484ab0564392925d053a0d8a00cc919264e018430787251132006412a834b8c26511c13c8bb684ab186448c932700c21c9420d926107b24c242bd834b06760954a41461992324c9c030860f0e4a100ca23827929a9006699383650e4a226448c80610c321b7491e801887571c841d58ad6978f0dd41be8b1297530ff409b4761aad61d8252bc89913721b72363c6c705bb2ea45e38a570cd20b725e3c65b0cea3a425dfc38114b12bc62b38af12ad92eee32d8675291e2a062b38a808b2b089c2ca860909b21b52578c66914fd28265048af092a3254454a46c797521b1c91e8aa895f3199c6854497892e33ba578caa30cd2342a554ca050cea19a45788b749413196c33a8aa892a319a467b47878f0e25443c38af914d119ae11382808b2b22644b8866b01cd067e282859b033e045c2ca46e3913225c437180e6940b28141bb83831411281650d837914092ede37f892715552ea636386a90daa1b1a037c06f08f5191e3f280e71372191a101d0d504052e8e392836323de054428a4b69a93232f2358ca7b0ac229f2326c6b728b9080e44c82770daa3b7c5b440818e4a226421c81590b9e4fec7de91930a1e142c32686b1174642fc13c81ed040602045e9847d027236225d0c07b2b9128961be8a2497370f64a224b978bda07cc2ca4b918e4a511c5d1850707b24a0a5c7c2c513120b1a326c6f30a7e19325c5c01b1eb52dde7b5852a96e71c0c2d990328a5f1d5c2974b698d6a039a5b0c97906f629325afc6df09b24ba25acc4d905d2039a363c6c70e5218ec33a866d096124261b2890895f7089405e45cf82b222647de84390de64fec5d185d10b9e09ec073808328d52bbe57d8aee96ab16643054b5196f62cee1bb8c1e9673526c13b4329865253ca58ec27917451b1e58e90e716ed1b1636386c501cd2c7633d872914920ddc31d439f874a0e7a58dc3a301cd2c562da85610ed12b1667c867b152926a62868ac492bb30a449cc95d127219d44d4495d92ba2f923b3c7670b6616ec63e4b07815616ac0e54b05aade5312460c6bd0d7e039a1a8c8c1172e23041a88bca918323041c58b8b17512bee2ea8e928d0f15843434af98cd2323a1cfc72106ca0e7a577d5cd01cd2bb6068900895d317840734ae38216298251fc377147d2b6e56d8ae3093e127475d4ae39f7e128c75e4adb9d7e3f242508fc08eb31d645304ad78baa1d3a56ac74f28ae1d324e3ce4907991a36081831c87c71e941f1467793961a344e342d78b4a0b5a321c6770c851eae33b87aa8d2f19dc34b464b8cee192a120c677048107fe33b81fe8a2319dc28843478cee0d1a101c67704051d5e33b8756826b19dc09a48a38cee228a3b0c6770ec1222633b8888873f19dc1cf420f8cee083a1f2c67707c909d633b8274853b19dc14e4ac78cee4dc2562c6772925057e33b815e8c3319dc30c42a38cee0a8a1f1c67707c52ace33b9548817b19dc05e488f8cee223a229c67708a52aae33b940c954f19dc92349378cee24da53cc6771dd929be33b9550866f19dc19b4a6b8cee541a530c67729f928d633b9500941f19dca7f47e58cee1f92501c6771d7127a633b94e4826f19dc09b49dd8cee3f2a4e8c677292d273e33b9250918b19dc46246258cee18924e0c677257526fe33b9286937719dc95f49b98cee44d24d1c677245d263e33b91b492e319dc81b493b8cee4052073c67701cd00de33b8036924f19dc7f6490f8c3a51f2343c5b10d190dae48789b9070a2c7216bc6772951004e009898f1275004e9d6836b002619dc2cf86ab124e1cdc372868705ae53f418986d886d725c41b5826892e309a449d80130df60dd41bd930f137124ee49d8be517d2257633a8a3e8027267400989711346263c4ae49b5861e4b924aec01312e225744d1cffd00364b924cec9a3133926a61bb8a1e93470de41bb8ab2933b2b1c1c18b0692e309a437d80131ffa25c44c7c377131d25c637d8ffd12bb26a41c28b06859302ac1644013ab8e004a4a8c6750cb629aa49dc36b2759004e88180132b7a15542c2493986ee2ce2496c67703fe552c01b49298cee4382486c561206524261d288f68b9716642e58602899b1aec746433f867e55ba200c40109990f4e1e983f48cef546433b4287850e348246ec5ad0e6d234e2cc8736917f166c936487f822621fa44ec4bd085121fe2ba818c90f302ac165487185223df2415c56710564f523b2c55d0ec921b60ec82048cef4ccc46e466b84460f3a32ec65d0cd6342433b8c988cd719ac32f8c928cbb29bc550865d154d218e37a86f10dee194ca428e9c9083185411a862a87c70f8ca7e92008f7b2b8c574855d15c9190e8da82750d1d190624f88668b870144042441da282450a1b9c9e913c616ec4f943698d9a1b4c7dd42ed96a2170c5af426984d2528c9bf8c910cfe2a7a134c269193a565455542698cde4dfc3388a6e824b0494795932708390496993841e80d701ac029823506c201bc04282690196034406992d3024a190c0c383d91f961444220412580de014c11a826912ba01ac029823506c201bc13480850196034496983730c82401c13081871082) (ReplayFast.packedGroup 6 0x5242d0861304aa0dac79e8927026a344a1b5c01921da1b740a485a10cd640e430543118b9a181a12ac021082e095430986fd113218a437986ed0a5d0526363801906be3cf49af923d0dba0c443b3825902922e9c8158a0323290d7e502867f1339098e44c864508fe034c3b04245a5be098a0b9c8c502ab2a9c3144081881a3e6200cc1730ece055404086c7048a00621aec6ad25dd091644c824511462ebc95b90f1054a330c36d86ad0c8d091650286b71575083e39386fd113218448e08cbb11121be4208907f21de56d4269869083cf19a4652417382aa1b1c00c86a30ece0204461889907ca0d941cd8219139248f410783890e0a48b453983eb081a1b5449081e70d3204a476d924d104e148c52f415580321b1c0aa815f881a131a0aac15501020064363817303ce1c9c0ac815f26b2091447041e783ce159c2ae8cdb0cd22a220afc0810d8e0064461889907ca1bf4393815912262e9c20883ff0c4e27a41af88a31e7a0d74287815f268e07e42f5424581ca22641f2843525a64feca74934682e72e9c36387670c4e0554040801911320dac45183a30e0a0fac28a8173048a297c58a869929ce1a4228ac72b10ea209c81689a716460dd4586435da5a64b7c96c835c87471bf43088cba86d705544c0435f87fe104444c86fd1226189c4f492ef20fd091665f866914f905ce65a866914f5055604080190d8e0d94107840d0d8e020400c8365247a22641f289c902aa1ef40b981e78d620f0c3348377169105ce2b38387082905563638019118602041b2820f082205cc31581e7247a48b40aa819911321a8c37e82450dde0d7c36a893b09a6165c46e435f8d8e020400c8365041e10440b9862b03ce055435188991f2a039a0aac365074605541ac4245810200643638365041e10440b9862b03ce48f412d83eb11320f944e487050dfa0d6c1c490190daa1a6427b8edb190233443348a8682e722640b98151154d083e91e86a311320f9437e86290c5e1bcc376861502e6510c10783a1239e1b5426b847a81030064363860f06be246439293270702114444c80810fca0dac46282451e4d0f0e5f7856117e10dae0998eb286bf1c9435a827b0c9d049e5e88b2281031b1c00c83c32a220204093823306be0daa1c0c47500d64c221b5c6c72a2226f21afc56707021052119c233188a157461f42ed82a21c941af806b138605fa093c6c70032114448c88c311320f9439286fd0c1e104428a8f3d04824bbca8880810bca0ab41e1932707fe112c55584f706d61a649c284750c321b6c09382c106fa0bb43f84619a0a221d441386c9137915ee0a8835f00d613ec0bf45158d8e00641e18980882b225c4ec43c392321044228932711320f94351923d0dc6096c1d18155108257221b5c3eb06d6049c1be8b4f0eca2d721b5d0510ed221d49378b6c824f27141c28b3080330064093836b0d8d0d760689421058d049e09380190d8e087c44c8365247a10540a883c304aa131c030862721de0d7428a81830dba0c2caa78dd286bb1b1c10f8019024e10540a883c304aa0d9426386270dfa14940b2835c898f184c44c86290de618541a343c382a2498491e857b20c2131ca4183c3234618a21e1c3650dfa226437686150f220f0a2bdc3650c5e18ac76094e111021bd437680550787083c1e18182882b0d9437e841502e618a4315857b0a4e1cda0b9c6f502e510561b2923d082a18bc760888100aa05fa20ac4c70af50d768cd83ca84ff292c1bd897684ab2264317862b082e2a9a107c35b04fe0c2c1e441e790823e9c91d825a82e71bb41ae41278ece1454363821f174e10540b9876706ca100c44c812702a229c401b41278e521b1c10f801904aa104c5d3841502e61d9c10783650c32226420189dd18de05ec57692d3024e1bbc1b1838903d63b6c9c9941c824f05cc1b287290d8e087c00c825508262e9c20a820f02f62bb4637861920a221cc7f888990806277445e8f3d006e049c0f39263033922f696786dc8ecf244c363420f8e5231bc30c905110ea209ca5383eb025205d4812852314c619a463a417391321b1c5d38403082a277400c8255294e104c10f81730c4e083c3b38151006e264412b88410a2a060c57690390e7a40945328a6312da496c50f4767913227740b9857b0826131c79e87670302021403580d1019e50423b3caed04fe198c1ac41738dfa226431589cf0de61bb40a88172841f083c28ad0070db9083e39486c7043e2e9c20a8899080648f412a8413098e15ec12d922d00321864a538c6f0dfa060c28a86ef204a083c7e78ad70ecd145680c90410a2915ee0bf88bd02f90d761af857b06b92e9e8e086c695af1674902859087870f0c36e44139132184c209927b0c52185409a4a7184ae26024e4d4d110822e5212ac0190d8e09541b5c21f06d619fc3338bbf12ed223e1c28b368c3333a4538425584aa1054201836502b222644ee888f172a15ee42094ce84ab0d94317862904761bd4a6840198d8e087c48c932704aa00641a5c0610c1e1c9444c834b00c2183c39286fd11324cec20d926107b24c24035857b201a1eac19d817e80331c9412a86c712324c9c3078403288e01ac37e8061113209e401b84fb0032087c7598619132f034c071822a8c331b1c48c840304aa11043549384853b0bb41c289c884ab1c94363860f1232)))) (q (q (ReplayFast.packedGroup 6 0x764015426583b2099200ec023003917be25e91ac8bd70764ad7435795c22b741ab856b15c9105620a85670ac2275a037ca050cf601ba2e7d2010bc229821b4c3690fa9165e610865b1835165652686751835161e2c38bdb1659161e1ba8f228b072f1c5eb8377165115ee13c946d28e10c7e160831e8a5f331c33a8a82892f125c330867b12ed13760b8860a84f709ec26e897c8a2b142ca1444f79452159c51144dd86f2262a265c5670aba2d4a263c96909630dec50d449792f219a44fe445380322f0433a8a3a88a30e141bb89b0887f2dbc2b38b4a887b1c1c3848bb4886b10e479e860f28de09e2201c52b0bde04d21e4ccd5092d0ec62f1916287370ddc1be8bd6871b22644dc8452870f1f6c4b943818dd6218a1b5cf6f0bcd0d6ea118b6886530ca4524865b14950ca633a866918310c465dd872915e2523c4a842ed82ae3ef20fac1f903ea153a131c26316260de455c429d8d6e0dfc7c98ab0842b0854188428581fa1a9213dc38706f62aba13cc7230509067e0cf927280df01bc55e8379162d09de09a925e84cf43645b241ff911e272a0cbc1ff032e48aa131c37707062b3212dcac70c9d0956515838512e909061e483cb042225c209bc405026d05b6a9291950d8212620adc15b02d905e653594fa8033226400c839f02f2090412a8375143619ec58b4255943a19ec596424186fa2e22107c05900ba073a101caef0ba6180a0bcd5c7003105b6a2c843482b70df41cd867b0cd2317205ec1ff0b1d01be1c18ace80330064363806f017a056c0e18957081a4a0c317823f0dee1204035816710c9056e3638019017a01bc0ad860f11324704a888613172209e4101415b8b421b1c37e889924ce140c3d081c32506183c2028aaa817b01bc00c80bd02b619a433d8b7d070a27f4947948a82b705b4363860f017a19ec00c862907d6056c1c68b4a82b71b1c99380bd0cf600640b694b302f2056c1b2820f04820d949ff4241803215741be8c46841f2264363860f0c524c9c03083ff0cf61bf455584f727fe1cac43a882724f905e605e86c70c1e18a41f5867b003205b433f8c7718fe545464f416d80de1b1c0ac85cf0c1e1bf444c93270c5201840bc8f3d04c502f600c80bd086a083c00c80bd00de4a3c133414986ee290205ec89902921b1c48c83ff053a01844ee87250702183c03786fd02b6281479e8889048205b41098aab017a11fa0b6c725070201844e18eb2817b173c59c8725113210dc1d880e704f6193c13b860902da02f41b1415b80de2264363891907fe01844ee860f02b63cf4176888882b7226448c83ff00c227749f8860f0e4a1bf412d8841087e056c984835b20fe47bc57d84990b0e18220a4c01902920d941b541798c1e18a403087250dfa2264830948304b6210421f815b2612511c9a38afb23de14fc3044149853a1b1c307862900c20064a2d872502923cf40bc841b07b24c24035801928b601bc36386fd0652095411393dd07950ca6417888082f3226403086c708062774392803702a20ca4035806f003210f40bc822704a910f603089c28293183c31480610e4a4184a41814886d7516c12ac37d04aa19e452d420f86fa0e6a037c01900de083c1b54435945a198451741fb886a07ec3308a81152d07ee0fd8a98886b19ec3348cff0ace33321cdc39b14b50ed6206862e8747038406783188737198452c436b803201bc1af86611d210d7e2588a2e84ff083c133cb610cc209fa107c67b09b9070e0e18729265629b43348c96838719fc33c8667154901be36381c302be006436381c300de0d3c107860f0e4a099c1c0862a869f32dc33d834b89961ac2133c8990d8e070c107841107fe2774037860f0e4a1bf41a593090c9e1a6435f834f1e7a2224120826723e22e8c1b286631d650d3e363860f0e4a0d2c327820f0386104444c83ff13ba1bf498491ef086e4fc483f84990b061cda1a5c8990d8e070c107841107fe27749f8860f0e4a1bf413c827b006e090423f84fb086e3acc3f288dc84cf1c94363860f0dfa070c107841107fe226401b84fb15564fc44ee824102a20064037817d04ce07f41c4834b1db60d3c1be8a330cf62e121a7cc49189a1a1c62a434b8e6e0cee10c85ac853b4c9c363420f92321b1a037c60f0e4a226421c930904f201bc1d188c480df01bc31641c38d8e183c44c835f1e7a18a40e186130405070e1a7835f0d8e183c31582590c523cf439286fd11320a7420183d906964c2403591dd0f560cec10781810386492214ec729069e31bc363860f06be18a431582590032516c79e87250dfa2264a2380370836277403582410af60d9455584fb1ffe3acc0fe8997076a409414e83850ced0d3e0ac835f0d8e183c31582591e7a1bf444c82638c9610f41d1803684ab294c33d8c2c841f0cec1a7817e8407183c20b8bb682b7183c3928841087e135c984414984b621045ca94468033056c36380190292226410788a307461b540198d970dba11dc3568a57132a3b7c48988c9057646520adc6c700320524107889911461b541f289190e4a4c9c228838114ae056ca35820303f22e8423f420f8d8e052487686dd11320f9412a83151eb6041c1ca8611122613ac107826284ab1b1c00c814921da1a8c461825501c60d942ca4255a1da22640738215122641fc83094c30931052600c86c71132) (ReplayFast.packedGroup 6 0x92c56c43c991460f246724aa584ba08dca4091c09537151429f9018952f2a14a4f936a889b128c802844c875b034406783ac950f03bc4674a858976127485044c98f32201429d84c9271e4d52541c04100ee251c0798f4a91470f2445141eb83d607b49e04a6f81c2033c18e4a6781ca448a3f9c28f1c95008601087f2945b042418e48818b3e22024f0cf8309923e2a2e2c43902b217124dec5e70e95261e2d989e08c5b185412b862c92f716cc8259042826704cc115492787d6470243cc5b50bf64a443854245846a0912288c6290c5601842884829937a25ea3f8cae70256261a379d31f119a0fac24188288147028c08546b996ee21e231ecb830cb22dfa259c98516320e144db437989662afc1bc8b1889670e0c25944e989d21ae22ddcb7127762d32207c7f11a0616ec64e424d8c420932175c2a7032907362d4813b1f3218f4921840f0de6142449381cd05d504fe052813e90f32ea453740a78652139c4bc8621145a02ac43c80a707cd28b600d8ffc8fcb185c3f240a78b56029c9e6470d8c2e2304a3144e389c61a3a28dc3f30a364f520cac59f032a1c3250eca670651139e33a866d06bd0ca633a865b0c4228741ca84e70651287633a866d0e521884a4e863a911f411c4bc46bb89aa135c3a846578cae223c77e465783b6077c78b43c38786132a151c2a30da907360e682bf0d2a1a4426994d2891f00d49ec448d84ba284a0cbc98b09190306ae1956f0f8502a630b859d01521244247921101820a9c01b81971d56230225ac6170d76570c21c956f0cad102e3fc915e815302a420584b492f318844bc49e18b6a27824d9c5b5273925e64bc837d277225e64bc83850cea287433a865b14fa1ca431d8a2d04b925e653e865b0cda19d44b4837712f24ebc4d986a924760972540cbb5246a2ee2524c67b149129f650993ae94e3177424a8d8494a727b41c28b6a8c971ca4325867315f118760ab8a5283132b2c0c441978042065a249c61d09251006283840082f3032c0bc4a6da48631ba496c0fb172518661ea8618832f03540cb470d8b2624b235cc70d0d7102e666780b88397072c0e781171c9129563778a54934f1ca400c95c71a22269c35d89998c2e55bc348445188a2266252bc37b12d109ee1c2827a9427284c52b8a678cda19d491e835e94af244c5098a57247a122c532c67b21cd298e354923a94af295c50989130e52196c33a863b145b48ec3548a2c94bf5074ad44a579426244c3948a2b0c7619a491d86a916e9284e4898a5714261ca41ca83830c75284e1ca8a11942219b45094a11942219ec5794a5b8ad650ea52cc2d52959295e4898aa894a7176c2a7496581062592526d5d7237d164e04880950b2528ee7d293ae945f3b442828aaa817b280c05e451381e2144a505c503068d28061bb8be286bb184434a835d2a4904fe2d48021027e07324fec5a928650eae1d292e916be0eac0bc898a826f4f2c09b49f1a05a300a4f2c4e916e50f0e1bb83c293af0ddc564426784ce2d2a4b5cab506f22c3a0c4c189156d09ee1bb896a847b08f413d49cf8422088c4dc49cb8a1e1c7c625941293931aa479395a32ade155432849c5aa4a496415580e525dd0bae15382ea938705c423f49bd8ce228024dcd5d3131526c60679454935305dc30549a78f862b0a4cbd56b1b2e1a4a4cacc1517f21564602498b8d861b040734981950a33243388cd2863f016418f497d874e5412470c71d0d7623842c249778e3a1aec2c284cd0e9a13441d485e692e7293c613867118392386470873692db506c664434b86962a6c54885591509255e3f5832492a727c44ef855913c9254657183cc8f171e2c95a494b82da0f6c8ca4941aaaa1d2a49dc6910d26187424c49338bbe064a249c493117b1b0434740db807e036a23ec4992b0622f20b0c47d02c2004a494c3ed07e22752490d40f29d21642470c57f0e95138e26c84e287870f0c2ae856717f9165e797859691bb1aa430b94629187156c4ef48bfa0aa4f4a1c7c38f072e0e4c5e6438f971a0e3c5cc464b9936328432d864a8fe33f9c3f847ababba0a8c3d548bd8d821d42451d0dd19e5225e499894112a615644a5488f83c63cfa440cc710b2121962aa847684df1b4c137486389a21d2a3d0c7a108e6119c2368e54908f3da44d480368847108c97b92588feb4bbc27147f38066107a3d0c7a108c611ac72e47f1993a31ac2728c8a8fcb1aa4ad18b051e4d1f6e009949a8fab1f5431b86391f8d1f567c186351f191ef617782aa8f571a44349809512511e867ed84711cad1e1e02f841e8ecf03b484042b39ece3aa41598f788ecb00f401d80068e8f03cc10442738e8e0f32137c27304dd16ee2708cac84df337468285bb04dd09ce66b827304dd105e20b813f117d1d860478ee88e4b3ce416547199e7238fa382cb1f06ee2f32371d40316491b2607b80768997132c5a18561168909365058e37049a2ac235bc5e315d11ad604f80e68d6303eca2542158b32085232ec7870cb91ab60788ad08d4b03f453346878fea529a33bc0eb0e31099625f8264803b08d400e45ef81f617ba2f5c0fb0bd5109e07984268cd707c40ce46638ba23b7a18dc2e70635123e2ce848e8c97004c64a4647869a1fca175c2eb0d21186625d95588c2701946bc43bd83be211a17bc2f70779181e07c8d728057)) (q (ReplayFast.packedGroup 6 0x81e25e80690bf21ebc84a879d104603243d8824705f6081a543cf87097a04147a480ff1d523e240138ae10bde207440d90b110261de49a48eef0a76002421489d18a7226fe0b38f0a8a7703fc75481051e924d2477780e9019e026c29d81a3034e15d4495c3331e65219e0828f4901fe3aa47c384a30bde207485887ff2a7254ac78581671ddd1efe57087c10eda1de415c886681b73dec7b380db21c64cfa34fcf330b1b56147c2453b81d2033c9a4809b0f922b72226c5332a69110e3698f86845303fc1f581011e92040c7bd8f8715c2034c06780cb08f61cf4369807113a208a215ac4c1156d06865708f8701d21efc3699292804f009c7c380c39f1617cc7c440279f16030c7c180271d5206847a4810502120ad44958f84856b041471f81091ef6110c7c384bf15c203a415a84ed10361de454e8866856b04247bd81051c7e3e1c25f8ae109461a2c7c08f79056a26fc3e942b585620b3c034829f134208b47b38ab3056a2a1c0ef81e31e66047478542b58ede1efa0dac1651e15068604380691f0e12fc57080e903b206844968809151638fc08386d31ef506862218f87097e2b840da8e3f020e3dec1678f790f1a207440d90b110261a2c7c283d7093e54d419e84850a763ccc2ba81a11e1506d62218f87097e2b84074803b15161dec40e84ed093e3e143458f79056a06d404c44439f0e12fc57080e91f1a110c7bd81071c7e11347c2849f0d3e13b2226cf8d08863dec0838e3f02123d240348ae11f0e163422688870d3f2a2c40e444d88863dec0848f4903b2041c71f8f87097e2b8407480d30d3a1a7c2268f811516207442484ed0b82126c2ba92ee95172b844dfc76f0f81163671f8f49010e3e1c570802b0ed61f02221c08700d23e1c57082d50da21a94496881d1e921dbc0828a8a804f030c7c18f8b08863e1407f8e3f1f0e3e2c12f80271f01097e542881b10261f1a013cf85011a04047a481031ef601a47c38ae1004e3de416786d31259009e02d8f8502023d240818f7b01fe3e1c01380db057e41fc12f40db9c7e2d8c06d8f66804f07640348f87097e2b84074876b0ee21dd401387b710462b34279444382063dec7c384bf15c2110c6a0457780123222221c1011e9203fc71f8f8715c203a42bb8ac081873e2c56584431f0a030c7548577820615da061cf8b1596110c7c280c31c7e041c2bbc5771ef5030e2218f850aee3dec08480c28aef0b541678a951f19030e2218f8501863e1c25f8ae101d2373c7a485770ed61dc43ba88450f6e208c27684f3093615542ba85bf0b8214cc34f956b1f1a47bc7c4858d2a62069c799457795c21f02221cf87097e2b8456b881d10361dbc409877908863dec081810715163aa2221cae11f0e373c16982d5059e3dfc7c68f7915c63aa424f933f1ece08dc2bb8f8100c21efc71f8105088626fc7a44577a6d6461c2ba8577034619ac799444381a6032c1ec8475006e110c80f863f09f51efe14c87be95c72b8407f87cd1c7d2b5e5708f8701d213b424f8ea9020635047bd4acb9f0e3e2c25f8ae1001a3aa407f810302023dec6a08e3f1e923e1c57080e91583018c40e88190ede00ac00180768f1b2b846a08f86801b3e1c7c584bf15c203a4043800d1e1601940f188590f1a206442784ed0936127c7c285550aea16fc534c5371f1100367c38f8b097e2b8407480d301a2032c0068f49020a374c71f8f7b007629a4698807894d329a471f492b9c7e00ec7bd8f87097e2b84068849f0a264be415682b115962d8a006c0871f0e3e2c25f892b0a662b043fc802b001a2b5c7c2849f090d2b5e0318e3f0106405a560cae11f0e03a43b5881909da128c24f8f811f0a405c23a95771c7d24ae7c581d9010e3e1c25f8ae101d224ac42c8ac1103215d4276849b093e2b5a495c1fd15c2018c71f80830c1224aa570cf8708da3e2256eceef15b32b247c24ad78aaa3e12568c1b121065432567cf8708ae3e0a566c2fb04112b2e95a8f789593068c0d38f33022e4d72563d3a71e652a7e6a68a9d85622a563458f789527451c7bf4a8b8f8238fa53bc58b034129a614c8f7a937f4d247774841908251b21d6c3ad137d233640c87b101ea17e410482ff26ed22ee24888cc85d70b2c16280a505d5222e05282ca90ef4f245c1485188de4be22a5c54b06ba470212ac255152a2a2c45d88510ac215642af8aa114fe29a49fc81cc90a32a7c54a8a8b1116214c42a8851107e21dc7f887d928ea1a6454e921109063fa4549859f22fe4cf4550488b953e2a5454585b5158e4e7453b888b0fb251d434c8a9d2422120c2488a930a021b3492b488b95422a2c54a888b10ee10ba563ca9f152a2a2c2da88bb27f229dc9ce85590abe29fc0e68a689587229c4604abfa37a1b7255ec535089e1eec40588390ae12aee2c595548c7b18f45bc4ab9811646ea014d01300512ade36684ee956b1ecc3d387b5214a044c3a1818d0a6615d42f247f18fe22afa552caa50c55285650a8ab515fa50f455f4ab595422bf457a4ab183f226fa2abc70f066a155c8264765966a0ddc5f0445988b21d9251dc09527d628ec24c89b781a6038c151497f84b2095c01b495392fe26da3b2c76500ed105620a8952947728ec37e930f247a08f2557d4cb14612aae37c901902462aca554c0f300f9228e08a83df0ead09361268e371652) (q (ReplayFast.packedGroup 6 0x3dec54581031d51036e06d8f810196034c06889c11ef6033c4d18ea9020a38fc01386f10dee2b847c38dcf0f821dac3e787bf0936127c7c283db15763ccc023886f03563bbc08c805f006e1d5c1218f6713423de20d0c2ad056e0ac47b38f7904720aaa06dc0cf01a2034c4d18ea91f0e128c06589c11ef604143df8e3e818b15d406d4047804e1bc437b80d11b9e081a001c0271f0e14cc0018f81008e38fc4a3876b0ee21dd440287990ff21edc41187c51f06151c7c48f0b03421d0c7bf8f33129e07840918eef018a3d240e8c3170aea162c06dd36b1f0903162fc93ab150a068c9d38f84808f000c7c0853315c23e1c07480ff020a011c7548f491f06151c7c48f0b0bf207545688eef00a203143bd877d214a20dc3db87430ada0fbc799851703464efa062cf87230e068c0d3927f1e65011e0018f8101fe3aa40238f87094614cc3e2880710261de429d40038a663e1c00180c7018a12f425d8f831f0a151c7c48f0b01b60d640e88f7f07b22b847c38107020a11d47bd83c71e9253041dd86d306a2240c61641d1804e1bc437b8ae11f0e034c06780d10196373c71f81d11e92268c4e08ea91ef61cf401d86d3262a081e15682b125ae3de20e8ce3f1f0e17e40d7876b0ee21e643db886b0e864eac08682fd1e6506be71f8ae10f822aa475481030e79036e7c38003097a3e0c2a38f0b1f1213047c6853315c203a41038e3f01b606847a487a3214a17e441d87b50ae24cbc00c81d080073e2400181af040f009c37886f715c23e1c0658107020a01547bd8f490bf2081c2a983d908ea2774a6090670c621ce43a482851f19081e0828f4901fe3aa40838f7b00aa14cc01386f10dee2b847c380d10196373c1a6811f0a8e3e0c04181671dde06c402189551f0a0f6c501879104860bdc161906715be0b5c4c141af800614cc0138ae11f0e033c71f80db1e9217e40d78f0b069a047c2a381831f06017c89987b7107215b428b820703a63ccc9768c06840f45d44f741af9f0e036c7a485f901d2075470a81a181b63d240ea8533004e2b847c380e9139a21ac3a18331000a3ccc85383b90299036e299802715c2034c06780d113463aa43e0876b0f32036c78587431e662054603821d0bb2503a06dc027069a089411182170671000e29980270dea1bc437b8ae11f0e034c06880cb1b9e3dfc0018ea903423d2408289c11c7e3dec16981af03ba07847998f0b0a8e3e0c3e0876b100a2274a9a83d11f0a2aec555849b01b506be71f803b1ef6021c57080e90532445a0d0cf7f03fa068471f8107078e3e240d08e3f020e3dec1dd82d303ae000c7548ae11f0e17e404387671246259448f41a183ae000c75480870a662b847c380e900c600ec7c485f9029a32243b587710f3221643db83910ea64eac0a58f3303464814785400395c23e1c07480ff0206040471f8f7b1e920eec0eb8f89215605340018684829b17e4a8d40279f0e009c0a681a11b9e130425e84bb1f1a3e0c7c2853f0a8a3b9a0d0c1a11d523e241038e3f02023d247c385f902063dec0d786d319cd06be0a68533035e3e040d08ea902023d241038e3f004e3e1c0658dcf000a00f401f8eef1ece0d547c184271e1615242a088a286ab053429981a11d5204047a48103040e38fc0138ae101d2151c785873d03aa25620a6c1af1f023e241038e3f03423aa40808f491f0e17e40818f7b00c6009c57080e9019e032c6e7858d1f0612f40a68f8d05aa1b44352828b19ce20647858003007a00fc3038859234a3bbc7b38f7f03a604541aa8f3307be1d5c2c48074829b3e1c2c68f83097a06847548f89040e38fc0808f4902063dec0138ae1029a322455480030d0a1a0c7bf468580c6075c30388cc829b3e1c0d08ea91f1204047a485f902063dec01380e90ee21edc341814d1efd1a0e069874905362d54066458d835e3e047c482071c7e068475481011e923e1c2fc81031ef6009c57083d923a618c439e86d30f9a1dcc3ba87e110be208c44186830d0a1a947bf8019143a3e343a494aa835f3e241038e3f03423aa40808f491f0e17e40818f7b004e2b841f5822915061dc43ba87b710461a945428f8d1f0a1e34062874707720eec7bf874929564e042409016834306bc06580d3004e03442c68f4913823dec1038e3f1f122b847c387c11a9a1dd415888231ef244447c6868b03420ae625d8f84835f032c069802701a216347a489c11ef6081c71f8ae11f0e126c24f84a31f0a3e041ed8abb1e660ae40d7886e8f5f373c39b458d840e38fc01d8f89004e2b847c385f919121db43b887750ef21edc41187531e661ebc7c088670936127c2c6486795c23e1c07480cf2692026c2768eef09762b623d7c2071c7e3e2401d8ae119121dd4411876d0ef23e1c2fc8027019e128c8c38a8526922b7236dcac91ddd081e7c4802715c23e1c07480cf01fe04147548f490bf2081c7c084a30db6068c0d881a71dde3ccc564833308173e142ba84bb08164daa36dc0ff1d523e1c1038f8109463e240828f490bf22b8407491870efa1e043db882309da03144f74207840e3e0c0838f7b004e2b847c380d31b9e0f6423a94c1088214fc8f786d30db601c2103c0ff1d52021c0828f49020e3dec7c480271f0e03a44338f81150e126c24f8f8507b6560c55d85751e66069c0e982070f5a06347778113137d) (ReplayFast.packedGroup 6 0x17e42f98f491f162aec09acf3302ca1d0c785411f88963e247c385170006226409d811f235e4b8c02b8ea9034210c409a81e710721dc43e08e3f08ea05c493c8f490bf2057c0d741e78a66373c2b6856f0be629f454d8f8a83433e1c001813b235e015c75480f125c6140c2258f890a2e3e0c23b847f097a10340b881671e923c2c7de85f91a2255e436588370341047e09d844b1f123e1c28b8003023e3e0c23b847f097a101c206922902e2059c7548f491e1603c42fc85392af2336454488370ce2068640e84f2823f1ccc0af813b11323e247c3811f1f02120493c81711e9217e40d08433026a06bc2d387ef0dde12bc17187c31c6212dc2f29305215a3e2c1378f7a835f481c2aa8adb194e25e465141a1aad63e1491c849d14ea079c653411f8276112c7c38003080e149429383fd245211d47548e3f01e21f043ba8823023e55ac6cb8f851f1a127c15a411f889638fc3e08771107222642018f890a2e000c6e784370f1204247c585f30ae625e45294109917e07b445480e712fa08aa081d0171f0904064a3849d07aa4c4c3b640db810a38fa065c45d019503463a18f32819731643e040c5a5963c2a050c1711e91027617484d3229d022e156851280e703c4af1809a808f130425f8f8d141e3e2a013c4a30911003624f84ec8007027475480ff1c7e018c0818f7b00063e2c0238f4903b23e1c2fb800d097e009c57080e9019e022c7bc8073057e2d8c554876b0ee21dd43db8823180e08244438f3305f61832045c06303b217dc25f808b059e1f5c467892d0f6e1dbc10482ff155101ce01380d100e502760018f8b008e3d240ec8f870bee12fc57080e9013a13b440f87b7040a028477780471e92003406781a3034e24aa04ecf87094602747c040a19f0e000c7c580471e9217dc25f8ae101d2010c0d880bf1f020274a48809a813b00347c380d30936127c9778f84808f009c06980cf01a2268c0848ea91ef60684023407384860aaa023c0470ef6033c06880d313463aa40828e3f007600347c380e923ee190404e8f811f0a126c9774047819e034406989a31d5204145458e3e8053438c8fb400d8006009c37b8f870aea00340148f330b2216740238ea9034e06ac7a48eef020a04247bd807300ba017c5b18f6705963e0415b84a3141901ce0138575001a00a479980471d5206ac777811900064dcc8ba40478006009c2ba802926e63ccc00681a302023d240d28eef023224fa014c00d0346009c0678942801b00a4754800d1e9204247bd81051c7e2b84023886e801b3e1c0018f8b097e009c07485f703b200347bf80a11e1601cc0018a691f1502fe2519491230d00360018f8b03b23e1c2fb80291d5203a410280031f1607647c385f7010e12fc57080e90f621ee442288230b8213b439d849f1f1a3e1434582d9001a21640348f8280533e1c0018f8b097e009c07480ff0206040471f8f7b1e92018c2fb802901423dfc1e383bb05a617ac3d880bf0c122492050c1d90c8e14cc039c5bf109e1ee410240299f0e000c7c581011e9217dc07f80e91e160fbc3da876f035d000e0138ae11f0e03a400180db1e92085c0398f81014238fc54180410ed61db43b8879d0ef21edc0628f330052461ca8e82051d5217c408189b11ef615d41dd818d1efe044c08f402980e63e0457080db014238fc541877510461dc43db802700063d2410b8f8701d2032c75481031ef600a44d885f10d4a08247c683bb05363dfa014c0cb1d52036c7a480c51e6606947778027023201cc0149279127d03160398f8115c2036c0508e3f15061dac3fc8029004e3e1c067812303364e9c06240cb80e63e0457080db014238fc541876b0ff200a47a480271f0e033c0d382071e663e14091819b0aea4daa050c02900e6036c7a48027019e03fc75480a1034e06c47998eef0246066c0289279028102860398f811f0e03fc75484a3020e3dec01480270006036c7a4821715c2461c3bb87810f3a208c3e58f8d0142191c40a829b1e1621fc79940a1820e00a406d8ae10106032a014c0731f02009c00180db1e92085c5708f8701d2068c01480a11e66068c0398f81004e000c06d8f49042e2b847c380e91c7e2a0c02091cb0ed61dc4a8e8ea90f3a1edc08182051ef617c41dd89b11efe15d4323818d02263c2a050c1a300e63e04013800301b63d2410b86f10dee2b847c380e901a2373c1428e3f00c62a0c8e5876f1d52040c114809f01423dec96b91731ef23e1425d88ce850b068c0398f81004e000c06d8f49042e2b847c380e90053041c07f8f7b1d52128c8c3877d0f021edc41187cb1f1a00a4549407380e63e22065cf7b1e923dfc1e3912880e701cc71f80ff1d52009c06d8f49019e032c0d181a712863cca065c0731c7e03fc75480270006036c7a482171f0e27bc3dc8823050a032c1ec83db1f063e1424f85ee850b3e1c06d8f49004e000c10b85f900e638fc07f8ea9020e3dec02391fe844b127c1ed8f84842f075c0ea8f7f023f191c78540cb81fe3aa401386f10dee032c6e7804500863d9c77781190f2101ce06d8073023e0602103c1b10db5078629c8426833f1f74799411f80e6036c0c180270006033c08f8163064e191c7bf80db1e922b847c380cb00be46c44ee8f891f0a023425d81e1034636241fe8405033e1f6a0f0c1d71f0e463c4f786850f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc7998575062d033607b84bf0be61dac40c883300fa13cc33d8570810f3e1c05f8f810196021c7c48f0b0a6e07f42f985af0896060423a8f830a9e132454488330ae2206433d8886810f07647c380fb097e3e242f980bf1f02032c225800302ce38fc03180cd110e13b4365849b24523aa4043803b0f8205343b583b901b600aa066c1d901f6207440f8ac10ede1edc3e0807d2b221d1c75482f91ece42b47bd40bf9f123e1c065844b019a3e2c2f984bf02123d2405f8f0b02ce38fc4a383490eea068c41181e7214102fe0ec80fb097e17cc29b813504ca16fc2ba80bf1e66044c2e490d30f46068c41181e709d902fe08b80bf03ce066c27681f1103a184c7bf90a50732052a05fc1a3037e02fc754413581f6212c427881f0f7213b411583ee82133e1c0668f8b097e3e242f981651e1614dc08481e31e660c5c2ba85bf02e2212471f876f128d04260668f8b1f123e1c0b28f0b0b92406c3b8894701eb05c471f40cd819a3d240b88003023e032c1f580cd1e9205947858f891f0e38fc23c80f5128e13543b587990ff207447998743212614cc19881352016225c455810923a503361f580cb019a3c2c0b38480819b3e1c7c485f901f6032c225818b03ce0334799811703e64e9c205819a819b3e1c0c581e701963e242fc80fb0896047c06685330e86085c3d18f83104620ec21c84f50ae21b2c0fd40cd84de3e1c7c485f90ea63aa407d932f0316079c06582431c7e050c225811f019a20742f784ed09ea3e0c26084bb0d963e347c290132ad60d3c1ac82770e622ef2066c003031609bc7c38f890bf21d4c7548f9d011e03ec997811f21624294a9c90931f06135413b898f03f203347c6838d2016051213bc3eb1efe0e2c1dd8f7b215a3d9c3178623181d09be7c3818b03ce032c1218e3f1f1217e407d844b023e373c3da87b30f7242c48528779104654e427684f51f06130425d86cb1f1a3e143698f7b0b0207cc1d18f33055a1d0c8fb85331d5247c449f418b83aa3e1c7c485f9023e068c4f787b50f6642c485287a70ef254e48c38f831d5213540df8f3302262ad43a190930316561c80585330aea179c0fc8f7f11ee0e2c6294243828607f49d9422b8346079a0d7ce3f0ede06ba10bc8f50f8907fe07d85f709921ec41f741e78006126c25181c180ae3aa20d7c7c100fa3aa405cc73d017238ea07ac1a3038203d209dc7f90f8d03d68e58ea881b70b3417d831d1ef5032e0658f811f12085c71f846901ea036c4ae40f59f12047c06d8b33023e032c06d82171f023e2471f846900820df41c1838506ae21bc754862f058243c47bd8f7901ea0b3c03b87730fc21cf418040db81963e04001900b01b64b8c7c385c3026b17942ba8e3f128e1dac3fc936b1f0a134445490550bd9036e7c592e301b504662e18e3e81b71ca47c480cb1f02000c06d8f490bea2af48ac8f83088a111c397802501c61c6c04293d281b705c40b28e3f1e1611a429b87648197000c02f81191f06032c7c481351f1614d406d4135823e032c7c48c6f02323e0c7c384550eca274429c8f0b02ca4a0445f40cb8a6606bc08c8f83023e3e240ff8e3f08ba032c24d81e720363e1c25e822b1e9204d440787750f820cb47544135835e04647c1805f023e54d42148f8507a2280c3c38615027604d2115c4bd08ba17bc40e90b10ede15dc21440cb82323e0c22e811f0006540c1ed8f85019654d4754880b061248a40df87b71e92068c79981d3045327bc7c341ff80be000c04241af82323e0c08f8115022e40ac7858f33093606bc29987430f46406c4118f8903ce38fc0b88f490bde3e1a0f3d1331f0d06be08a8f0b02323e0c02f8f89000614e406dc76508ba036a08cc05f023e373c89e81af1b1204640f3860f1ed213ec38b8c6f1f11079e1ec8422835f047c02f83d90836373c7fe413b822e06e44c8411f9f0e3e2408f8207035e04ec0ff41e18a6614dc22084d51f1506be0f08f83035e0f642938f87048638fc07b8f89023e079c78582071b9e17e42f98f491f161354220853304523ccc3a1901b0ee21f04ac88ea91ece023c54d8276835f090c71f8f871f12047c0f08f8303ce3c2c10385171f0249e44a3876b0f32040c2fc81af1e9214cc1154103928e1dd44118771107215b454285330205090e08f82178006170a103c00308c211bc7c08e3f00be02120f3cf891f0e079c23781671c7d079e7c48f87023e07847c182171f1617cc09d8167040e38fc0f39016842f462c93c9020840f3e147c587a9190a4fbcaa341e79f123e1c23781e11f06047c28b85330a8e3e2c2f9856d02ca20dc59b8f490f6a07641be874683c33e247c38207042e079c28185331f123e1c22a8425023e3c2c2a785530b5e1c9c38f81e11c7e05c47a485f905162cdc6468ba507320c8c2ab41e1a266078480d8f4904571d0c18b8f32842f079c2998f891f0e12f421280031da2085c785854f0bb6175c07382cd05163d240b88e3f01ee4b2c7998229837249fa10bcf891f0e081e10385f902ca3d22103c1e70a663e247c384550a2e15b40b38839226638fa0f3cf891f0e115408f87650a723c2c0b28f490bf2280459b41af8bf217cc7a48f8b09aa40420d0c7c10ee21dd43db8823034214d429c8f8b1e1605947a485f90ea617bc799849f15763e120d0d1330196406c41c8f850ada) (ReplayFast.packedGroup 6 0x85c7998171022e4e9c304403b9f1214e40a1800d1d5210940048f810002153c2e385d100ea3ccc10b8f86805b000c0a580571d5200367c38f8900123e04227814b000217c425e81e701e206042768e3f103a059c85895391e1500267c4814b000217c40018009131a168c2cc8ea9005a3e0c066803b1f0a23244658f871f1618244f08f8d01e214d418b81651e66195c785818f022600343bf88190d3a13ca066c02d159d017e22d8f888077052c0018009131a3aa400085991f1217c426183d7007638fc0b38f0b02e214e47a4842903aa03b4066880b2652069c80d87b71e662eac9978333072207c47bf403b8986052c0018009131a3aa43e087751046017c7c340099f0e00b47c18f890296000c25e84550076207440c876f00123e140688ea90f8238fc0b381711e163d2429c81d5001903462548056807700b47c1803b01a23e2422a84bd000217c406d8e3f01ee13b424d847f2a05036e26e800081a33e2422a84bd0296000c1ed8f850012207402f8e3f11fe05c41fd8f492452036c2f7405f800217c407b810901b613b2004cf8908aa052c00085f121621dbca9a853913a23c2c71f81650f823d240048ea880773e0c7c48455097a052c00085f1000600ec01983db08023e149148ea901e2127c02384ed1c7e207402f90b1089900ee28b8f831f12115401d805f1c7e03dc0c580f71f12115425e80010be204242768ea90936068202fc5171f063e2422a84bd000217c44e887650ada101c4198837100a20746a09535085a3dec7c287d50b02232c0b894c28077145c7c18f8908aa12f400085f10a6615b44198837100a2074a9a8f8500be171c01d405fa82a182201dc4d12aaa4bc424d8ea901e213b2016cf89029600042f883d9005a00ec71f847502e236240b385171e1607847c38609040e15b43b288330cc6171c3cc833301a100ee7c3805f1d5200ec01683d91f1200042f8846f0f821dd441180470936127c7c28095099e15540a38ce70d96066c0d7c6cd1f19066e2f880031a823dec17480e7042a29ba0a3c003097e13047c58f8d0b8e17344608448808f3e2423787c10eea208c3b887b701d6052c00085f109da12fc26084bb1f163e347c293a7012a2a7c7998f7b0ea6011c7a4405f9f12052c7c3805f1c7e03dc2378109103a1dbcac8807d1ece42b439e405f80be000c23a8084805b0f647c4814b000217c4001810d022a045c7858f3303b600b475480571f0e02e40f081470f46208c08488ff1c7d04260a58f870006015c7c480010be203dc23781448173112c23a8e3f01ee051440e876f017201f2016c1151e16045c79981db0112019401683d91f1200042f880031b9e066c22584751c7e3e1c07587c102121dac0d387991e9217243a18f8b0a6607b426a91f101ce3e3416691b88337045478581171e66076c0868f89000217c40f08147214a406c3da87710ea63d240b88e3f08e61f020c5c1af103906060a580010be2079c4a39109214105366948e3e829700046e7882e828b126c25482b909d9028607587c101421dc47c587b710d904d67bc86771ef504ce7c38e3f023f11bc7c4410983b600ec075847101961f0424d849f0ed61dd47c2879d1046561c2ba92ef119612e47c686cd09e503360ea83ef0a7200343d840cb8f8203ac8e440bf899616ea05dc115127d001616680e680033e1c7c480010bf23d240b288991e163e2400280cb1f0e00042fc89c31e91021e26c80e6800b032c7c380bf1f0200047c485f91e9200140438f8b03da017c00184d5019a039c29988a922e21c7408440058896031c05d84c1097a12ec26d84df008e3e347c18f851ef611d439e8e3f0f9a1dcc3f08a9f060641a47544001810e3e2c05f8f811f0e032c001800502ca3c2c00084c1097a12ec7c68f831f0a11d404a8275008e3dec39e86d30d5e2a62000c0871f1600140f680bf1f02017c7c48003000214cc29c8f8307b213548e988a90e3a226407381098d8a25f4099825a8003001405f8f8100be047c0668f830002076c79981b9277d036e24f8ea8819b021c7c581ed017e3e047c380cb000611d426a8e3f113203dc07382cd259647e479940019f123e1c065844b000200343b580cd0d9238fa066c171000b02fc7c08f891f0e032c2258f4901f6001423a81671f063c2c29c84bd05160754166800d0f62206499782471a820ee436593831ef5003640287990852005c0a340059f0e3d2407d80871f1602fc7c080cb089638fc00280091d521f0405081810eea07dc4118ac91f0a12ec006400981f6000c02b849b09523e1425d84ed103a206c3b788131912002424340059c7e3e1c7a480871f1602fc7c080cb0896068c0508ea9000a0602050c0fb00761f043b687710ef21edc04d92a30ea6126c34f4005834638fc0438f8b1f123e1c065844b037e3ccc0e989ef0f6a1ecc3b787a7191200140c68575204211fa043cf891f0e032c22585f3097e021c0d180a11e16059c71f80f7019a3d240ec9531231e1ed43dc876f10461f04ac884ed1d523d9c24d831f0e7903360da80a1810e068c7c384bf1f1217cc065844b03c614dc0508e3f019a1e6406d81471e9200141a240a1810e068c7c380bf1f02032c22584751f0607fc05040879f0e12fc7c485f30196021c7a481651e16036c07a80cd8a6e112c06640db8a6e078c3cc88450b92)) (q (ReplayFast.packedGroup 6 0x3e242fc80730d9a1b4c7c68f7b0b020ba47c2808b063101ce7c380270006005c030806700023bbc0878f0b010a11d47c184bd1f1205ac7a4844b0086036c1128072802f015c04b80031ece005c15682b3056e52e47bd40179f0e03c40008eef008602643bd90b1004e031402a806702223ccc048810f1e16005c001808502d6112c23a8f491f123e0c2fc91ff097a10ac0eb81d90faa3dfc4c78f8a818b015c06280d19c7e3e1c08f886e80cf00047778043004e01d40338e3f0f821db483981310a2e21bc15680cb0936015c06280612ab6189c0688f7b01af0ac48778f7881a3000ca7b40c5855a025c00180d129720aca033c027000634a403340a187b64d4c2aa40679f0e009c7c4806700ea000477780431f06028424d80c502621e3c3cb879d1076035c7c585350be615b206bc3db00023bbc55d95831e6615d43d692eb1e92077406b8f7e818b028424d8f871f06009c7c4806707b60254001851701be031429a85391f163c2c26881f70c22039c94c8f7b0da6036c07ac16b1e9103167c380f100ae019c01383db1f0612f4050849b018a000404b80f50d9a1b4c7c68f7b1196160417493830c3a0854108930313c503d67c38f83097a009c03a80f100023bbc02184f3103a04bc40d40c589363e2400185f90be615647a48f8b04ea2aec1668f3302d60312050cf871f0612f40138f8900ce01d407880011dde010c001809b00e61dec3c090b10f26208c09884ed0bde17cc2ac8f491f1610b413a86d30faa0ba47bd40679f12009c7c380f100023bbc02180031f0a127c04d877b0f2604c40338e3f0142112c47f40a1804e000477780431f0e3e247c2849f00ce38fc078809b0f02208c25d800309da15644aa8d291f05019e23780ca804f3e1c7c084631f0e3e040008eef1f12461c3bd879301e214748bb8017004d015e7c380f100023bbc0218f8900ae3e04230851d230e009c3bd80170379015e7c486cb1f0e0004777804300ae3e1424f84bb08da01ca02bc0f507b23e243658f8700023bbc021807500ae3e2c2f984bf00e6339c24d8e3f0aaa015423a935280af03d403a8f891f0e000402b8f490bf2028471f847500ce05f202bc0f500ea0f64001814d012a000477780430f82032c24d8555157615d402b8f3281eb3e243658f8701e200047778043012e3e0c22a84bd00e6126c24f8f85012a0f6c06d8f4901ea232455d879b2b063ccc295857501f238fc02b845881f30f6c51d80de81eb3e1c7c184bd1f1211543658f8b0be6339c2798e3f103213240b58f0a81b712f40008eef00861154039849f1f0a126c07885f9048e207c3db82050ea607647998abb1f15034671f8f671ef62d8ca5740cd8952000c9148001268a000c254922907b6016c21087af0b3e232c308952521e218aa05dc0011dde06c42fb80a080eb112c00188ff0265019e2a3901680af000477781ab02221dac3b6879d0ef206340008eef0356000c0ef81dd1f163dfc2688625137604d2028c2e905ea3dec7bf804d81f2451a023c7bb28f245da018c5351f11002600180091a5200241ec85f11f0e00047778e3f007a03dc018844101c612e42388cdf008100ee24d849f0836016c75440319f0e38fc07b80011dde00f42f88003089601dc3b587710eea22643cc87b7104600ec02084b9098200c48b840419132000c2798d410d9a3dec0338f8c80773e242f880011dde00cc7c586092a7a07a4785403380023bbc0fb81ed03e63c2c7a48f33034a0fba004c0011dde3e047c380031f120024785810f00663d2430481d5068606c40d28ea91e6607cc904860a8067084c44c8f811f120004777851d0e663e1c00191c10546000c4c0852f1a221b34018c8c11f190026004816b1f023e1c7c4846100023bbc28e85f11c7e0036240810280134a343048f491f023e240008eef0a3a060c004873312de277c33a91c113b500260fb80011dde000c0d881a51d523ccc02780af241254bc25740018002052c0048f81001a3c2c08a8f8703ce00c40b38e3f008e0102018c5a102ca182a006cf87006238fc01d81171e6600347c180091f02373c0c0894709821dac7c6879923e214cc3a140318076014408b8f33000200240198031001a3e0c7c08f890296373c0b88f491f0e18240f380fb00ae47c48e98f8d0c62061c36682b51ece20740268623214a1ffc42e83f90e8615743404057807600040b88f491f0e03ec08b8f3303b63e242f885331c2a1d0a028c0091f02119c7c4403b80123e047c480030076112c23481188077050c0a5800100764ecc71f80510502050201dc0011b9e00ec7c586010e6d00ee01d8f331f1200042f885370b921e8c80d883b0ee215b428b80f502961f04020c93f1d5100ee8fc803b0c12000201dc09100ca00347c180091f02052c00184d503e64e9c19980e71f0a15d4166808d00763d240ea8f87097603eca46403b80123e0400085f102e23e1c54b8e3e805b0104644400d80123e047c4814b000217c4227800d0a2e1684294811b005a3c2c29c9579106620143cc84c92a6a1d0c7c58ac71f0900b6000800d001249e428b8f811f12113c0a585f1000605949f78f491e66059c71f804101e601dc3b687710ffa1edc1e9875309360702006c14b001a3aa401680bb1e1500b6016814b0002168c7c480091f02113c212853900761d947c384af08f2) (q (ReplayFast.packedGroup 6 0x3ec0ec80051f0a000c1eb80311f023e2429a889d101642c43db881d005a27ba018c0051f0a0f5c0058f870bee03ec262849d09da207401290b1113900ae0d19228804b00c40054015807a322485c93aa801700147c2800b09763e1a005cf8b03fa00ac00a8f8d008e3dfc0eb8f891f1600147c2808d00023bbc001800b1c7e00f40798c8900ae1dc416c87b70d2e022c019400b802a3e340238f7f1f1607f40008003009e002c02c82d901221a5a005cf891f1607f40028f8500023bbc032800b00d23c2c7c18f87004a3e0428e849d00e502460fb817c80b33e2c00a8f8d09b2011c7bf81d71f1200147c2808d00023bbc00188590f62009c754808f00b2069479981f301ce0ba47bd83bb0412022e2fc8f8680b3075c0028f85011a21643d88228802b00540138ea880af018c02b40159f1607f400a802b80563e1a00ac0471efe0b840eb80051f0a02340008eef002a38fc031803d01e6015e8358c88802b00547c080471efe0b847c48f8b03fa00040128f8300d23e1c0eb80051f0a023400180fb0bf24f3c8bd8823005b068c0a29228804b11d40124015808e3dfc17081d71f1200147c2808d00023bbc28e802d1c7e0054032800b1e160164754805700e601d624e8f8680e700147c283d500023bbc02583f50ff620043fc8795090a04c42ba81a3034a4fbc799405989423a8200ac0051f0a02347c480471efe075c170802d1c7e0004777801500ae3aa407684a1151e1e1202bc44b1e7100567c480471efe0054027c0fb1f0d00560028f85011a075c170802d1c7e0f540008eef0a3a012c404878524621e4c3ff909f0f620fd424d84a11d52013c90394ef03460ab402691771ef6005496183c51ef100b6031846901e641ac01640479f123e2c0028f8500023bbc0018f87004e03ec2fc8ea9011e263c7c680471c7e00f412f846f1912339c7c0876b0eea1b4402d87cf10463dec0a280b125860c7c1568f791ece08c41e240479f123e1c0018f8b004e3aa4047898f1f1a07f401580fb0bf2011c7c180051f0a0f5c366899b2162207412340478006023c4c78f8d03f200147c284d501ce0b341738f7b0d4a1b444108619109a3e0435083d908ea4682015cf890002112c23084551f023e0c012d18b02f9003e3fe8813093a4dac1fb85750c42004c2f2400d9132000c36986cd1ef62d647c64009972e1792002c00100ae3aa4006804f005600147c084a908ea0282002c009034600340028f33001e3e2c0ef80011dde04447c491770f1e1e64a9e8f0b1f0e0d0c07a40098056015c754800d009e003c7c580051e663e240008eef000602bc25485311f0e3e0423085f30a3a00942b685730a6614dc39480091e1610540b581a51e9100960008eef022220d441990730f3245dca9e81a5004900ae02b8ea9001a013c0078f8b1f12000477780031f0614d401580af093612a47c38f810f8a27fca95402b801e3e2c7c48f830a6a27840008eef000a3ccc08880571d52068c0238f81019a12a47c385f3077a15d446587d50ca22fd466d400d801e3e2c241800d1f0d009607a8f0a801f003c02b808b1d51003e26880011dde0014799811100ae3aa47c48003001e3e0401580b3016253bc0d180251c7e45dc1a084990f1e02dc2ba918880570004777800f1f0213440028f3300ae3aa47c48003055a00ac012804f00b2126471f8f670aea11a43ee8f4904ea0b341528f7904620a7c3e9876f128e3e1a015c00f1f02015c7548003015e068c0158f4900a307143d7404382d638fa015c0011dde3e240028f330222074c1a18f86801f373c5c04005800a3e2c2c581f3001e068c0ce400f9f0e3e2402b8ea9000a3e2c268858b25e23e040008eef0a3a012c0078f0b118e06ec7a485f90d61003e0028a771f1500167c380571d523e2424180011dde17cc0068091013206ec7a481d900e603ec10287b50f724294411953d1e1607bc08e80051f0212a403a888700860254001805101cd001607d85f303b208143dc88230f6a1e4c3d8809509060004777800308c245dc443800b001e010c002802a8133024402b8ea909063e1c0068f890be616bc0008eef240e12a42558f810a62147430189d881233e1c02b8ea90346120c0069207011712ac3d7400d9c7e03dc0064051859a013ca778037055a0a94116895b1ef20a7ca5f805080e717d40008eef07a20f6c1f08f811f061474227853506a5019e0018d2880af000477781b7002d009e0008eef0362005a006cf891f0a00047778e3f007a3e1c23785f3097e01dc673876b100a010c0138f810a3a1eec0068f8280873e1426981ae804f3e247c385f31c7e11bc25f80011dde00f403b8775104613b424d876b0f3254f4785809500c6000c977857524e6009c07382cd0c1a3ccc08e804308324cec5598912808738fc7c48f8708de0004777803d00ee1dac3cc953d1e16009c3ba88230be612fc020847e804f000477781e903de067c7a44017804e005c03080731c7e010c7bd873d220e0ab406b404380e604cc03980d1055a38fc013801700c20004777806702223ccc048810f1e16002c08680571f0e03c4021800301961f0424d849f0ede3e141ed8a03157608dc7c58f79097e02ec7a4809d06363e347bf81e5157101ce013801700c200047778067021e3c2c0888f3303de015c7c38043000602140b5844b1e92) (ReplayFast.packedGroup 6 0x162031c06300cf015c60a406586fa4a6c5ea406380a2303a02fc669182901465888a1d00a1015e94d805680b326bc5884057962201461be8bd4809f03ac945894480971ef44e24047a99208f2021c82f275d0106a739524807b47ec44a403b8dfa0bc2019caad1432281c1288a368063285c5518af704962dea016ca151b7500ae20e8201049900966ae8dd7116a36d200bc5fd0dfa00ac012843f0bfa009c00b8875104e249c133402b905e1fda013c0270b3e1fda013d2490bf900968f287f6802f3fbc00c8b00802b510431e40138b4a29f2007c82913f10036938842e800b244cae9800d000a014c55381730c5213ac11b8475001e1a8c3d5861d06b9003e006800f020e1b72007c00d000a014c5538889157e1b54006c06b00a6003423a800f01263b5c3b0958b114256ac0ac86b2801f00343138005118a08dc00786908023173c8b1400f801a0ffc0028083081225fc53988c5046e189c23a806b04f2003c4c781f505ea153c008816702d64d5c00a400f801a020c20483ff000a25fc539862708ea01ac13c800f02ee05d40b7854f00264d5cadd8015967e08f2009c4d90fea4c0c11e400f801e001400683ff12fe23dc11e400f80d60034041840907fe00144bf8a730c4e11d413c8053207e1bf483f88cb0c3a27a41b684751702153c0b3816b11b6066443e849712a50036006805300d600bc0498ed70ec2274cac586f5172a2282006c05302aa001637e806b04f24704313800508ea272c0a9854f1702138a005cf910c723f7a002d1c10c4e102451d8bfb0d29000e3f98e408003002c7a4800d0936004c7c08003001e3e1c0028f85093e3aa43ae83d900b6005471f844b00023bbc01e80f700ee1db483981a30eb63ccc08881310a2e56cc210400d802a38fc007844b00023bbc01e8f8701ee01dc3ba8823000a3e1425d8f8900163d2427684ef0be63e2c0f6800c80273e24007844b00023bbc00a8e3f007a00147c2851d02023e1a007c0151c7e005c7c0846b002e3e040028f8500ea003c00080171dde3e047c4851d002a05fc0a987d1000a3e140098f8b098a0f5471f803d00163d241fa87fb10061fe43ba8485067a1f042ba8f3326c23aa2009c00f002a000c000854702fd003e7c380051f0a005c7c083d500023bbc00a8e3f007a03dc232894704be1274480876b0eda17c431087f9001e004c9b583b71f15005e7c380011dde005471f803d0006002c7a480051f0a12ec07b847100ee1dd441180171e1607a48c580c30081005e00a8001028605fa00ac00300ce3e247c380051f0a00047778f8100960f54230849d0a3a0fd409d87fa80072b3c0058f491f0e005400180f70085000e0028f8500063e0ca9a880f0eea002c7a4801500023bbc986804280073e1c7c18f89002a002c7a4801702d638fc22e80011dde00f40f48533000a3e1426180f7004e01dc2ac876d20e6000c0b18993021a3ccc0d6813080073e0c7c4801500163d2400b816b1c7e11740008eef007a03dc03b876b0eda1de43fc80251f02000c6e7815100563aa44c687368057002c7a4801503d23e0c0028f8500023bbc356849f1e6656043e4402780163d240028f8500023bbc01e80f704be01dc7c08775104613b424d849f0eba3aa200bc0271c7e068c01580171d523e1c02d80251f0100ae7c18f890a6a3e2c0138e3f0a66002c7a4802b04363e0c7c4845d00163d2400a81e9005a005409080011dde00f40d1800b1e9200147c28f8307ae01a404680171d52023c0dd8f331f0e044407b802500ee3e043b583dd0eaa08b401b402d9f12068c0058f4914da402c2f28017110206ec754402b88fe009e0058f4902d600567c18f0b002a14e47c44015802a00147c28f83004e017ca9a4027800a3e141eb84c32632201a012c0051f0a251c09d876a802b3e1c24d80051f0a002c7a4849f093a3aa47c080510eb9002e001800b03b23e1c01380fb0bee3aa40158f81005a126c91481a3040a1ed40128f87004e3aa40158f81000600b424d9229002a00147c283d923ca00ea016c0271d52005401680630e3100b60058f870bee03ec0028f85098a076404680011dde00b40d9917a805b009c754802b1f02016c00a808f001616bc00080031b9e0b340168f0b006200940198f8d05aa011c7bd40259f0e3e0c22b80051f0a0f5c8588f87004a2272019c3d922ce135ca2287230c7e039c2a186f90f3e05740928239065500c60138ea900563e0402d808f00163e1c2fb80fb03b216bc0028f8500023bbc00187b5103a0814104900f0346069417d80ad131a3ccc7bd82bd058204749f780bd260a163a016c2cd00163e1c2fb80fb03b2000c0188f7b00661b2c0238f8d005a42943da90f7041100b60008eef021e00ac7c08015005a002a023c0271d5200ac7c0805b1b9e0b6c7bc9323258500ce0008eef00163e1c2fb80fb000a3e1426284f1103a4294a9e8f8880630004777810f00563e0400a800b1f0e17dc07d80051f0a13140ec808d14b23e3422184f1103a4294016d50d26aa14cc5cd8f82805700540138ea900163e1c2fb80051f0a097c38c401580163e1c2fb80fb000a3e1426280011dde112c00a8f8100960f5424e84ed103a1ffca948f88802b00b47c1844b004e3aa40058f870bee07640008eef000611d471f8015017200aa016c44b004e3aa40058f870bee)))) (q (q (ReplayFast.packedGroup 6 0x29ec4ab8bee81b701fcae9839e808f01fc02393370479011e06d804700fd036e07a807f12261e2c830816c819f13ac0e140cb8e8a046403fc0ef143a01fc1d4820d0196098c5838ffd03e61b943a740cb81de01fc10683a92b76032c067811d01ea123492081251426053c24789fd1b1a123c4bb80db132e014c0b0407f943a01fc13140a58022262c0cb89bc80ff03bc10c807f01de03d441283cd079629ac35d80ab0dde1b947fe81251426042c24780a524863632055d44d0e9d029682f81c702ea058203fc0ef043203bc08f80a50156209403f80f50216036409041258582284a08fc0ef01ea072c2d5811f038e284c247805d01b504862498036823f03d4724810ba72a284a03fc0ef14d6298404f810b00fe0f9c509411da51e03ba08dca6b061a175453c40f58236287422880f50bbe177408d8a1d023a098c4128a6a823b03d408d8909143a08642cf85dd079a0f3c1b88a6104c6148404f8175021503d608d811d023e0484246821d019e239c535809f01d603d2090c11f11ce298453c87510dde24cc4c5411f892a29542de411d943a114408dd5c700321bf498780c104fd04664e783cc815b02b41b9898713cd045e91e93ae8017002c31b86351f1d0456147834a81ef2c0c1358a30817b02f45ab400381ee000a064c74f15aa0daa026c1d705a601343db80c882270d9414e41118ad6501a04ac0951231009e01386068193009c06440f981f237f2080c101021e042491e8103820625aa087cb6506ee3022086c6ab00810426a02940082030a8408481010cf62912084c2a12206302c080c3770201040e1c189d68203440c5b3867b144d03ee526849881f3082c6b140f7853221c200fc3a9061a007c530898b0d221a4c376886281e70ddc4ca40f1870a1052077ca1d08a1029e3a88099a4b215fc39b408d8e2a0de2044c7150965009e04480f1004d02261be8027814e026450e8089004e02641ca88eb0cd222e2044c0f301ed009e04c801901320224079808d06be19a4475860f004e23ec7f7867f238201c4204840d07fe24f4068855d2ade09e44a4408d811a009c04c866911d6246400c80ef08122722077c099003203ba079c0990cf6023644f83771149009e04c80f3004e1c24468837711e5009e04c8027014e2874044867b0e5622e433c86fd00ea057c456856711a622da013c099011a4e8c01340ef813219a43f288ea811b03bc0538099143a22e437e930f011a227a077c0990cd20e544754089814e02240778a1d013103de04c8729122e0ddc049408d870a2242044c875112620fc044808d23ca3e9407b8377120a15f448540f78112023446f857d11c503ce00c809981324e6c46c80f186ea2352077c91106ee23a2053c8fd06ee236204cd29b11de0ddc48d40638a12141428380d9027e00da024c6730092188449c4049813203bc02480a7143a1c1450e8063164103be8f28978809328740248127013325e404c80a7065224540e64099809203cc33a8a250132018e38381a90aba415a024c65b009223742734049911e03dc07780f100920fcc1be8b48809318845048063009219d451c404991d651841be8b490ace20ac33a9051076621d4439885b104e1fac28d851f00921b8427f84fd205e558c97f822f0ebd03de4bc904701e2287407b865b0cda317c46e8c6081ef287458580ef143a196c07b8c4f11ba19b462840f787e6196c3818a1d0ace19d4336905110ea21cc42d88271fe21fac28d851f0dc228f407b8b9d11ba2e7a07bc0f70b6e1f8a07bc3970e7e0cd416f91a725fd03be50e80f1014e03bc0798c3b186a2b4c5cc80cd1862159c82888731fe22f341c787e329f216bc61985150cb630da079c0a706fa03ca07ac59f05d6083c0ca40f1896a287405380f101ea196c3368c5c81eb287405380f106fa52c2079c375161103c635587a5101a0c141d883ad127503be50e837e81db0e8458d40df80d6000206bd31b061e037a00fc01f01ad03ae87982ca81bf318c4e340cd819a46bc93c80df01b300d406c40df819a140c31980d714160334218847681af00bcae980d6819b411c06693ae81b3187c06c40cd881a4a6c1fe85030c66411c8d791eb0b36033406dc2610476036615380d081af098479040d18d2222bc34a40cd94fa12ca04ac41107fe277437e84390c1e02544234011813a1c7c53c80110d861ada065c20d079903166b18736810f07b404340c3846a2622056c53306e616d405640bd86ee300205dd025294e1e8205cc50d0a1e25fc4458036816f1a6434840b384aa2a8a058c55f09d102be1be8232815b16c44f540a19d6e03f40778e22813b034c06c86c1002102661be8a22809b075c02640958c362c72049c017170502462c980bc81171bfc5174077819e05e203aca3f143d0106020891280e734045de406980ca019e1bb801c80cb2c9c0328b6f247a0622032c06516e219ec5144065a5362c9a031c3750039017e1ff891880b31bf43088aa5261e152a02bd5d7121d014613a8584803b019c00e80631825007602c805f00ae30540288c0f003a5444a03401d80be015c60a8051181e24641f59437182e183c02c93f100d2145ca8a8bfd0af600749d8405f948e3044588806500bd01a600c806680b32f8c02b8c1500b219e460940638cf6291a02cc057182a2f8c02c8667182101660319437043e) (q (ReplayFast.packedGroup 6 0x1c637e86fb0a5900c637d8afe805738e45334023806200ac1b2802280870ddc4b94023804600c437e86fb0dd20064016801b0b8a09a2016c6fd0df6097401640318062008c37393c500860e8ca278071110a35dc17494b480e300c401186fd0df651ac13440258a661ba40128fbc808700ac18693c50062008c37e86fb0dd209a4176870c80671bf437386fb276209a2018c02b06264f1418586e70046505c07386e905da1f92015c033005600c400d80230dce1ba4173868d01ba52d4021915d285100ce01186e5265a1bec015836d1be600c400d87350dfa1b9c94c8a2d07d2204430580488063011437d836d0dfa09746dd8a15049a00cc00f94a100620e4c6f9402b805601165c58a6e80571bac01582e705ca4d1a015c331004614cc37e86e900e2006c9b490eb04ba40e418a94e31aee03a40ac88b31f7a00dc03a8d151a3e347468c8d2f008a107401581d509c2486c04d407580e2006c81c86e9004605647de803700ea36b42378dae80eb1ba40118fbd006e1bf412e80751b8a11bc6e340758dd2008c7de8037207222cca7193690dfa1b9437d86ff142a00ac0288967126e04e4709855308ca44f4704407180461ba42e280438df61bf41344023804600be37e86fb1a21008e37395dd004600bc083892e804b059c0b780f88047006c7ad81570046038c37286e9048207e42a84023805e006c0ab80431eb61bf412e80e100461b9437586fb02ea4b3c1df8363004a123450a80731972371a021c6e50dd217442a8402f8dfa1bec32e802f0e6a432c00d93c506260f8c01186e50dd214644b881570aa216bc36a869900861bf437f8a0906221da2021c6fd04ba1bec50a8aaf1a3e0a446da402f805e008c00d86fd0df609741b695ed000236ec144864c805f006c3758023268e47641738b9506ca22cc39a86e90daa49549c487491241008e00d804305ca1b943749365020e008c017808505060c540ac905b26b203b2021c2e500360a0c08986eb2aba476492e4037806e4a6c9d64037a75a2674614923d00e219ec03a401f803e010c00c80490026160c7d289a7003200dc99b80d900ee09f43e180132b8e056a03bc0130d860a74072895b054a241c49d931f27b60b22028c5690221010e00f803711f216942e5821b04061d0407286c3054a24ea00fc013275d00163728005003e004c021403780260a7200fc0050dca20bc0444005806e001400f8b2106fa00dc38a801f0e42012438e8b47169204343308092803f00dc38e80770d96007ca208037003e01dc1bb86cb0e3a165a00fc0370e021c7400f80770e5621d4413871f00a213e433080bc80ef1c8401b804900ee001400b810d10d101de01b872100920df4002839b000a04345ed4051924e147a01bc715006e0144049808d0e2a1c8438e893101ee571400089b506d9014638a871d126200dc3328a30808f437c9ce836f10aa1fb41924037806e1c54a6587150e3a19944984037806e1c5421d4037821a00dc38a936c806f00dc38a871d0cbe24c201bc7152995007e38f8715003e1c7c38a80bf000a02ba00fc0f3017d002e0058223099a25f4028400b8016007cae38d10803f0d9c00f81eb1142088c4c5401fa07a0f04805400b8dfa002c38a89cf25d24964a13945f013203ea005c227003e043430880131262103c4898629048a1a1c4e7800a803f088c009801f137207ac10684b2803f089c00f92592ba64924483895b04ea1d2c3a886ef14c2125424982190b5a10341a3401f844e1bf400f8a710eb2029a00fd5250dfa1cdc3c583b50675004e0028227003e004c3048004802701fcae98611008e492400280130ba617543008a6b12a20f3415f87490d21007e03f95d3000a011ca64935f240e089c30485d30baa29ac139807f2ba6001402383ab0c224d7c37e80f501a6046c07d82c724b20bbc00f874f079a01dc043401f946a1d24304400580fe011c00f923d01b600dc0608005038500de03f8913003e02ec06d807f008e48f437e80f500d622648e087c31656032c31381c3019e09fc0b680d3057e03240418a60803f011c91e8037013e0c34051814f003d028e489807e813f01fc489804700fe235c01b83a90176492407a80ab013e184406a85ad0146029206ac07f0c22036c02380ab11ae02ec37e80f50826034c07d9195057e254204fc07f008e4cdc055803711ae02ec07a861101a6298404f895081a71b042498941117902ae05d8037008e235c03f8611074e088c4e786430e9500de05d807f0e9a046401b8047061a0c1c05d874f11321ada01bc04701761d3c05580db00fe1bf407a8ad50bce03540fb817b006e2cac48980cb8dfa189c27d897e806f02ec07a8ad500fe011c3a780ab0bce07dc0bd80d50c5a011c18680bb01b601fc91e86fd0c22244c38884fb029e00dc5269194817701fc376862900fe011c91e86ed0c5602ec186814f01ea032c1ff840902d9032e023923d0e3a070a05dc07f008e1bb492480f501760b1c31484ad129502ee03f8047247a1bb438e862b01ea032c34782bf04ae1c4438f92490c524fac55984a70932034c07781010b5a08fc04280bb00e21d94034856106d1040610c822081df01fc023923d0dda1c7407a80cb0d1e4fac3149249094e11f41c483eb09061c7c38080db0e72061433591e5020201a486380bd03f61cac41e8873175a) (ReplayFast.packedGroup 6 0x1bf437d8def0066371a018c02f0062009a019ce131c121b4c3118d0c8057375c37386e50df63834329802a804f009c0144031800e0084017802900121cd437e86e50df61ba40b781751ab6358414a8aa10c46359c23a89a90aa60032003c029001200c43928006806331e4014400780523ce4014802f02ea05bc018803700421cd437d86ff039e00cc00380351b3a34f46e381b11186082a01ac0210dfa1bec50a40078012356c6b082b7000d00ce01b80290dfa1b9437d86ff0dd22bd457387f107e235bc6b3855b00aa44f42a98aea806300bc0bb8028804300bc0148177004100b60048e051bde0eec6d74021805a00c401085af003e1a6437e803700661da433c86730c961aa468740338ac6082a018c02f005200b401b81751ade15a437e86ff0cf219cc3338cc70d523312016c02f0072008401480090df605bc04188990032263c4584021805e00c401086ff00521b94374816f02ea15446ac8d711ade17d403384ca804f05d46b74021804200a439a8129039e3ce422580210252068c01886ff003e1a6400486fd005a00d46f78daf1c32384c07e81d9097e4edca0382050f621ee441184ed07e6253467e80271db500860178039004200c437f801f0d3200240168033006a37bc6d78e191c2603f425f93b7280e0194095889b13e6013476d40358dfe14744b19406806700e437f80290dca1bec3748d6f12c601940b7855101e100b637f803312c6501c01a802d1acd00e60ba8028806b1bfca03855d0052002437e86e50df61ba423a86dd0a9a3374336801a8067002437e8def1c264edc36e86d30032012467c402180621bfc00f80290e6a1bf437286e9006e014470c8e1300664edc704940700ca0154010841f227a362401a854d1ade024409580ac80671bfc02886fd1c264edca0383f114a500c639a8604805f00bc0188025801237a401486fb0dfe37f4012834b001a0a3c06f8dba804b00a400486fd0df6009436e8d10806300dc0188df708ae37ea018c037006237d42318dfa806300a437e86ff11c900be0048de91bf61b4c44c802f00521cd43058603020a021c1798001051e0d7a014c029005f002436e402d8aba082a014c04300121bf437d802f0c6200a4016835f006234946ed8dcd24ca00e43b140318df600b41af8029005e18c402180090dfa01cc12e8b8f045a00c493280331baa2cf401cd0910ed619bc03e40338da60d7a018c02d00ea0d7a016c043005a0a64019402d8012010c0168dcc8053002437e803104ba08dc87882ad242a01840148ded1a4a350c01f8dea805300a40188237242a018437e825d055a43c40218039051a375469f8dd1007f128c2328d4c807300a40218033805a3482014c03121e208dc90a806100ba00e437e825d055a010c004835f0052028403a8735096e1bf437f86d31baa353c70382d1073a112c03c804f0ee61f849a74029801237b46928d431bd600a41574031805e18c402180090dfa1b9c37286fb0dfe01141af80731bda34946dc8dcd007e08bc3298031055a0b2c13480330cde1c4c03684330ed619b4311909113022a446f5827100b6031c2108def093615644284073808601141af807300eb1b4c6974073808601141af80730da63752039c02f0df6010c022835f00e200fc31886fd178642443b5866f0f0501c63698dc4808b01140388d1f051a36d2038c293050d01160048d251b720a246e64031805e18c402180090dfa1b9c37286fb0ca624d41af866f00621b4c6978dd51b8a499405a8bc280631bec37e826906be00246dc8a150cda00c46f740438dfa1bec68880090e6a1bf40228ded00e208d403a80c304ba37ac25b8d4300862e3a038c071001201146928db9052e0d7a038c009008a34946f68471006e1b346f8864908fd0116318804500e21b3c3698e170c92382c22f803708f601cc03ac06106c101ce14c800924ca1bf437d8dc5007e3a7c708895f1a9e0b2c15b8a11142901c6022829906bd01264bc92970091011669786d300121cd437e835f052a347c11a83610186097403084b71a2a2e3c6958043aade128c00c807080631bf437d86ff1a222a8453f8439151900b60048291051e3492015c6391261002600480238dfa1bec13483950cb900269e2800880370d6c4b6400d8dfa1bec37f80bf06960644127835b19c5002600495d5001a002437e86e70dca1bec01192990036097418c8a15136e3704016910f0ca600aa00dc00d0036010a015c6fb12625714a34400d80320032011c0450dce4a6407389b70639003601880090dce003419b802325320c72011c73521950036011800d07d611da006c6ff003e04f437e804906b61cac43a8827005601cc37f86fd00920d6c00f813d0e5621d4413802b001a1f7a039c6ff003e04f437e804906b61cac4398ff11966332c5d887e917e500c600495d480571bfc37e9407205a3362004c6e725320024022802b1aee039cae7803100e6006437d86fd00920e6c31d407380460e5432240318062002639a90cb00461cd437e86e50df61ba403a807f003626dc4b8825d142a00b41088d9d221e554c6da956b00e6571c6e280090bee372203fc075008500b61b2802d061a29ac07693e080ef00640248ac480eb01d401186fd0032012400f86fb0c76123453280b280eb1bf400d848c801f1bf437d800e80871bec37e80430c75))) (q (ReplayFast.packedGroup 6 0x1360008378809700042594049800225ca022c001132901060008984807b0004478403980023012018c00116b500ae0008b4080530004597402780022c62012c0011605008e0008b4c803f0004615401b80022fb200cc001184d005e0008bf88027000448e400f80022e1a006c001149d0026000899e800728c4000c019001e000c000923d0082002400b4001804e19a400786c70c22000c0068913048a1ca41b68001003e2ebc15d83af004e0e1c1478fa2801f0124131800d003e0164037400d847a045c001827e80130ddc81340038092000c13180270cf6000c0248019001e004c21c87230056002400691ed14c6009430b8d0f19f2012c66386530ace55bc05b8eda802700ac004800d0006012400c91ed004a298c394801b005221cc7f880130082343c02590528027000c02480250032003c004800d114e0f2445d80a88013000c012802b14c6002401c8013004601245a88039006216d4034403180921f7a011c0490006006421e8027004600c4022803c8097306c1cb8bc0808b009c33d8453072e012a01ec049246a00f2018c00300ed008e0248d0f1956339467e84e51219004e00480030092006400786170e46142c21c83810061002600180490032003c30b80d900464ec40018025009200ac5318027001219ec6874009800600ac53180130096000c318837b001100f633d8ce0802700ac94b803d000600640128a630096229c024800f072e0114009403d8092000c00c802b14c6009c33d8bc08047185cab7827d0d7e1a42009c04900421ca401e83c90036004c0148501004500f60248a81178900ae00182dc804b000c4d3402390f6215c4398ff110ea20fc0248021079215e424195a324221a649908cfd19564e7468740038032009c001867f006d000e01e8027000619ec2c34003804600ac02686171232017c9f89327004a009c01c80d10576000c23a82270ca218241e686bd01062ac2011d32727e2017c48c804d0072008a015c03d004e1ca4015867b012500ae0269511264e00ac1bb804f0aba0e14a6489ac809f0e14a6489aa809b5444993802b078600f49939511005624641f5801f027a1cac43a88270082005c1bb89f117ed010633d8026805715ec11a8278804f0124027848b009e09ec00f8027006e087c0154027809a3fd402780270ace0522013cff500a20d7c00f804f009a006402086a928c21cac4398ff106ee009c5284051803219848e083eb003e013c1bb8a4114a2292c5029515086a290a027c051009e3fd42634051809228aa027c049145612c400f804d0be213dc519896920a221ec42b804f12262884028835f09ca4e745028b730b5e095c12c81950041014600f8a33009a17c427b905110e63fc42588969004f30e40138a04809f12c499b8968809b01340328a1b252e295a026c37704f64a5c00e404980320122025c5950cda2922022c5a923da018c06c86b880870fb401b4007800e015a01fc0070a2100e600388d2806b001c4704033800e504a018c0070df1008e3088022805f001c39b402b8cfe19e41af400f801e160a014d05104a5004e672886117fd003e2468029143a00dc08e802b005e003c2b58a52801f004c50e89fb143a0ab41dc838520a221ec42b8875102e1f9c53e8249134a27b44ea93fd09c2296c2ff812916e616e4010927313b624a4096800e805f00ac0098a1d005227ec01b803100520474015802f00664c6c01040338ad641444398ff1143a2794ad4869924764f92018c11d00562874529402f943a294c0288013143a27ec828887b10ae21cc7f88385134a00bc010927529f227940fe8389248227da017c007208100ae0148a1d005600dc08e810b0e5200c4028802e8063086435380d704d100be0038037023a41444398ff110ea209c0168a1d005e009c9878ca3280e17a4010402f8e5209a2016c0071ff900ae0098b3a8053287401b867f1455009e003830f14be4c3c010402590822662010c1092536009401086e2804b0dd41be8b0e8047034402582a925690086081802129be19ec51383771489008691e810e801f467c252400d800e3fe2004c97913ea25d433d839513ed001e014800f02ee1cd4006860b000e002436c80230dfa1b9c37d86ff1a22518c4b0834b0ce2006a007c00700121b640078023001a00a439a86fd0df61bfc0128e011bd237d46fd88b3252e1b440b88093018a4f2428e852e801f008c003802900121bf437d84750dae50c4688400d800e002436b86fb0dfa34440038e1b001237bc36780290dce1b94327806b1b8e0a541af4007805200bc00686fd04ba05d4004816f02ee01ac00380210df61bfc37486dd116634444c0863b1f7a00b40158831001e04ac6ae8027022a3582016c00d0052014c90a82370dce1a52015c02f005200340bb86fd04ba014c90a81750e6a002407592070392001c03586e50dce194c23a86e902de3ef407f826d10ca064c561400d804200bc01480090dfa1bec019800d1bde371c0158295142a0b14ab7833f02ee0d940168a5c801b00c41058533006604a401780290e6a26a4006816f02d100ce0188007004200a423a8033041614cc01a807b007100d600486dd0df61bfc28e803519a601c46dc4039841614cc00486dd00421bec37f8dd11bd6381c14786d306964a5c43b40358dfa1bec37f851d0c463322019c0090dba) (q (ReplayFast.packedGroup 5 0x4a5c013801d003e005c022803900ae0864418801b000e4e7443c885300a6209c816941907d6246402c4005804e1b2c1bb8049004e0ddc02680130016016a000c05b004e013494b83770002007400f800d008a015c01c928517be209c34c869b10a6014c2fd9211000a001a006c04d004e1b2c1bb801f000200340248013252e007401393370036001c007866500a5003e0368037008625ec2918029105a0c84197400d809a009c1bb801300a2002e332805300da01aa003c01d09ca006a002c6f30041000e0068041000a14cc027803b0be22424017800f006a014c00c803b000a16c4013853300aa17c400695c7005600fc01193bb0006011c0124005804e01340068031001a0ddc0278055000a00f4025801522c61b7c3a783a9074e002c04e8011099a001ca5e93d114d601740298689054e196402c897f017200cc0918220802b178c01e804f0bc229acae3800b079a0e943a480072aae4964908801480630ddc0184055a3ca0104006403b80c600661bb800d80c200ec027805f005e0154ae380191212003433280c100a500ee0178035009500a6014803a807f019401f809280bb023c35a405180b2093c0048050806f159401b40558aea16b2010c491004100d62cf80208053142c010402780ba0152007c03512ed0026004805d01250026365863b0052003c004805d0096013c049802700d2014a013c093252e0194013860f00de008c2829047082e00c497d8067080a0e5c045802480df024c015929700ca139401e851700de205c413807100da00dc59983ed094a148c04b812904324c0a038c517006202fc7b2406f8a2e000c032803d10a601ac0368031017e26ca036c095086901ae33e803680d3199400140678162020401b400980ba008400780930012018e0328061a52e012a014d35f0052024c00780650012492c0104029a47a00a41ba8026807f139401540098012018401286110aea00f499b802b01b200fc031802280c318442f88575007a1c3c0049337004e00ac06c839709ca195403080bf00c7018c09b92fa80c31c3c00493370056139401383970caa17c40309047166501860668023004e17c42ba851700124cdc01580d909ca51dc01b8003007e009438783970cca018432a403fa8ee00dc28b86110b6617c401e806711da120c92c869900d2223442b939d017e0f9401f4069807a1c2c3ec8053012a00c2033c5f1007a210c41f888d10a61c2c9ce8053012a02fa030c0bf086a014a02fd1e500950176027923d00990026004837b004d016e1bb800c800300045d9405980024dba02bc00128110156000843a80a70004498405180022852027c00115fd) (ReplayFast.packedGroup 1 0x30a7a0002001c72d0003017c02680010012000c01785ab009500060258001005a000a000c377000a0004094804f009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38584 : (runProg 6 (evenMask 217) (s38584,get4 s38584 0) p38584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h104 h108 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s38584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,Z5054,Z774,Z774⟩,⟨Z1743,(R Z5554 u93 93),Z1743,Z1743⟩,⟨Z2484,(R Z6566 u28 28),Z2484,Z2484⟩⟩,⟨⟨(R u76 Z182 76),Z3868,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z967 u84 84),(R Z5152 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5678,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u52 Z2687 52),Z6901,(R u52 Z2687 52),(R u52 Z2687 52)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4374 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R Z5324 u90 90),Z1203,Z1203⟩,⟨(R u57 Z2095 57),Z5845,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R Z7183 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4924,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5411 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2325,Z6202,Z2325,Z2325⟩,⟨Z3380,(R Z7589 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,(R (R Z5077 u84 84) u90 90),Z800,Z800⟩,⟨Z1763,(R Z5578 u93 93),Z1763,Z1763⟩,⟨Z2560,Z6719,Z2560,Z2560⟩⟩,⟨⟨Z288,(R (R Z4128 u84 84) u90 90),Z288,Z288⟩,⟨(R Z1047 u53 53),(R Z5181 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1931,Z5707,Z1931,Z1931⟩,⟨(R Z2848 u53 53),Z6939,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4432,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5342 u90 90),Z1235,Z1235⟩,⟨(R (R Z2159 u46 46) u58 58),Z5978,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),Z7294,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4951 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1584,Z5441,Z1584,Z1584⟩,⟨(R u126 Z2386 126),Z6302,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R (R Z7678 u104 104) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R (R Z5105 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,Z5614,Z1813,Z1813⟩,⟨Z2652,(R Z6814 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z310 7),(R Z4177 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R Z5207 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z5771,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2865 117),(R (R Z6997 u28 28) u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z491 u90 90),Z4584,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1373,(R Z5371 u90 90),Z1373,Z1373⟩,⟨Z2228,Z6054,Z2228,Z2228⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7365 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z689,Z4988,Z689,Z689⟩,⟨Z1638,Z5496,Z1638,Z1638⟩,⟨Z2425,Z6374,Z2425,Z2425⟩,⟨Z3495,(R (R Z7743 u28 28) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5127 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1829,Z5651,Z1829,Z1829⟩,⟨(R u52 Z2671 52),Z6884,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4276 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z5256,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,Z5804,Z2041,Z2041⟩,⟨(R u57 Z2947 57),(R Z7064 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z538,Z4704,Z538,Z538⟩,⟨Z1392,(R Z5391 u90 90),Z1392,Z1392⟩,⟨Z2248,Z6126,Z2248,Z2248⟩,⟨Z3326,(R Z7474 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),Z5021,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5523 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z6466,Z2444,Z2444⟩,⟨Z3550,(R Z7837 u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u12 12),(R (R Z5059 u84 84) u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1750,(R Z5563 u93 93),Z1750,Z1750⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z6614 u108 108),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R Z5158 u84 84),Z973,Z973⟩,⟨(R Z1895 u53 53),Z5687,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2758 117),Z6914,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4388 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,(R (R Z5329 u90 90) u93 93),Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z5855,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z7205 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z615,(R Z4937 u90 90),Z615,Z615⟩,⟨Z1553,(R Z5418 u93 93),Z1553,Z1553⟩,⟨Z2334,Z6222,Z2334,Z2334⟩,⟨Z3386,(R (R Z7593 u28 28) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z804,(R (R Z5081 u84 84) u90 90),Z804,Z804⟩,⟨Z1787,(R Z5585 u93 93),Z1787,Z1787⟩,⟨(R (R Z2607 u116 116) u118 118),Z6736,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z292,(R Z4138 u84 84),Z292,Z292⟩,⟨(R u117 Z1062 117),(R Z5186 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨(R u117 Z2852 117),(R Z6961 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z440,Z4464,Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5346 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2183 u108 108),Z5994,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3071,Z7298,Z3071,Z3071⟩⟩,⟨⟨(R u30 Z655 30),(R Z4967 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1589,Z5453,Z1589,Z1589⟩,⟨(R u126 Z2393 126),Z6322,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R (R Z7693 u28 28) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,(R (R Z5109 u84 84) u93 93),Z864,Z864⟩,⟨Z1817,Z5624,Z1817,Z1817⟩,⟨Z2658,(R Z6829 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z317 7),(R Z4184 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5227 u93 93),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),Z5777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2876,(R Z7022 u104 104),Z2876,Z2876⟩⟩,⟨⟨(R Z517 u12 12),Z4611,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1377,(R Z5377 u90 90),Z1377,Z1377⟩,⟨Z2234,Z6070,Z2234,Z2234⟩,⟨Z3257,(R Z7413 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z701 u94 94),Z4994,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5508,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2429,Z6390,Z2429,Z2429⟩,⟨Z3503,(R (R Z7754 u28 28) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,(R Z5132 u84 84),Z924,Z924⟩,⟨Z1833,Z5660,Z1833,Z1833⟩,⟨(R u52 Z2675 52),Z6888,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z334,(R Z4291 u90 90),Z334,Z334⟩,⟨(R u71 Z1165 71),Z5278,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,Z5810,Z2047,Z2047⟩,⟨(R u121 Z2952 121),Z7073,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4905 u84 84) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1430 76),(R Z5396 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2256,Z6142,Z2256,Z2256⟩,⟨Z3341,(R Z7502 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z736 71),Z5029,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z5530 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2450,(R Z6494 u28 28),Z2450,Z2450⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z790 76),(R Z5067 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1754,(R Z5567 u93 93),Z1754,Z1754⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6654 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4051 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z980 52),(R Z5163 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u117 Z1905 117),Z5695,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6923,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4399 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R (R Z5333 u90 90) u93 93),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z5866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R Z7243 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z626,(R Z4941 u90 90),Z626,Z626⟩,⟨Z1558,(R Z5425 u93 93),Z1558,Z1558⟩,⟨(R Z2344 u125 125),Z6246,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,(R Z7626 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R (R Z5086 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,Z5598,Z1793,Z1793⟩,⟨Z2613,Z6755,Z2613,Z2613⟩⟩,⟨⟨Z296,(R Z4154 u84 84),Z296,Z296⟩,⟨Z1079,(R Z5195 u90 90),Z1079,Z1079⟩,⟨(R (R Z1973 u104 104) u118 118),Z5754,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2856,Z6979,Z2856,Z2856⟩⟩,⟨⟨(R Z462 u12 12),Z4508,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,(R Z5351 u90 90),Z1341,Z1341⟩,⟨(R Z2188 u108 108),(R Z6014 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7310 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z663,(R Z4973 u93 93),Z663,Z663⟩,⟨(R Z1602 u93 93),Z5467,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2402,Z6338,Z2402,Z2402⟩,⟨Z3469,(R Z7714 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,(R (R Z5114 u84 84) u93 93),Z882,Z882⟩,⟨(R u52 Z1821 52),Z5635,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2662 u116 116),(R Z6852 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4255 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5233 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z5782,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z7038,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z522 76),Z4667,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1384,(R Z5382 u90 90),Z1384,Z1384⟩,⟨(R Z2238 u108 108),(R Z6086 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7430 u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨Z1659,(R Z5512 u93 93),Z1659,Z1659⟩,⟨Z2434,Z6418,Z2434,Z2434⟩,⟨Z3519,(R Z7777 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,(R Z5137 u84 84),Z940,Z940⟩,⟨(R u52 Z1837 52),Z5665,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2679 52),Z6892,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4308 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),Z5298,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,Z5820,Z2054,Z2054⟩,⟨(R u121 Z2957 121),(R Z7114 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4912 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u30 Z1455 30),(R Z5401 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2267 u12 12),Z6158,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3355,(R (R Z7526 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z5040,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R Z5544 u93 93),Z1726,Z1726⟩,⟨Z2454,Z6530,Z2454,Z2454⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z796 76),(R (R Z5073 u84 84) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1759,(R Z5572 u93 93),Z1759,Z1759⟩,⟨(R u121 Z2547 121),(R Z6690 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z268,(R Z4068 u93 93),Z268,Z268⟩,⟨(R u52 Z989 52),(R Z5175 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1919,Z5700,Z1919,Z1919⟩,⟨Z2825,Z6934,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R Z4412 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1231 u84 84),(R (R Z5338 u90 90) u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2140,Z5962,Z2140,Z2140⟩,⟨(R u121 Z3047 121),(R Z7260 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4946 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1571,Z5432,Z1571,Z1571⟩,⟨(R u126 Z2377 126),(R Z6274 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,(R (R Z7647 u28 28) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨(R u65 Z845 65),(R Z5097 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,Z5605,Z1799,Z1799⟩,⟨(R u52 Z2623 52),Z6795,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4167 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 Z1090 30),(R Z5202 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1977,Z5759,Z1977,Z1977⟩,⟨Z2860,(R Z6988 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z477 76),Z4568,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1368,(R Z5357 u90 90),Z1368,Z1368⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨Z3211,(R Z7353 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z679,Z4979,Z679,Z679⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨Z2411,Z6358,Z2411,Z2411⟩,⟨Z3475,(R Z7726 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R Z5122 u84 84),Z909,Z909⟩,⟨Z1825,Z5641,Z1825,Z1825⟩,⟨(R u52 Z2667 52),(R Z6864 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4263 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),Z5241,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z5796,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z7056,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z529 76),Z4686,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1388,(R Z5387 u90 90),Z1388,Z1388⟩,⟨Z2243,Z6110,Z2243,Z2243⟩,⟨Z3319,(R Z7439 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z5014,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R Z5516 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z6438,Z2439,Z2439⟩,⟨Z3545,(R Z7799 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,⟨Z958,(R Z5146 u84 84),Z958,Z958⟩,⟨(R (R Z1866 u104 104) u108 108),Z5670,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u52 Z2683 52),(R Z6896 u104 104),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4344,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1187,(R (R Z5313 u90 90) u93 93),Z1187,Z1187⟩,⟨(R u57 Z2086 57),Z5840,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7173,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4918 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5406 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6182,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,(R Z7568 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),Z5045,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1738,(R Z5549 u93 93),Z1738,Z1738⟩,⟨Z2472,(R Z6546 u28 28),Z2472,Z2472⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),Z5055,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1744,(R Z5556 u93 93),Z1744,Z1744⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6582 u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z185 76),Z3875,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z968 u84 84),(R Z5154 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z5679,Z1871,Z1871⟩,⟨(R u52 Z2689 52),Z6906,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4376 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,(R Z5325 u90 90),Z1205,Z1205⟩,⟨(R u121 Z2112 121),Z5850,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3019 57),Z7191,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4925,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5415 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2326,Z6206,Z2326,Z2326⟩,⟨Z3382,(R Z7590 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z801 76),(R (R Z5078 u84 84) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1764,(R Z5579 u93 93),Z1764,Z1764⟩,⟨(R u52 Z2576 52),(R Z6726 u104 104),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z289,(R Z4131 u84 84),Z289,Z289⟩,⟨(R Z1049 u53 53),(R Z5182 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1937,Z5732,Z1937,Z1937⟩,⟨(R Z2849 u53 53),(R Z6941 u104 104),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4441,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5343 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5982,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7295,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z652,Z4959,Z652,Z652⟩,⟨Z1585,Z5444,Z1585,Z1585⟩,⟨(R u126 Z2388 126),(R Z6310 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,(R Z7688 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R Z5106 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z5615,Z1814,Z1814⟩,⟨Z2655,(R Z6824 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z314 7),(R Z4179 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),Z5216,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),Z5772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2866 117),(R Z7004 u104 104),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z493,Z4596,Z493,Z493⟩,⟨Z1374,(R Z5373 u90 90),Z1374,Z1374⟩,⟨Z2230,Z6058,Z2230,Z2230⟩,⟨Z3254,(R Z7378 u104 104),Z3254,Z3254⟩⟩,⟨⟨Z691,Z4989,Z691,Z691⟩,⟨Z1640,Z5497,Z1640,Z1640⟩,⟨Z2426,Z6378,Z2426,Z2426⟩,⟨Z3498,(R (R Z7749 u28 28) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3822,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),(R Z5128 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u52 Z1830 52),Z5652,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2672 52),Z6885,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4283 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),Z5268,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z5805,Z2042,Z2042⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7070,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z545,Z4722,Z545,Z545⟩,⟨Z1393,(R Z5392 u90 90),Z1393,Z1393⟩,⟨Z2250,(R Z6130 u28 28),Z2250,Z2250⟩,⟨Z3328,(R (R Z7479 u104 104) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),Z5022,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5525 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2446,(R Z6474 u104 104),Z2446,Z2446⟩,⟨Z3551,(R (R Z7843 u104 104) u108 108),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z785 76),(R Z5060 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1751,(R Z5564 u93 93),Z1751,Z1751⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z6634 u104 104),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z974 52),(R Z5159 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z1897 u53 53),Z5691,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2761 117),Z6919,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4391 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1217,(R (R Z5330 u90 90) u93 93),Z1217,Z1217⟩,⟨(R u121 Z2121 121),Z5856,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),(R Z7217 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z620,(R (R Z4938 u90 90) u93 93),Z620,Z620⟩,⟨Z1554,(R Z5419 u93 93),Z1554,Z1554⟩,⟨Z2336,Z6234,Z2336,Z2336⟩,⟨Z3388,(R Z7594 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,(R (R Z5082 u84 84) u90 90),Z808,Z808⟩,⟨Z1788,(R Z5586 u93 93),Z1788,Z1788⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6744 u108 108),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z293,(R Z4150 u84 84),Z293,Z293⟩,⟨(R Z1070 u93 93),(R Z5190 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1959,Z5742,Z1959,Z1959⟩,⟨(R u117 Z2853 117),(R Z6972 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z459,Z4485,Z459,Z459⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5347 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2185 u108 108),Z5998,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7300,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z657,(R Z4969 u93 93),Z657,Z657⟩,⟨Z1598,Z5457,Z1598,Z1598⟩,⟨(R u126 Z2394 126),Z6326,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,(R Z7694 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z875,(R (R Z5110 u84 84) u93 93),Z875,Z875⟩,⟨Z1818,Z5629,Z1818,Z1818⟩,⟨Z2659,(R Z6835 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z318 71),(R Z4187 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5228 u93 93),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z5778,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,(R (R Z7027 u104 104) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R Z518 u12 12),Z4616,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1378,(R Z5379 u90 90),Z1378,Z1378⟩,⟨Z2235,Z6074,Z2235,Z2235⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7418 u104 104),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),Z4995,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5509 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2430,Z6398,Z2430,Z2430⟩,⟨Z3505,(R (R Z7755 u28 28) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R Z5133 u84 84),Z926,Z926⟩,⟨(R u52 Z1834 52),Z5661,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2676 52),Z6889,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4295 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z5283,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2051,Z5814,Z2051,Z2051⟩,⟨(R u121 Z2953 121),Z7075,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4907 u84 84) u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1439 76),(R Z5397 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2259,Z6146,Z2259,Z2259⟩,⟨Z3351,(R Z7508 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z739 71),Z5035,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z5531 u93 93),Z1712,Z1712⟩,⟨Z2451,Z6502,Z2451,Z2451⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z791 76),(R Z5070 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1755,(R Z5569 u93 93),Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R (R Z6674 u104 104) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4059 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z982,(R Z5166 u84 84),Z982,Z982⟩,⟨(R u117 Z1909 117),Z5696,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6925,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4403 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,(R (R Z5334 u90 90) u93 93),Z1228,Z1228⟩,⟨(R u121 Z2128 121),Z5868,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R (R Z7252 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z629,(R Z4942 u90 90),Z629,Z629⟩,⟨Z1560,(R Z5426 u93 93),Z1560,Z1560⟩,⟨(R Z2345 u125 125),(R Z6254 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3415,(R Z7633 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R Z5087 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,Z5600,Z1794,Z1794⟩,⟨(R u52 Z2616 52),(R Z6760 u108 108),(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨Z297,(R Z4156 u84 84),Z297,Z297⟩,⟨Z1082,(R Z5196 u90 90),Z1082,Z1082⟩,⟨(R (R Z1974 u104 104) u118 118),Z5755,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2857,(R Z6982 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z467 76),Z4556,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,(R Z5353 u90 90),Z1358,Z1358⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7322 u28 28),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4974 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1603 u93 93),Z5471,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2404,Z6346,Z2404,Z2404⟩,⟨Z3470,(R Z7718 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z885,(R Z5115 u84 84),Z885,Z885⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨(R Z2663 u116 116),Z6856,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4256 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5236,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5786,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u52 Z2897 52),Z7042,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z523 76),Z4668,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1385,(R Z5383 u90 90),Z1385,Z1385⟩,⟨(R Z2239 u108 108),Z6090,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3263 u125 125),(R Z7434 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z707 7),Z5001,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5513 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z6422,Z2435,Z2435⟩,⟨Z3521,(R Z7782 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z941,(R Z5138 u84 84),Z941,Z941⟩,⟨(R u52 Z1838 52),Z5666,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2680 52),Z6893,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4315 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z5300,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,Z5827,Z2055,Z2055⟩,⟨(R u121 Z2961 121),(R Z7153 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4914 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1461,(R Z5402 u90 90),Z1461,Z1461⟩,⟨(R Z2268 u12 12),Z6170,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3357,(R (R Z7527 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z5041,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5545 u93 93),Z1729,Z1729⟩,⟨Z2459,(R Z6534 u28 28),Z2459,Z2459⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1760,(R Z5574 u93 93),Z1760,Z1760⟩,⟨(R u121 Z2548 121),(R Z6698 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z269,Z4093,Z269,Z269⟩,⟨Z1023,(R Z5176 u84 84),Z1023,Z1023⟩,⟨Z1924,Z5701,Z1924,Z1924⟩,⟨Z2830,Z6935,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z422 65),(R Z4415 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,(R (R Z5339 u90 90) u93 93),Z1232,Z1232⟩,⟨Z2145,Z5966,Z2145,Z2145⟩,⟨(R u121 Z3048 121),(R Z7273 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z647,(R Z4947 u90 90),Z647,Z647⟩,⟨Z1574,Z5437,Z1574,Z1574⟩,⟨(R u126 Z2380 126),(R Z6278 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,(R (R Z7648 u28 28) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5099 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1803,Z5607,Z1803,Z1803⟩,⟨Z2625,(R Z6796 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z306 7),(R Z4168 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R Z5203 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5761,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2862 117),(R Z6993 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 Z479 76),Z4577,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1369,(R Z5360 u90 90),Z1369,Z1369⟩,⟨Z2207,Z6042,Z2207,Z2207⟩,⟨Z3231,(R (R Z7357 u28 28) u104 104),Z3231,Z3231⟩⟩,⟨⟨Z680,Z4980,Z680,Z680⟩,⟨Z1614,Z5489,Z1614,Z1614⟩,⟨Z2413,(R Z6362 u28 28),Z2413,Z2413⟩,⟨Z3488,(R Z7729 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5124 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1826 52),Z5642,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2668 52),(R Z6865 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4264 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z5245,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2032,Z5797,Z2032,Z2032⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7058 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z531,Z4688,Z531,Z531⟩,⟨Z1389,(R Z5388 u90 90),Z1389,Z1389⟩,⟨Z2244,Z6114,Z2244,Z2244⟩,⟨Z3322,(R (R Z7449 u28 28) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),Z5015,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5518 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,Z6450,Z2440,Z2440⟩,⟨Z3546,(R (R Z7808 u104 104) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3863,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z961,(R Z5148 u84 84),Z961,Z961⟩,⟨(R (R Z1867 u104 104) u116 116),Z5672,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u52 Z2684 52),(R Z6897 u108 108),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4359,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1191,(R Z5314 u90 90),Z1191,Z1191⟩,⟨(R u57 Z2089 57),Z5841,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7177,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4919 u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5407 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6186,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,(R Z7578 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z754,Z5046,Z754,Z754⟩,⟨Z1739,(R Z5550 u93 93),Z1739,Z1739⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6550 u28 28) u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u12 12),(R (R Z5057 u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1746,(R Z5557 u93 93),Z1746,Z1746⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6586 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R Z190 u84 84),Z3880,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z969,(R Z5155 u84 84),Z969,Z969⟩,⟨Z1893,Z5680,Z1893,Z1893⟩,⟨(R u52 Z2691 52),Z6908,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4383 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1207,(R (R Z5327 u90 90) u93 93),Z1207,Z1207⟩,⟨(R u121 Z2115 121),Z5851,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),Z7193,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4931,Z599,Z599⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5416 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2330,(R Z6214 u104 104),Z2330,Z2330⟩,⟨Z3384,(R Z7591 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z802 76),(R (R Z5079 u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1765,(R Z5580 u93 93),Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6727 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z290,(R (R Z4135 u84 84) u93 93),Z290,Z290⟩,⟨(R u117 Z1053 117),(R Z5184 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5733,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2850,(R Z6942 u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z431 65),Z4443,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5344 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z5986,Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z7296,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z653,Z4960,Z653,Z653⟩,⟨Z1586,Z5447,Z1586,Z1586⟩,⟨(R u126 Z2390 126),Z6314,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,(R Z7691 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R Z5107 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,Z5618,Z1815,Z1815⟩,⟨Z2656,(R Z6825 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z315 7),(R Z4180 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5222 u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z5774,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2868,(R Z7005 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R Z514 u12 12),Z4598,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1375,(R Z5375 u90 90),Z1375,Z1375⟩,⟨Z2232,(R Z6062 u28 28),Z2232,Z2232⟩,⟨Z3255,(R (R Z7388 u104 104) u108 108),Z3255,Z3255⟩⟩,⟨⟨Z693,Z4990,Z693,Z693⟩,⟨Z1649,Z5498,Z1649,Z1649⟩,⟨Z2427,(R Z6382 u104 104),Z2427,Z2427⟩,⟨Z3500,(R (R Z7750 u28 28) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5129 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1831,Z5655,Z1831,Z1831⟩,⟨(R u52 Z2673 52),Z6886,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4284 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z5270,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,Z5806,Z2044,Z2044⟩,⟨(R u121 Z2949 121),Z7071,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4724,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1426 76),(R Z5394 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2253,Z6134,Z2253,Z2253⟩,⟨Z3337,Z7490,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),Z5027,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z5526 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2448,(R Z6478 u108 108),Z2448,Z2448⟩,⟨Z3563,(R (R Z7845 u104 104) u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z787,(R Z5062 u84 84),Z787,Z787⟩,⟨Z1752,(R Z5565 u93 93),Z1752,Z1752⟩,⟨Z2507,(R Z6638 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R Z5160 u84 84),Z976,Z976⟩,⟨(R u117 Z1900 117),Z5692,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2764 117),Z6920,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z387,(R Z4392 u93 93),Z387,Z387⟩,⟨Z1222,(R (R Z5331 u90 90) u93 93),Z1222,Z1222⟩,⟨(R u121 Z2123 121),Z5860,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),(R Z7233 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z621,(R Z4939 u90 90),Z621,Z621⟩,⟨Z1555,(R Z5420 u93 93),Z1555,Z1555⟩,⟨Z2339,Z6238,Z2339,Z2339⟩,⟨Z3390,(R Z7596 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R (R Z5083 u84 84) u90 90),Z811,Z811⟩,⟨Z1790,Z5595,Z1790,Z1790⟩,⟨(R Z2611 u118 118),Z6748,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z294,(R Z4151 u84 84),Z294,Z294⟩,⟨Z1076,(R Z5193 u90 90),Z1076,Z1076⟩,⟨Z1968,Z5750,Z1968,Z1968⟩,⟨(R u117 Z2854 117),(R Z6977 u104 104),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z460,Z4487,Z460,Z460⟩,⟨(R u30 Z1305 30),(R Z5349 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2186 u108 108),Z6002,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7302 u104 104),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4970 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1600 u93 93),Z5464,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2396,(R Z6330 u104 104),Z2396,Z2396⟩,⟨Z3447,(R Z7700 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z877,(R (R Z5112 u84 84) u93 93),Z877,Z877⟩,⟨Z1819,Z5631,Z1819,Z1819⟩,⟨(R Z2660 u116 116),(R (R Z6844 u28 28) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4192 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z5229 u93 93),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5780,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u52 Z2884 52),(R Z7031 u108 108),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z519,Z4649,Z519,Z519⟩,⟨Z1379,(R Z5380 u90 90),Z1379,Z1379⟩,⟨(R Z2236 u108 108),Z6078,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7424 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4996,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5510 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2431,Z6406,Z2431,Z2431⟩,⟨Z3506,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,(R Z5135 u84 84),Z935,Z935⟩,⟨(R u52 Z1835 52),Z5662,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2677 52),Z6890,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4304 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z5292,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,Z5815,Z2052,Z2052⟩,⟨(R u121 Z2955 121),(R Z7078 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4909 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5398 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2264 u12 12),(R Z6150 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3352,(R Z7512 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R Z5540 u93 93),Z1723,Z1723⟩,⟨Z2452,(R Z6514 u104 104),Z2452,Z2452⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z794,(R Z5071 u84 84),Z794,Z794⟩,⟨Z1757,(R Z5570 u93 93),Z1757,Z1757⟩,⟨(R u121 Z2542 121),(R Z6678 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z983 52),(R Z5172 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u117 Z1911 117),Z5697,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6927 u104 104),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4404 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R (R Z5335 u90 90) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2131,Z5954,Z2131,Z2131⟩,⟨(R u121 Z3045 121),(R (R Z7253 u28 28) u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z632,(R Z4943 u90 90),Z632,Z632⟩,⟨Z1564,(R Z5429 u93 93),Z1564,Z1564⟩,⟨(R Z2346 u125 125),Z6258,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3417,(R Z7639 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z5095 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,Z5601,Z1796,Z1796⟩,⟨(R u52 Z2619 52),Z6767,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4162 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u30 Z1084 30),(R Z5200 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z1975 u118 118),Z5756,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2858,Z6985,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z470 76),Z4564,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1363 u28 28),(R Z5354 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2194,Z6030,Z2194,Z2194⟩,⟨(R u126 Z3205 126),Z7346,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4976 u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1604,Z5475,Z1604,Z1604⟩,⟨Z2407,Z6350,Z2407,Z2407⟩,⟨Z3471,(R (R Z7723 u104 104) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z887,(R Z5120 u84 84),Z887,Z887⟩,⟨Z1823,Z5637,Z1823,Z1823⟩,⟨(R Z2664 u116 116),(R Z6858 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4259 u90 90) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),Z5237,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z5790,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z7048 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),Z4676,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1386,(R Z5384 u90 90),Z1386,Z1386⟩,⟨(R Z2240 u108 108),Z6102,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3317,Z7437,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),Z5006,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5514 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,(R Z6430 u104 104),Z2437,Z2437⟩,⟨Z3522,(R (R Z7787 u104 104) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3859,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z942,(R Z5141 u84 84),Z942,Z942⟩,⟨Z1848,Z5667,Z1848,Z1848⟩,⟨(R u52 Z2681 52),Z6894,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4316 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2056,Z5836,Z2056,Z2056⟩,⟨(R u121 Z2962 121),(R Z7158 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4915 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5403 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2295,Z6174,Z2295,Z2295⟩,⟨Z3359,(R Z7528 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),Z5042,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,(R Z5546 u93 93),Z1734,Z1734⟩,⟨Z2461,(R Z6538 u28 28),Z2461,Z2461⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z798,(R (R Z5075 u84 84) u90 90),Z798,Z798⟩,⟨Z1761,(R Z5575 u93 93),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6713,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z270,(R (R Z4126 u84 84) u90 90),Z270,Z270⟩,⟨Z1044,(R Z5178 u84 84),Z1044,Z1044⟩,⟨Z1925,Z5705,Z1925,Z1925⟩,⟨Z2832,(R Z6936 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z424 65),(R Z4416 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1233 u84 84),(R Z5340 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2151,Z5970,Z2151,Z2151⟩,⟨(R u121 Z3055 121),(R Z7278 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4949 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1578,Z5438,Z1578,Z1578⟩,⟨(R u126 Z2382 126),Z6294,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,(R Z7649 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R Z5102 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5608,Z1805,Z1805⟩,⟨Z2632,Z6807,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),(R Z4170 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R Z5205 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5768,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2863 117),(R Z6995 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z481 76),Z4579,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1370,(R Z5361 u90 90),Z1370,Z1370⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7358 u28 28) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z682,Z4981,Z682,Z682⟩,⟨(R u30 Z1620 30),Z5492,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2422,Z6366,Z2422,Z2422⟩,⟨Z3489,(R (R Z7737 u28 28) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5125 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,Z5644,Z1827,Z1827⟩,⟨(R u52 Z2669 52),(R (R Z6874 u104 104) u108 108),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4266 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z5248,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2033,Z5799,Z2033,Z2033⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z7059,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z532,Z4700,Z532,Z532⟩,⟨Z1390,(R Z5389 u90 90),Z1390,Z1390⟩,⟨Z2245,Z6118,Z2245,Z2245⟩,⟨Z3324,(R Z7456 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z719 7),Z5018,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z5519 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,(R Z6454 u28 28),Z2441,Z2441⟩,⟨Z3547,(R (R Z7823 u104 104) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3864,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z964 u84 84),(R Z5150 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5673,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u52 Z2685 52),Z6898,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4371 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1193,(R Z5321 u90 90),Z1193,Z1193⟩,⟨(R u57 Z2091 57),Z5842,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7178 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4921 u90 90),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5409 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6194 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,(R Z7584 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z758,Z5048,Z758,Z758⟩,⟨Z1740,(R Z5552 u93 93),Z1740,Z1740⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6554 u28 28) u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z782,(R Z5058 u84 84),Z782,Z782⟩,⟨Z1749,(R Z5561 u93 93),Z1749,Z1749⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6610 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R Z5156 u84 84),Z971,Z971⟩,⟨(R Z1894 u53 53),Z5686,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2757 117),(R Z6912 u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4384 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,(R (R Z5328 u90 90) u93 93),Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z5854,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),(R Z7197 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,Z4935,Z609,Z609⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5417 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2332,(R Z6218 u108 108),Z2332,Z2332⟩,⟨Z3385,(R (R Z7592 u28 28) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z803 76),(R (R Z5080 u84 84) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1773,(R Z5584 u93 93),Z1773,Z1773⟩,⟨Z2596,Z6731,Z2596,Z2596⟩⟩,⟨⟨Z291,(R (R Z4136 u84 84) u93 93),Z291,Z291⟩,⟨(R u117 Z1056 117),(R Z5185 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,Z5736,Z1955,Z1955⟩,⟨(R Z2851 u53 53),(R Z6955 u108 108),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z436,Z4444,Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5345 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2180,(R Z5990 u28 28),Z2180,Z2180⟩,⟨(R u121 Z3060 121),(R Z7297 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z654,(R Z4966 u93 93),Z654,Z654⟩,⟨Z1588,Z5452,Z1588,Z1588⟩,⟨(R u126 Z2391 126),Z6318,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,(R (R Z7692 u28 28) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,(R (R Z5108 u84 84) u93 93),Z859,Z859⟩,⟨Z1816,Z5622,Z1816,Z1816⟩,⟨Z2657,Z6826,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z316 7),(R Z4182 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5223 u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),Z5776,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2869,(R Z7017 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R Z515 u12 12),Z4600,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1376,(R Z5376 u90 90),Z1376,Z1376⟩,⟨Z2233,Z6066,Z2233,Z2233⟩,⟨Z3256,(R Z7401 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R Z699 u94 94),Z4993,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1653 u94 94),Z5502,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2428,(R Z6386 u108 108),Z2428,Z2428⟩,⟨Z3501,(R Z7753 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z922,(R Z5131 u84 84),Z922,Z922⟩,⟨(R u52 Z1832 52),Z5657,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2674 52),Z6887,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4288 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z5275,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2046,Z5809,Z2046,Z2046⟩,⟨(R u121 Z2951 121),(R Z7072 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4904 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1427,(R Z5395 u90 90),Z1427,Z1427⟩,⟨Z2254,Z6138,Z2254,Z2254⟩,⟨Z3339,(R Z7491 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z733 71),Z5028,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z5529 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,Z6490,Z2449,Z2449⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z788,(R Z5066 u84 84),Z788,Z788⟩,⟨Z1753,(R Z5566 u93 93),Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z6642,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4050 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z977 52),(R Z5162 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1902,Z5693,Z1902,Z1902⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6922 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4396 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,(R (R Z5332 u90 90) u93 93),Z1223,Z1223⟩,⟨(R u121 Z2125 121),Z5861,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),(R Z7234 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z625,(R Z4940 u90 90),Z625,Z625⟩,⟨Z1557,(R Z5424 u93 93),Z1557,Z1557⟩,⟨(R Z2342 u125 125),Z6242,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3412,(R Z7613 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z5085 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z5597,Z1791,Z1791⟩,⟨(R (R Z2612 u116 116) u118 118),Z6752,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z295,(R Z4152 u84 84),Z295,Z295⟩,⟨Z1077,(R (R Z5194 u90 90) u93 93),Z1077,Z1077⟩,⟨(R (R Z1971 u104 104) u118 118),Z5753,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u117 Z2855 117),(R Z6978 u108 108),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z461 u12 12),Z4506,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5350 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2187,(R Z6010 u104 104),Z2187,Z2187⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7303 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4972 u93 93),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1601 u93 93),Z5466,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2401,(R Z6334 u108 108),Z2401,Z2401⟩,⟨Z3449,(R Z7713 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z879,(R (R Z5113 u84 84) u93 93),Z879,Z879⟩,⟨Z1820,Z5633,Z1820,Z1820⟩,⟨(R Z2661 u116 116),(R Z6851 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4200 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5232 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z5781,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u52 Z2885 52),Z7037,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z520 76),Z4652,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1381,(R Z5381 u90 90),Z1381,Z1381⟩,⟨(R Z2237 u108 108),(R Z6082 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7429 u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),Z4999,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5511 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2432,(R Z6410 u28 28),Z2432,Z2432⟩,⟨Z3517,(R (R Z7763 u28 28) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3841,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,(R Z5136 u84 84),Z938,Z938⟩,⟨Z1836,Z5663,Z1836,Z1836⟩,⟨(R u52 Z2678 52),(R Z6891 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4307 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z5296,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,Z5817,Z2053,Z2053⟩,⟨(R u121 Z2956 121),(R Z7097 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4911 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u30 Z1450 30),(R Z5400 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2266 u12 12),(R Z6154 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3353,(R Z7518 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z5037,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R Z5542 u93 93),Z1724,Z1724⟩,⟨Z2453,(R Z6518 u108 108),Z2453,Z2453⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z795 76),(R Z5072 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1758,(R Z5571 u93 93),Z1758,Z1758⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6686 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z247,(R Z4067 u93 93),Z247,Z247⟩,⟨(R u52 Z986 52),(R Z5173 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u117 Z1914 117),Z5699,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6928 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4411 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1230 u84 84),(R (R Z5337 u90 90) u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R Z7254 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z638,(R Z4945 u90 90),Z638,Z638⟩,⟨Z1566,Z5431,Z1566,Z1566⟩,⟨(R Z2347 u125 125),Z6262,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3420,(R Z7643 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z5096 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z5603,Z1797,Z1797⟩,⟨(R u52 Z2620 52),Z6793,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4163 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z5201 u90 90),Z1088,Z1088⟩,⟨(R (R Z1976 u104 104) u118 118),Z5758,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2859,(R Z6987 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z473,Z4566,Z473,Z473⟩,⟨(R Z1365 u28 28),(R Z5356 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2196,Z6034,Z2196,Z2196⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z7348 u104 104),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4977 u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1605 u93 93),Z5480,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2409,Z6354,Z2409,Z2409⟩,⟨Z3472,(R Z7724 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R Z5121 u84 84),Z897,Z897⟩,⟨(R u52 Z1824 52),Z5638,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2665,(R Z6859 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4260 u90 90) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z5240,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z5793,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7055,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),Z4684,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1387,(R Z5385 u90 90),Z1387,Z1387⟩,⟨Z2241,Z6106,Z2241,Z2241⟩,⟨Z3318,Z7438,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),Z5012,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5515 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2438,(R Z6434 u108 108),Z2438,Z2438⟩,⟨Z3524,(R Z7798 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3860,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z943,(R Z5142 u84 84),Z943,Z943⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5669,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u52 Z2682 52),Z6895,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4332,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5302,Z1182,Z1182⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R (R Z7163 u104 104) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4916 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5405 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2310,Z6178,Z2310,Z2310⟩,⟨Z3372,(R Z7534 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),Z5044,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R Z5548 u93 93),Z1735,Z1735⟩,⟨Z2463,(R Z6542 u28 28),Z2463,Z2463⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z799,(R (R Z5076 u84 84) u90 90),Z799,Z799⟩,⟨Z1762,(R Z5576 u93 93),Z1762,Z1762⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6714,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z287,(R (R Z4127 u84 84) u90 90),Z287,Z287⟩,⟨(R Z1046 u53 53),(R Z5180 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1928,Z5706,Z1928,Z1928⟩,⟨Z2834,Z6937,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z427 65),Z4421,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1234 u84 84),(R Z5341 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5974,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3056 121),(R (R Z7283 u104 104) u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4950 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1579,Z5440,Z1579,Z1579⟩,⟨(R u126 Z2384 126),Z6298,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R Z7668 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R (R Z5103 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z5610,Z1808,Z1808⟩,⟨Z2651,(R Z6808 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z309 7),(R Z4172 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R Z5206 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5769,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2864 117),(R (R Z6996 u28 28) u104 104),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z484,Z4582,Z484,Z484⟩,⟨Z1372,(R Z5370 u90 90),Z1372,Z1372⟩,⟨Z2226,Z6050,Z2226,Z2226⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7359 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z683,Z4984,Z683,Z683⟩,⟨Z1637,Z5493,Z1637,Z1637⟩,⟨Z2423,Z6370,Z2423,Z2423⟩,⟨Z3493,(R Z7742 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z913 u84 84),(R Z5126 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 Z1828 52),Z5646,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2670 52),(R Z6878 u108 108),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4275 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z5251,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,Z5800,Z2038,Z2038⟩,⟨(R u57 Z2945 57),Z7061,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,Z4702,Z535,Z535⟩,⟨Z1391,(R Z5390 u90 90),Z1391,Z1391⟩,⟨Z2247,Z6122,Z2247,Z2247⟩,⟨Z3325,(R Z7469 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z5019,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5520 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2443,Z6462,Z2443,Z2443⟩,⟨Z3548,(R Z7826 u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3866,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z966 u84 84),(R Z5151 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5677,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u52 Z2686 52),Z6900,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4372 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1200,(R Z5322 u90 90),Z1200,Z1200⟩,⟨(R u57 Z2093 57),Z5844,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7179,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4923 u93 93),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5410 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2323,Z6198,Z2323,Z2323⟩,⟨Z3378,(R Z7588 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z761,Z5049,Z761,Z761⟩,⟨Z1741,(R Z5553 u93 93),Z1741,Z1741⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6558 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38584 ok38584)
