import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28105 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 126455515504802) (lf 954875276826345512) (lf 126455515504802) (lf 126455515504802)) (node (lf 129206375243971) (lf 9150611997831264501844) (lf 129206375243971) (lf 129206375243971)) (node (lf 59930565173291) (lf 8781370839695903424538) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 81000834017446539126980612) (lf 1026920779927552054) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 8265060173910305767468) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 136355146301546) (lf 121510599237781) (lf 121510599237781)) (lf 111830139851395718072385586)) (node (node (lf 14295408773) (lf 15301959780) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115739) (lf 981890277923356730) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066907) (lf 1130500274231050272) (lf 122610245066907) (lf 122610245066907)) (lf 3449251)) (node (node (lf 88521223348365) (lf 8855419025868775440412) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571876035) (lf 8634031099575349706824) (lf 125907571876035) (lf 125907571876035)) (node (lf 9445746397716005191840) (lf 1130522267014070342) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440961))) (node (node (node (lf 1204363) (lf 85771235426332) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 1035945568885194792) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 8855464093750886432854) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444022773874507946) (lf 828753601639006240) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 647199) (lf 981890281211904064) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 8634103141776224976940) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577650887) (lf 1130507969201946632) (lf 16577650887) (lf 16577650887)) (lf 8121147479)) (node (node (lf 1777813) (lf 1053928081825529884) (lf 1777813) (lf 1777813)) (node (lf 11732412989545260630046) (lf 14227767354) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820749) (lf 138003608223780) (lf 6241820749) (lf 6241820749)) (lf 3244303)) (node (node (lf 12819112095) (lf 136349911810076) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172896167501956) (lf 8855491107652069310536) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076771388835266596) (lf 828753600028393480) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375437))) (node (node (node (lf 9463472261) (lf 10470121500) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 1080989262411497512) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758963857) (lf 9150639022727563657306) (lf 13758963857) (lf 13758963857)) (node (lf 16175177957) (lf 828759099599880230) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 13422911560) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 1116992771199549494) (lf 1466531) (lf 1466531)) (node (lf 12691900407449987481672) (lf 101164466003980) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 136905708208312)) (node (node (lf 1269787) (lf 918820090991296540) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 15704342586) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034719) (lf 1130512369530224682) (lf 53332690034719) (lf 53332690034719)) (lf 3244321)) (node (node (lf 10625756967207516225552) (lf 1035927976698888232) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 828747003226963980) (lf 135805726941383) (lf 135805726941383)) (lf 3162463))) (node (node (node (lf 13490004101) (lf 94567328596012) (lf 13490004101) (lf 13490004101)) (node (lf 129754184654988) (lf 100067101294636) (lf 129754184654988) (lf 129754184654988)) (node (lf 6107619411) (lf 9150621013826612281444) (lf 6107619411) (lf 6107619411)) (node (lf 131957436268774) (lf 891813893100847152) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1269907) (lf 1008923973604081750) (lf 1269907) (lf 1269907)) (node (lf 12416639143) (lf 8855446061760190873654) (lf 12416639143) (lf 12416639143)) (node (lf 16711885001) (lf 1130491477735243802) (lf 16711885001) (lf 16711885001)) (lf 1941725)) (node (node (lf 981871590655615114) (lf 8412634117704157593628) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15235326147) (lf 8855464081656258527296) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457348696) (lf 138003206307928) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244337)) (node (node (lf 2886000675) (lf 963875879145439272) (lf 2886000675) (lf 2886000675)) (node (lf 14564270277) (lf 8412679184486756958292) (lf 14564270277) (lf 14564270277)) (node (lf 8121016361) (lf 7969759128750899150860) (lf 8121016361) (lf 8121016361)) (lf 3391851)))) (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 1117004865827602472) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053954476615417994) (lf 126458065109076) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 61030076604459) (lf 7010528444612839030810) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 12214951990) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 9150503889449974857772) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573217428) (lf 137999850315814) (lf 990910679573217428) (lf 990910679573217428)) (lf 2023603)) (node (node (lf 14295474325) (lf 15436177510) (lf 14295474325) (lf 14295474325)) (node (lf 94905178115550791936065562) (lf 1116998268757737530) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675162) (lf 1130512368859136032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178761)) (node (node (lf 990879889489084556) (lf 8486511165991677591580) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840344261) (lf 9150548940839411433544) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 1130525565817438282) (lf 7181492323) (lf 7181492323)) (lf 3178821))) (node (node (node (lf 1597587) (lf 864776899690758172) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1008926169741606952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738445) (lf 9150621006130030886998) (lf 14832738445) (lf 14832738445)) (node (lf 7315742797) (lf 101166210138148) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302673) (lf 1053947875249963072) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 8855473077860397006892) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603593) (lf 1130522262853320712) (lf 48934106603593) (lf 48934106603593)) (lf 7986667575)) (node (node (lf 1515657) (lf 774704901707366428) (lf 1515657) (lf 1515657)) (node (lf 105565935485086) (lf 1035947767908483130) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832853205) (lf 138001058676774) (lf 14832853205) (lf 14832853205)) (lf 3178773)) (node (node (lf 14966579355) (lf 954857684640038952) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 131954818023496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757741859012) (lf 828755799051681800) (lf 129757741859012) (lf 129757741859012)) (lf 3539277))) (node (node (node (lf 13221601413) (lf 109960491499560) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 1080990361923141672) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079625) (lf 8486529217773582450784) (lf 16175079625) (lf 16175079625)) (node (lf 15906676909) (lf 891813892429758502) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187981) (lf 1026932874555457612) (lf 1187981) (lf 1187981)) (node (lf 1507506) (lf 109963377180726) (lf 1507506) (lf 1507506)) (node (lf 123709622509769) (lf 1130514566540247052) (lf 123709622509769) (lf 123709622509769)) (lf 1007707)) (node (node (lf 50029725442067) (lf 1116978477548388380) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027620231119024) (lf 8043699256020504772672) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12913148743045081579550) (lf 1130534359763107882) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162407)) (node (node (lf 15100813471) (lf 12214255656) (lf 15100813471) (lf 15100813471)) (node (lf 5973286983) (lf 9150611993433217990732) (lf 5973286983) (lf 5973286983)) (node (lf 1071983720075411622) (lf 828750301761896460) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375457))) (node (node (node (lf 221195) (lf 1008900883859898412) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 1026915279751823404) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 128658162139236) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 891817192172601406) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 1053962168901124186) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 8855464076158700388406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52233044189211) (lf 1130500273828397082) (lf 52233044189211) (lf 52233044189211)) (lf 17249018049)) (node (node (lf 18143888236565) (lf 7896161312436369653788) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 126456722931776) (lf 14161633475) (lf 14161633475)) (node (lf 15101321437) (lf 1130512370872401982) (lf 15101321437) (lf 15101321437)) (lf 3424567)) (node (node (lf 15235080355) (lf 1080969471201902632) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 8634058127770183745620) (lf 1663051) (lf 1663051)) (node (lf 7584129065) (lf 7010456383720266088468) (lf 7584129065) (lf 7584129065)) (lf 3211631)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 1008922871206674472) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 131955623329876) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 972878684917268506) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7527046280383705464964) (lf 123154631229498) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 8855392013067104190508) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 1130480481410842632) (lf 1761367) (lf 1761367)) (lf 1859795)) (node (node (lf 1761439) (lf 1117024658312331376) (lf 1761439) (lf 1761439)) (node (lf 4362575917) (lf 1080973869248479290) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1130534359092019232) (lf 1810525) (lf 1810525)) (lf 3293449)) (node (node (lf 2214846491) (lf 8855464061865049227292) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 123158724870216) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 6125012661583527231496) (lf 15369789603) (lf 15369789603)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 963856091493089308) (lf 1409359877) (lf 1409359877)) (node (lf 129204361732267) (lf 1026943867054456872) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 8634085152666482901082) (lf 5302214727) (lf 5302214727)) (node (lf 7584194605) (lf 101166478606372) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433759) (lf 12886040640) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 9150638997438796218412) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426882121) (lf 1130488178260787212) (lf 66526426882121) (lf 66526426882121)) (lf 16577781975)) (node (node (lf 14563942549) (lf 8855211860285916020764) (lf 14563942549) (lf 14563942549)) (node (lf 35738356260913) (lf 1117015860944044090) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305037) (lf 1130514568285077542) (lf 15101305037) (lf 15101305037)) (lf 3162395)) (node (node (lf 1318945) (lf 1116987273641295912) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 8855392030659290234956) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449927751) (lf 972878683709308936) (lf 7449927751) (lf 7449927751)) (lf 3490133))) (node (node (node (lf 581639) (lf 126450682626059) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 1117021358502264872) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131956429390024) (lf 8855473106447699329120) (lf 131956429390024) (lf 131956429390024)) (node (lf 62129856929871) (lf 1071957877524906022) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1319057) (lf 1117004867103031372) (lf 1319057) (lf 1319057)) (node (lf 1507476) (lf 9150539923744552026166) (lf 1507476) (lf 1507476)) (node (lf 14564384969) (lf 1130491477332590612) (lf 14564384969) (lf 14564384969)) (lf 892989)) (node (node (lf 85231410240267290920763402) (lf 8043645193033766928412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 116561118134336) (lf 1597507) (lf 1597507)) (node (lf 123160269373654) (lf 1130511270421233712) (lf 123160269373654) (lf 123160269373654)) (lf 3162411)) (node (node (lf 123705863938193) (lf 117653516009512) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166948361) (lf 9150621000632472748108) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584145509) (lf 6494001588452941152268) (lf 7584145509) (lf 7584145509)) (lf 3490145))) (node (node (node (lf 1269899) (lf 1080958477897957420) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 11543199788) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 8855491124144743727206) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248952559) (lf 1071961177267748926) (lf 17248952559) (lf 17248952559))) (node (node (lf 14295408787) (lf 1026943869671735392) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 126456051843126) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 1130512368456482842) (lf 52232909840411) (lf 52232909840411)) (lf 1157561459784024256)) (node (node (lf 18143888187405) (lf 8855392004271011168284) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 9150666030031676768320) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490593) (lf 1130525565012131902) (lf 141302345490593) (lf 141302345490593)) (lf 3440955)) (node (node (lf 55528357437477) (lf 954873077803057192) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 8412724220483030745172) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098313) (lf 7010483405318030360596) (lf 8121098313) (lf 8121098313)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 1080980466318344232) (lf 2751766537) (lf 2751766537)) (node (lf 12249124504285601153036) (lf 8412724221582542372950) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224444023324234498250) (lf 8191210137324945391642) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 385041) (lf 1138746) (lf 385041) (lf 385041)) (node (lf 91880723694654925561987088) (lf 117659287601196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881991) (lf 1130494775062216712) (lf 122610110881991) (lf 122610110881991)) (lf 991349)) (node (node (lf 117659959279762) (lf 918820090991149084) (lf 117659959279762) (lf 117659959279762)) (node (lf 35738356244535) (lf 1117004865827602490) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869853) (lf 138000520839204) (lf 6241869853) (lf 6241869853)) (lf 3244301)) (node (node (lf 6375596059) (lf 9150620974244193681436) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 9150611991234194735176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442819) (lf 101164196855816) (lf 15772442819) (lf 15772442819)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 1035913685531148316) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981860438154) (lf 1117015860944044072) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449731143) (lf 8634112174264247173210) (lf 7449731143) (lf 7449731143)) (node (lf 16175177963) (lf 882809985133166628) (lf 16175177963) (lf 16175177963))) (node (node (lf 2214731789) (lf 1008916277022687304) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 136350985551916) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769417) (lf 747674511809495052) (lf 66526963769417) (lf 66526963769417)) (lf 1693419988264583256)) (node (node (lf 12416458889) (lf 9150404801462079504412) (lf 12416458889) (lf 12416458889)) (node (lf 1441187619047702560) (lf 1053968763756265530) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832738461) (lf 1130500274902138922) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 53330676293661) (lf 954863182198259752) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457260597442) (lf 8855419052257054507084) (lf 126457260597442) (lf 126457260597442)) (node (lf 61029808365607) (lf 828743704692031500) (lf 61029808365607) (lf 61029808365607)) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 136348770959400) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768634470540) (lf 16643981352) (lf 96768634470540) (lf 96768634470540)) (node (lf 131956429357200) (lf 131956428636256) (lf 131956429357200) (lf 131956429357200)) (node (lf 132507192090855) (lf 972878685991010346) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1220755) (lf 1008922874092453972) (lf 1220755) (lf 1220755)) (node (lf 11437512784544503578662) (lf 9150548930943806783542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 1130507970007253012) (lf 14564368585) (lf 14564368585)) (lf 2056429)) (node (node (lf 120407194837147) (lf 105563585773596) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570617411) (lf 9150566950839874437184) (lf 5570617411) (lf 5570617411)) (node (lf 122610177982622) (lf 1130534360165761072) (lf 122610177982622) (lf 122610177982622)) (lf 3457325)) (node (node (lf 8265006124671624773776) (lf 136347495383080) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119310502125765) (lf 128656551526476) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121098343) (lf 6494019602851450667020) (lf 8121098343) (lf 8121098343)) (lf 3506533))) (node (node (node (lf 42333143965709) (lf 918834388870463542) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702699) (lf 9150449846254446313516) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632852) (lf 131956831289446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837104) (lf 7969903271426765963326) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537312389) (lf 15033524320) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 131953610063926) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357895706) (lf 1130534358689366042) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227907)) (node (node (lf 85837127663781805736230924) (lf 9150548916650155622428) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681079912863791333380) (lf 112163608428616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821465) (lf 1130522266879852612) (lf 17248821465) (lf 17248821465)) (lf 3277119)) (node (node (lf 88858040197222780681601030) (lf 1053952271081603112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 9150593983432754987092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605524254760) (lf 6272613645666841002010) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 126456052375714) (lf 1008918473160097832) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314784459) (lf 125358553464916) (lf 129207314784459) (lf 129207314784459)) (node (lf 59930564976683) (lf 747682203089272858) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81000834017453136398098442) (lf 1053942377691824182) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 8412634126500250615852) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 136355548954736) (lf 119311307415701) (lf 119311307415701)) (lf 2056439)) (node (node (lf 1745045) (lf 1080990363735162982) (lf 1745045) (lf 1745045)) (node (lf 34638576050203) (lf 1026926274868150330) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 138001058627616) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 121506840682637) (lf 9150566931048665137180) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 9150539933640156676168) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1130525565549002822) (lf 1859683) (lf 1859683)) (lf 3506497))) (node (node (node (lf 1335435) (lf 774704907143184412) (lf 1335435) (lf 1335435)) (node (lf 32438747488291) (lf 1080981565829988392) (lf 32438747488291) (lf 32438747488291)) (node (lf 14832738501) (lf 9150611998930776129622) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 855785095008075808) (lf 1941613) (lf 1941613))) (node (node (lf 647215) (lf 1008911878976176192) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 8855464070661142249516) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571270) (lf 1130511267736879112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147447)) (node (node (lf 1319049) (lf 1080949679992406044) (lf 1319049) (lf 1319049)) (node (lf 864796144030826654) (lf 1080981565829988410) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820701) (lf 138004682096676) (lf 6241820701) (lf 6241820701)) (lf 3260687)) (node (node (lf 14966595743) (lf 819749693805658152) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 9150639012831959007304) (lf 1630279) (lf 1630279)) (node (lf 129757741859012) (lf 7010510420318724866056) (lf 129757741859012) (lf 129757741859012)) (lf 3440973))) (node (node (node (lf 10000343173) (lf 94567328481320) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350187) (lf 1117018059967332392) (lf 33538393350187) (lf 33538393350187)) (node (lf 16175079629) (lf 128657491050586) (lf 16175079629) (lf 16175079629)) (node (lf 16175177933) (lf 7453277330577507614758) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940489) (lf 954875280517398604) (lf 9731940489) (lf 9731940489)) (node (lf 1466515) (lf 7379562420672666271798) (lf 1466515) (lf 1466515)) (node (lf 123709622509781) (lf 1130507969470382092) (lf 123709622509781) (lf 123709622509781)) (lf 140754200232120)) (node (node (lf 32437673631771) (lf 981870486714007580) (lf 32437673631771) (lf 32437673631771)) (node (lf 141300197744801) (lf 16107044922) (lf 141300197744801) (lf 141300197744801)) (node (lf 105784551419033653416149022) (lf 1130514568553513002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277089)) (node (node (lf 10805829789) (lf 1053942375476805672) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964805) (lf 123158993305676) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 7010456379322219577356) (lf 131407143297191) (lf 131407143297191)) (lf 3211615))) (node (node (node (lf 109960827576452) (lf 864785695783780396) (lf 109960827576452) (lf 109960827576452)) (node (lf 1433647) (lf 864785690750566444) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 126459138850916) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268718) (lf 972878686393663536) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1466515) (lf 1008926172627337306) (lf 1466515) (lf 1466515)) (node (lf 12819292339) (lf 9150593966940080570422) (lf 12819292339) (lf 12819292339)) (node (lf 9150593986187843240136) (lf 137999044345882) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 140754267504860)) (node (node (lf 981870491076804746) (lf 8855355975473992138780) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624729795) (lf 125357211287616) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517664) (lf 138003608961118) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309873)) (node (node (lf 6644097059) (lf 981890277923356712) (lf 6644097059) (lf 6644097059)) (node (lf 13490495625) (lf 8855401042256591503444) (lf 13490495625) (lf 13490495625)) (node (lf 6912811049) (lf 855785093665898508) (lf 6912811049) (lf 6912811049)) (lf 3441003)))) (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (node (lf 22542605918217) (lf 13690830888) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173263995018) (lf 8855491114249139077204) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 58830516477995) (lf 7453250302382673575962) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552966797) (lf 105557411708935) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 112161729380396) (lf 16040583343) (lf 16040583343)) (node (lf 972894631594852500) (lf 138000118751274) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056419)) (node (node (lf 14295408773) (lf 1080992562758418538) (lf 14295408773) (lf 14295408773)) (node (lf 4362575931) (lf 12885426234) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029609626) (lf 1130514567882424352) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529)) (node (node (lf 990878240020267148) (lf 8855446047466539712540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377215173) (lf 117661166649416) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 1130534361910591562) (lf 15504023779) (lf 15504023779)) (lf 3195205))) (node (node (node (lf 1597603) (lf 900805696709787676) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1053962166686400552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480269) (lf 126458199326806) (lf 15906480269) (lf 15906480269)) (node (lf 7315742765) (lf 891803990382395428) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433745) (lf 1080969473014235200) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 9150620983040286703660) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 1130525561388253192) (lf 66526426882133) (lf 66526426882133)) (lf 16712130791)) (node (node (lf 1777801) (lf 7084324429206577840156) (lf 1777801) (lf 1777801)) (node (lf 864796144030826654) (lf 1053962166686400570) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853197) (lf 1130507971215212582) (lf 14832853197) (lf 14832853197)) (lf 3195157)) (node (node (lf 1564831) (lf 1035922479140667432) (lf 1564831) (lf 1564831)) (node (lf 98531217821732469624815622) (lf 136352864600136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15839568068) (lf 7305676339897124077576) (lf 15839568068) (lf 15839568068)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 112159514787880) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1117019159478976552) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101141137) (lf 8855464099248444571744) (lf 15101141137) (lf 15101141137)) (node (lf 15906480301) (lf 909828290939273254) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 1035940073810214988) (lf 11879456905) (lf 11879456905)) (node (lf 12349489300) (lf 8855355989767643299894) (lf 12349489300) (lf 12349489300)) (node (lf 136904298930391) (lf 1130525561656688652) (lf 136904298930391) (lf 136904298930391)) (lf 1007675)) (node (node (lf 50031738724379) (lf 10469457948) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231119008) (lf 9150503900445091135552) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025195735) (lf 138001058758704) (lf 123710025195735) (lf 123710025195735)) (lf 3211559)) (node (node (lf 12953329821) (lf 105557411708968) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964745) (lf 125358016593996) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108012517094375590) (lf 7010483400919983849484) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408225))) (node (node (node (lf 352267) (lf 1026915282369413164) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1053936877918699564) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 9150666049822886068324) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946225) (lf 909831590682116158) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1243008891726479364) (lf 1080983766665396314) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953526455) (lf 125356540198966) (lf 12953526455) (lf 12953526455)) (node (lf 51133398212635) (lf 138001058578458) (lf 51133398212635) (lf 51133398212635)) (lf 17248952545)) (node (node (lf 18143888236557) (lf 8265096193911231774748) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 8855491103254022799424) (lf 15235375299) (lf 15235375299)) (node (lf 15101321433) (lf 1130514569895690302) (lf 15101321433) (lf 15101321433)) (lf 3522871)) (node (node (lf 12013887651) (lf 1116998268757737512) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 8855419056655101018196) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121000009) (lf 7969687075554907602964) (lf 8121000009) (lf 8121000009)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 2751782921) (lf 1026937269984591912) (lf 2751782921) (lf 2751782921)) (node (lf 42336231399437) (lf 136353669906516) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288167125515646877738) (lf 1071957876719599642) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7527046286980976582794) (lf 128652189450298) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 9150539918246993887276) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 1130488177992351752) (lf 52232775721031) (lf 52232775721031)) (lf 1859763)) (node (node (lf 1761463) (lf 16107266160) (lf 1761463) (lf 1761463)) (node (lf 4362575901) (lf 13422362682) (lf 4362575901) (lf 4362575901)) (node (lf 6510321755) (lf 137999849668644) (lf 6510321755) (lf 6510321755)) (lf 3326217)) (node (node (lf 4228128799) (lf 125354795368476) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 8486529204579442917448) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 7305604282303086018568) (lf 15772475619) (lf 15772475619)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 981870490002604060) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 1035951066443415592) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 9150593986731289870426) (lf 6375989323) (lf 6375989323)) (node (lf 7315693645) (lf 104465953177636) (lf 7315693645) (lf 7315693645))) (node (node (lf 95668115996810) (lf 918844284475113544) (lf 95668115996810) (lf 95668115996810)) (node (lf 1080961229026328720) (lf 128654404042796) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332425) (lf 720652914447876108) (lf 53332287332425) (lf 53332287332425)) (lf 16577781943)) (node (node (lf 12416360585) (lf 9150359765465805717532) (lf 12416360585) (lf 12416360585)) (node (lf 35738356260897) (lf 15033172026) (lf 35738356260897) (lf 35738356260897)) (node (lf 15101304989) (lf 1130522264866586662) (lf 15101304989) (lf 15101304989)) (lf 3195163)) (node (node (lf 35736342749213) (lf 11543085096) (lf 35736342749213) (lf 35736342749213)) (node (lf 127008023060679) (lf 9150539935839179931724) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 7453376393276635529224) (lf 7449927719) (lf 7449927719)) (lf 3178841))) (node (node (node (lf 1122313) (lf 126453166161960) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 15704342568) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123158994157712) (lf 126458870415456) (lf 123158994157712) (lf 123158994157712)) (node (lf 61030076833871) (lf 7969849215037097885734) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1450129) (lf 13691347020) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 1130494775867523092) (lf 16711885015) (lf 16711885015)) (lf 761917)) (node (node (lf 85232590831888008332066826) (lf 8412580074508629049372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 8855401031261475225664) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708973726) (lf 1130512369932877872) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195179)) (node (node (lf 12953329809) (lf 119852807700520) (lf 12953329809) (lf 12953329809)) (node (lf 4899512329) (lf 126457528238156) (lf 4899512329) (lf 4899512329)) (node (lf 8121016421) (lf 828753600296828940) (lf 8121016421) (lf 8121016421)) (lf 3514795))) (node (node (node (lf 1400971) (lf 1116987274916986924) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 7379562415175108132908) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 9150639029324633423974) (lf 1744981) (lf 1744981)) (node (lf 16175194289) (lf 1071965575314260038) (lf 16175194289) (lf 16175194289))) (node (node (lf 10537312403) (lf 1035951068926492768) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184567) (lf 8855491097756464660534) (lf 136902151184567) (lf 136902151184567)) (node (lf 50033349713947) (lf 1130514567479771162) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 33537319477261) (lf 9150539909450900865052) (lf 33537319477261) (lf 33537319477261)) (node (lf 55531042054213) (lf 131954281152576) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305049) (lf 1130534361105285182) (lf 15101305049) (lf 15101305049)) (lf 3506491)) (node (node (lf 10773096719422698307588) (lf 1008916274136809512) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829979639883) (lf 8486511196778003169364) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121098281) (lf 828753600833699860) (lf 8121098281) (lf 8121098281)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 3288670217) (lf 1117009263874179112) (lf 3288670217) (lf 3288670217)) (node (lf 100344827939107644646129676) (lf 8855446079352376918102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234498218) (lf 8781505947684724785178) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 647185) (lf 900825487919087680) (lf 647185) (lf 647185)) (node (lf 91882494582086001678942224) (lf 8265123224305089069100) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14967054551) (lf 1130496974085505032) (lf 14967054551) (lf 14967054551)) (lf 958565)) (node (node (lf 1319061) (lf 954848888546983964) (lf 1319061) (lf 1319061)) (node (lf 96111964126363120197550110) (lf 13690830906) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321749) (lf 138001460477988) (lf 6510321749) (lf 6510321749)) (lf 3260685)) (node (node (lf 6375858207) (lf 126454307012636) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 125357748158536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442787) (lf 855758700152127496) (lf 15772442787) (lf 15772442787)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 1053928084040663068) (lf 4630618117) (lf 4630618117)) (node (lf 1053936882281627786) (lf 15033172008) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449862223) (lf 9150621008329054142554) (lf 7449862223) (lf 7449862223)) (node (lf 15906726117) (lf 828755801064947750) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473613) (lf 1035937874786959432) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 900819985864540214) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438565960) (lf 1130494775330652172) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 140754200477912)) (node (node (lf 14563942537) (lf 100066027552796) (lf 14563942537) (lf 14563942537)) (node (lf 1441187618913386528) (lf 1117019159478976570) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1826911) (lf 138001058709546) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 10625612834976808796176) (lf 963870381587218472) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035945575462789314) (lf 9150566957436944203852) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 65428391780391) (lf 7010429357724455305228) (lf 65428391780391) (lf 65428391780391)) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 327687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129754184655018) (lf 8412535047308448284716) (lf 129754184655018) (lf 129754184655018)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 8781541985277836836906) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403094675) (lf 1080980468130512980) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759832092722) (lf 117659958689846) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 16711885013) (lf 1130522263658627092) (lf 16711885013) (lf 16711885013)) (lf 2056413)) (node (node (lf 120407060603027) (lf 8043681221830785957916) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 119859653066816) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 138001461477438) (lf 1843297) (lf 1843297)) (lf 3522861)) (node (node (lf 1335331) (lf 475176) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 9150666036628746534988) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584145481) (lf 828755799320117260) (lf 7584145481) (lf 7584145481)) (lf 3539301))) (node (node (node (lf 42334217805837) (lf 954863185889493046) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 105564659515436) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 136354877866086) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 974947)) (node (node (lf 1286293) (lf 1035953267949748324) (lf 1286293) (lf 1286293)) (node (lf 2039993) (lf 136351656640566) (lf 2039993) (lf 2039993)) (node (lf 104576584816600607743361050) (lf 137999446999072) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3252619)) (node (node (lf 88521223397525) (lf 117658213859356) (lf 88521223397525) (lf 88521223397525)) (node (lf 97926681115941660810297348) (lf 7896161336625625464904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272225) (lf 1130525565414785092) (lf 15101272225) (lf 15101272225)) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 1080973869248479272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918090) (lf 123159530176596) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1925227) (lf 828750302701420570) (lf 1925227) (lf 1925227)) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 126456052433063) (lf 1053954470104891432) (lf 126456052433063) (lf 126456052433063)) (node (lf 129207314768067) (lf 8855473099850629562452) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076801099) (lf 828753601236353050) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293082253) (lf 1080963975456096310) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 8633995055385167888428) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 137998105485324) (lf 121510330671253) (lf 121510330671253)) (lf 2023651)) (node (node (lf 10537312389) (lf 1117019160754192486) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665770) (lf 1053947873035026490) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 120410684874907) (lf 1130507970812559392) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 720662262378037388) (lf 119857237147676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182403) (lf 116561655005256) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 1130534361642156102) (lf 6913040483) (lf 6913040483)) (lf 3522881))) (node (node (node (lf 1597579) (lf 819740903416971292) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 1117010363385823272) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906480325) (lf 125358687682646) (lf 15906480325) (lf 15906480325)) (node (lf 7584194667) (lf 765703198936973348) (lf 7584194667) (lf 7584194667))) (node (node (lf 81605370723245044590002182) (lf 1026926277485690944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 9150611975841031946284) (lf 132504104607919) (lf 132504104607919)) (node (lf 1777753) (lf 1130512367248523272) (lf 1777753) (lf 1777753)) (lf 7986798679)) (node (node (lf 1515681) (lf 1116978477548240924) (lf 1515681) (lf 1515681)) (node (lf 105565935550638) (lf 1117010363385823290) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241755165) (lf 1130496976098770982) (lf 6241755165) (lf 6241755165)) (lf 3293455)) (node (node (lf 1302683) (lf 94561892663336) (lf 1302683) (lf 1302683)) (node (lf 56630687899719) (lf 128656283091016) (lf 56630687899719) (lf 56630687899719)) (node (lf 15839568098) (lf 7305658325498614562824) (lf 15839568098) (lf 15839568098)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 9328607272) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 15301640232) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101173905) (lf 131956025983066) (lf 15101173905) (lf 15101173905)) (node (lf 16175177901) (lf 855785095410728998) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 981896878281670732) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 9150449851752004452406) (lf 12282388643) (lf 12282388643)) (node (lf 119311441764553) (lf 1130511268005314572) (lf 119311441764553) (lf 119311441764553)) (lf 2056315)) (node (node (lf 50029859676187) (lf 1026906483658801180) (lf 50029859676187) (lf 50029859676187)) (node (lf 141300197630113) (lf 16643981370) (lf 141300197630113) (lf 141300197630113)) (node (lf 12913153249393756454942) (lf 1130522265135022122) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178789)) (node (node (lf 123705863954589) (lf 1080963973643681832) (lf 123705863954589) (lf 123705863954589)) (node (lf 4899528773) (lf 8634103159368411021388) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720846534) (lf 7969687071156861091852) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3277151))) (node (node (node (lf 1138699) (lf 954857688331354156) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 900814488306401324) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8855491123045232099428) (lf 14698586323) (lf 14698586323)) (node (lf 131957436235950) (lf 8781505959779352690736) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1728659) (lf 1026940571136852058) (lf 1728659) (lf 1728659)) (node (lf 12819292327) (lf 123157516910646) (lf 12819292327) (lf 12819292327)) (node (lf 1794139) (lf 1130494776270176282) (lf 1794139) (lf 1794139)) (lf 17249018097)) (node (node (lf 981871590588432522) (lf 9150503880653881835548) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161600707) (lf 8855473088855513284672) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348640) (lf 138004682702958) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3359031)) (node (node (lf 11476983971) (lf 1035933474257109032) (lf 11476983971) (lf 11476983971)) (node (lf 14564270217) (lf 9150548947436481200212) (lf 14564270217) (lf 14564270217)) (node (lf 8121098341) (lf 6272586620770541846548) (lf 8121098341) (lf 8121098341)) (lf 3457387)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 963886874261880872) (lf 2751782949) (lf 2751782949)) (node (lf 8634058123378647646346) (lf 9150639019429028773972) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176133265261609034) (lf 7969759136447480545306) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 6346382602072256233604) (lf 105562444922938) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 8043735273822407524396) (lf 1450033) (lf 1450033)) (node (lf 990909030104334484) (lf 138002266234954) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056403)) (node (node (lf 1761427) (lf 1117021359777448042) (lf 1761427) (lf 1761427)) (node (lf 4094124077) (lf 981894675969933370) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 1130522264463933472) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227913)) (node (node (lf 990879889489035404) (lf 9150593952646429409308) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111478853765) (lf 119860189937736) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772459235) (lf 1130534362850115672) (lf 15772459235) (lf 15772459235)) (lf 3227973))) (node (node (node (lf 873787397950750852) (lf 918820095219302428) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884532267570048622602) (lf 1117012562409111592) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 8855491115348650704982) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194661) (lf 909818389160312868) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302667) (lf 1116998270033264704) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 126455380754476) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348809) (lf 1130534357481406472) (lf 53332287348809) (lf 53332287348809)) (lf 16712130775)) (node (node (lf 1777849) (lf 7379472334386467536924) (lf 1777849) (lf 1777849)) (node (lf 105015575691422) (lf 1117012562409111610) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853149) (lf 1130511269750145062) (lf 14832853149) (lf 14832853149)) (lf 3227925)) (node (node (lf 1826975) (lf 1053936877918584872) (lf 1826975) (lf 1826975)) (node (lf 98531217821735768226848774) (lf 8265096220299510841420) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 828759097586614280) (lf 1892455) (lf 1892455)) (lf 3391829))) (node (node (node (lf 73735) (lf 119856096297000) (lf 73735) (lf 73735)) (node (lf 59926672416805) (lf 15435874344) (lf 59926672416805) (lf 59926672416805)) (node (lf 16174882961) (lf 9150612004428334268512) (lf 16174882961) (lf 16174882961)) (node (lf 1957999) (lf 972878685722574886) (lf 1957999) (lf 1957999))) (node (node (lf 1187977) (lf 1053954472319729740) (lf 1187977) (lf 1187977)) (node (lf 12349489300) (lf 9150503894947532996662) (lf 12349489300) (lf 12349489300)) (node (lf 15101272279) (lf 1130534357749841932) (lf 15101272279) (lf 15101272279)) (lf 2056427)) (node (node (lf 50031738740763) (lf 7379562406379015110684) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231053472) (lf 8855392024062220468288) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025195679) (lf 855780694075883568) (lf 123710025195679) (lf 123710025195679)) (lf 3227943)) (node (node (lf 15100813469) (lf 109955995090984) (lf 15100813469) (lf 15100813469)) (node (lf 4899528713) (lf 8634112166567665778764) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720617126) (lf 855760899175383052) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440993))) (node (node (node (lf 614411) (lf 1035922481624170540) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1080958476085575724) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 131956697071716) (lf 14698569923) (lf 14698569923)) (node (lf 7584210993) (lf 972881985465417790) (lf 7584210993) (lf 7584210993))) (node (node (lf 10182981046450943836164) (lf 1117012563684425818) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 8855473083357955145782) (lf 1515703) (lf 1515703)) (node (lf 52232909905995) (lf 1130507970409906202) (lf 52232909905995) (lf 52232909905995)) (lf 17248952513)) (node (node (lf 15944730714125) (lf 8412670146501176623132) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 9150639008433912496192) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 1130522266477199422) (lf 17248821471) (lf 17248821471)) (lf 3359035)) (node (node (lf 15235113123) (lf 12885426216) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 9150566961834990714964) (lf 58829174317131) (lf 58829174317131)) (node (lf 8120999977) (lf 8781343814799604269076) (lf 8120999977) (lf 8120999977)) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 3441021) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 1035944469373550632) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 9150566962934502342742) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407411765419) (lf 7453340374375221149722) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980775231620) (lf 131950724382778) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416572945) (lf 116559775957036) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232641470535) (lf 1130491476527284232) (lf 52232641470535) (lf 52232641470535)) (lf 1728691)) (node (node (lf 14429905043) (lf 16644137080) (lf 14429905043) (lf 14429905043)) (node (lf 4094009373) (lf 981896874993221690) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 138000118136868) (lf 6241869909) (lf 6241869909)) (lf 3178765)) (node (node (lf 6375612447) (lf 8634112140179386712092) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 8634103157169387765832) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 747672307484622856) (lf 15504007363) (lf 15504007363)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 1008892087766876188) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 1053965465221333032) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 123159932829786) (lf 7449731147) (lf 7449731147)) (node (lf 7315693613) (lf 108863999754276) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 954873077803057159) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 9150666019036560490540) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769429) (lf 1130491476795719692) (lf 66526963769429) (lf 66526963769429)) (lf 1117028512710705334)) (node (node (lf 14563844233) (lf 94568469331996) (lf 14563844233) (lf 14563844233)) (node (lf 35738356162593) (lf 1035953265466703930) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832804045) (lf 1130525563401519142) (lf 14832804045) (lf 14832804045)) (lf 3244315)) (node (node (lf 53328528793629) (lf 100059450884136) (lf 53328528793629) (lf 53328528793629)) (node (lf 127008023044291) (lf 116561923440716) (lf 127008023044291) (lf 127008023044291)) (node (lf 7986798631) (lf 8191246156226359771144) (lf 7986798631) (lf 7986798631)) (lf 3227993))) (node (node (node (lf 40134925950981) (lf 128652189450280) (lf 40134925950981) (lf 40134925950981)) (node (lf 97318390292621) (lf 1117024657037197352) (lf 97318390292621) (lf 97318390292621)) (node (lf 131955087179920) (lf 8855491120846208843872) (lf 131955087179920) (lf 131955087179920)) (node (lf 110620845065368920025317422) (lf 828759099868315690) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 963886877818667092) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 8412679167994082541622) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622493385) (lf 1130496974890811412) (lf 123709622493385) (lf 123709622493385)) (lf 14020074998952721350716)) (node (node (lf 85232590957989897477251082) (lf 8633941003393546321948) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 9150548936441364922432) (lf 5033730115) (lf 5033730115)) (node (lf 123160269373598) (lf 1130514568956166192) (lf 123160269373598) (lf 123160269373598)) (lf 3244331)) (node (node (lf 15100813457) (lf 126450682773544) (lf 15100813457) (lf 15100813457)) (node (lf 5973286921) (lf 8855491109851092566092) (lf 5973286921) (lf 5973286921)) (node (lf 6913040457) (lf 7010510422517748121612) (lf 6913040457) (lf 6913040457)) (lf 3424613))) (node (node (node (lf 1663115) (lf 11543863340) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 8412580083304722071596) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 128658296356966) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177905) (lf 1071975470918910040) (lf 16175177905) (lf 16175177905))) (node (node (lf 117108525670547) (lf 1053965467436007520) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 9150639002936354357302) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961290) (lf 1130522264061280282) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195139)) (node (node (lf 85837127663781805736280084) (lf 116558702215196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55531042086981) (lf 136352327729216) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961569) (lf 1130512371275055172) (lf 123709890961569) (lf 123709890961569)) (lf 3522875)) (node (node (lf 1368103) (lf 1026930672914726952) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 8634085149367948017748) (lf 58829979607107) (lf 58829979607107)) (node (lf 7583899689) (lf 7969759133148945661972) (lf 7583899689) (lf 7583899689)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 14227767336) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 9150593984532266614870) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023324234301610) (lf 7969903251635556663322) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 385031) (lf 918839886428602432) (lf 385031) (lf 385031)) (node (lf 91882494649641645491191824) (lf 9150566939844758159404) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564384967) (lf 1130500272620437512) (lf 14564384967) (lf 14564384967)) (lf 958549)) (node (node (lf 1220745) (lf 1008892084880736284) (lf 1220745) (lf 1220745)) (node (lf 11732417495893935505438) (lf 1080980466318344250) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321741) (lf 138001997414436) (lf 6510321741) (lf 6510321741)) (lf 3162383)) (node (node (lf 10805829787) (lf 9150638988642703196188) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 9150620998433449492552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 6272640657369000624136) (lf 1876069) (lf 1876069)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 1080949681804935196) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981793255562) (lf 1035953265466703912) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101173961) (lf 126458467762266) (lf 15101173961) (lf 15101173961)) (node (lf 15906726093) (lf 7305676356389798494246) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731785) (lf 1080973871060746312) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 1026920777309962294) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601495457864) (lf 1130496974353940492) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 140754200477880)) (node (node (lf 14564139169) (lf 864776894657544220) (lf 14564139169) (lf 14564139169)) (node (lf 106115691389105) (lf 15435874362) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034775) (lf 1130507971483648042) (lf 53332690034775) (lf 53332690034775)) (lf 3178785)) (node (node (lf 10625756950164884652048) (lf 1008906378532012072) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126458200129735) (lf 119860458373196) (lf 126458200129735) (lf 126458200129735)) (node (lf 61029808136231) (lf 6125012663782550487052) (lf 61029808136231) (lf 61029808136231)) (lf 3440987))) (node (node (node (lf 9740205152082650513412) (lf 1138728) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062946280693907596) (lf 8855256905078282829868) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 8634112179761805312100) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 7969903260431649685546) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 1117009265149542484) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 9150566945342316298294) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 1130525562193559572) (lf 15101272265) (lf 15101272265)) (lf 2105581)) (node (node (lf 711654513434574986) (lf 7822338307344378200092) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624713411) (lf 9150593972437638709312) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051105) (lf 138001998348358) (lf 53332690051105) (lf 53332690051105)) (lf 3178801)) (node (node (lf 2617548835) (lf 918839882200645672) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 136353133035596) (lf 14564270279) (lf 14564270279)) (node (lf 7584145449) (lf 7010528436916257636364) (lf 7584145449) (lf 7584145449)) (lf 3342697))) (node (node (node (lf 80999653353768227677749252) (lf 981884783653765174) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 8486403088396713525292) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400518164) (lf 9150666053121420951658) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 974899)) (node (node (lf 14295474325) (lf 1080989264223535204) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 900825483422728250) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 1130494776672829472) (lf 121510733373595) (lf 121510733373595)) (lf 3260675)) (node (node (lf 88521223397517) (lf 8486484144393913319452) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681115943860034904068) (lf 8265096218100487585864) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345441441) (lf 1130534361507938372) (lf 141302345441441) (lf 141302345441441)) (lf 3375425)) (node (node (lf 88859811120685952419553286) (lf 1117002666804314152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 8486529211176512684116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030211084363) (lf 7010483408616565243930) (lf 61030211084363) (lf 61030211084363)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 1035927981531652258) (lf 1080976068271767592) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 981896882577490058) (lf 9150621005030519259220) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076801067) (lf 828755800259641370) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 95118293049477) (lf 1116992772475125814) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 8855355984270085161004) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217476) (lf 137999045009434) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023635)) (node (node (lf 117108525670533) (lf 15435874315) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 1080969471201902650) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 1130511269347491872) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3383707)) (node (node (lf 990879889489084564) (lf 8412724189696705167388) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747322053) (lf 8265105225299742343240) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 1130522267282505802) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 1335443) (lf 85771235573788) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 14362001448) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758931085) (lf 8855473100950141190230) (lf 13758931085) (lf 13758931085)) (node (lf 7315742821) (lf 792724797103849508) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187979) (lf 1035933476740448320) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 125355869110316) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 1130514566271811592) (lf 53332287348821) (lf 53332287348821)) (lf 7986798647)) (node (node (lf 1777825) (lf 10469310492) (lf 1777825) (lf 1777825)) (node (lf 105565935550622) (lf 14362001466) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305051) (lf 1130500274633703462) (lf 15101305051) (lf 15101305051)) (lf 3326223)) (node (node (lf 12819095707) (lf 864785690750451752) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 9150666034429723279432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369781444) (lf 6494019600652427411464) (lf 15369781444) (lf 15369781444)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 105562444922920) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 1053968763756265512) (lf 59926672416811) (lf 59926672416811)) (node (lf 16174915729) (lf 136354072559706) (lf 16174915729) (lf 16174915729)) (node (lf 15906676941) (lf 882806693175001126) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 1008918476045942860) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 9150485880549023481910) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 1130512367516958732) (lf 14564384981) (lf 14564384981)) (lf 1007723)) (node (node (lf 32437539397651) (lf 1053928081825677340) (lf 32437539397651) (lf 32437539397651)) (node (lf 869299194036617376) (lf 109964048269376) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12913153249393488019486) (lf 1130525563669954602) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195173)) (node (node (lf 12953329823) (lf 1116992771199516712) (lf 12953329823) (lf 12953329823)) (node (lf 40136939708425) (lf 8855464088253328293964) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846502) (lf 8781343810401557757964) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3318163))) (node (node (node (lf 106507) (lf 981879286095626284) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 981879282807029804) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 9150639028225121796196) (lf 14295916739) (lf 14295916739)) (node (lf 131407344877742) (lf 882809992917844030) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161240211) (lf 1035947770391609434) (lf 14161240211) (lf 14161240211)) (node (lf 16577454263) (lf 8634103147273783115830) (lf 16577454263) (lf 16577454263)) (node (lf 52233044189259) (lf 1130496975293464602) (lf 52233044189259) (lf 52233044189259)) (lf 17249018081)) (node (node (lf 1286173) (lf 112160655638556) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 9150620994035402981440) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401323098144) (lf 1130511271360757822) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3408183)) (node (node (lf 12013854883) (lf 1053947873035026472) (lf 12013854883) (lf 12013854883)) (node (lf 972888033719779464) (lf 117661971955796) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584129097) (lf 828747003763834900) (lf 7584129097) (lf 7584129097)) (lf 3162479)))) (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 981901273039798312) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173196812426) (lf 9150666041026793046100) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 109412288176133265261609002) (lf 855785094605422618) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7526974222789667537028) (lf 119856096297018) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416605737) (lf 8265096202707324796972) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573102740) (lf 138003608412254) (lf 990910679573102740) (lf 990910679573102740)) (lf 2056371)) (node (node (lf 1499295) (lf 15704612970) (lf 1499295) (lf 1499295)) (node (lf 4094124061) (lf 1035937872303685690) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 1130525562998865952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260681)) (node (node (lf 1302559) (lf 123155772080156) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 9150593976835685220424) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 1130534363252768862) (lf 15369789635) (lf 15369789635)) (lf 3260741))) (node (node (node (lf 872488965) (lf 954848892238331932) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 14630469672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 136353804124246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 792726996127137828) (lf 7584194637) (lf 7584194637))) (node (node (lf 1433739) (lf 12885426187) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 8855491092258906521644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 1130484879725854732) (lf 66526963769431) (lf 66526963769431)) (lf 16712130743)) (node (node (lf 10805747849) (lf 8633850931400998748188) (lf 10805747849) (lf 10805747849)) (node (lf 1581121) (lf 14630469690) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1130512369261789222) (lf 15101305045) (lf 15101305045)) (lf 3277077)) (node (node (lf 14966841503) (lf 1080958476085461032) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 8412670172889455689804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913024039) (lf 855785093397463048) (lf 6913024039) (lf 6913024039)) (lf 3424597))) (node (node (node (lf 319495) (lf 125353654517800) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 1080992560946429992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16175079569) (lf 125359358771296) (lf 16175079569) (lf 16175079569)) (node (lf 62129856929895) (lf 999900283486847014) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879587985) (lf 1080976070084001868) (lf 11879587985) (lf 11879587985)) (node (lf 1458324) (lf 8855392018564662329398) (lf 1458324) (lf 1458324)) (node (lf 136903762043081) (lf 1130488178797658132) (lf 136903762043081) (lf 136903762043081)) (lf 2056411)) (node (node (lf 50031738707987) (lf 7527136358968959959068) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027619828400288) (lf 9150539929242110165056) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025162911) (lf 1130507971886301232) (lf 123710025162911) (lf 123710025162911)) (lf 3309863)) (node (node (lf 106113677893777) (lf 116553870164008) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973286981) (lf 8855473095452583051340) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 882782497342259212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473761))) (node (node (node (lf 1155211) (lf 1053936880133685292) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 1116987273641410604) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 136354743648356) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792662171696) (lf 999903583229689918) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1220755) (lf 14630871130) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 9150620988537844842550) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905947) (lf 1130511268944838682) (lf 52232909905947) (lf 52232909905947)) (lf 17248821441)) (node (node (lf 33537051025421) (lf 8486457122796149047324) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412161093) (lf 128655746220096) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321377) (lf 999903578733396030) (lf 15101321377) (lf 15101321377)) (lf 3391803)) (node (node (lf 55528088969251) (lf 918844280247222312) (lf 55528088969251) (lf 55528088969251)) (node (lf 50032947060803) (lf 119860995244116) (lf 50032947060803) (lf 50032947060803)) (node (lf 6778593321) (lf 828750302298767380) (lf 6778593321) (lf 6778593321)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1053958868151468072) (lf 3288670245) (lf 3288670245)) (node (lf 12249124504285601153092) (lf 119861129461846) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 129207851638955) (lf 7969849208440028119066) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253969) (lf 136348770959418) (lf 253969) (lf 253969)) (node (lf 62126769446953) (lf 8855401020266358947884) (lf 62126769446953) (lf 62126769446953)) (node (lf 65427317907527) (lf 137997836386312) (lf 65427317907527) (lf 65427317907527)) (lf 1126035161941164210)) (node (node (lf 14429905055) (lf 900805692213231644) (lf 14429905055) (lf 14429905055)) (node (lf 1564735) (lf 1035940071326974010) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 96765278027812) (lf 6241869901) (lf 6241869901)) (lf 3195149)) (node (node (lf 4228112411) (lf 8855473069064303984668) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 8855464086054305038408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 792708304429416456) (lf 15504007331) (lf 15504007331)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 1026906486276390940) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 1080987063388209192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 125358956118106) (lf 6375989319) (lf 6375989319)) (node (lf 7315497005) (lf 130854232637476) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140957193) (lf 981894679258415176) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 131952938975276) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 66526426865737) (lf 137998104821772) (lf 66526426865737) (lf 66526426865737)) (lf 2039929)) (node (node (lf 14564139157) (lf 8264961085922410414108) (lf 14564139157) (lf 14564139157)) (node (lf 1441187619047702576) (lf 15301640250) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832803997) (lf 1130534359494672422) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 53328528777233) (lf 918834384642424872) (lf 53328528777233) (lf 53328528777233)) (node (lf 117661167575234) (lf 8634058123372137234508) (lf 117661167575234) (lf 117661167575234)) (node (lf 6912794663) (lf 8781541966586139164680) (lf 6912794663) (lf 6912794663)) (lf 3277145))) (node (node (node (lf 9740061023700435124228) (lf 131950724382760) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577741) (lf 16107044904) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429389968) (lf 9150639026026098540640) (lf 131956429389968) (lf 131956429389968)) (node (lf 13503521126143398363182) (lf 7453277332776530870314) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5570256915) (lf 981901276328181844) (lf 5570256915) (lf 5570256915)) (node (lf 65425170161703) (lf 8855401025763917086774) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272277) (lf 138001058529300) (lf 15101272277) (lf 15101272277)) (lf 2105595)) (node (node (lf 85232590957989897410068490) (lf 9150449837458353291292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 117660629778496) (lf 5033746499) (lf 5033746499)) (node (lf 123160269340830) (lf 1130525564072607792) (lf 123160269340830) (lf 123160269340830)) (lf 3391789)) (node (node (lf 15101075617) (lf 131948912001064) (lf 15101075617) (lf 15101075617)) (node (lf 13490512069) (lf 9150639015030982262860) (lf 13490512069) (lf 13490512069)) (node (lf 6913040425) (lf 7453232280287582666764) (lf 6913040425) (lf 6913040425)) (lf 3457381))) (node (node (node (lf 1155085) (lf 864791193341919286) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 8855301941074556616748) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632900) (lf 9150666050922397696102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952497) (lf 7969885257028256448574) (lf 17248952497) (lf 17248952497))) (node (node (lf 14295408787) (lf 1117015862219309152) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 128655075131446) (lf 1581241) (lf 1581241)) (node (lf 104576584825608357357961242) (lf 1130525562596212762) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3219847)) (node (node (lf 85837127663781805736280076) (lf 8265105201110486532124) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926090784102505085681668) (lf 9150503904843137646664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101304993) (lf 1130514570298343492) (lf 15101304993) (lf 15101304993)) (lf 3244351)) (node (node (lf 56628540153895) (lf 1035937872303685672) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 8855446078252865290324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8120770601) (lf 855785094202769428) (lf 8120770601) (lf 8120770601)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 85771235328007) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 1008923970718318632) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 123159664394326) (lf 13758980237) (lf 13758980237)) (node (lf 9224435015574619766954) (lf 8781623041275036631066) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 385055) (lf 954868683447631936) (lf 385055) (lf 385055)) (node (lf 91882494649641645491159056) (lf 123156845821996) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14967038151) (lf 138001058430984) (lf 14967038151) (lf 14967038151)) (lf 8121147495)) (node (node (lf 1515669) (lf 1035913683047612444) (lf 1515669) (lf 1515669)) (node (lf 11732417495893667069982) (lf 1117009263874179130) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321693) (lf 138002265882660) (lf 6510321693) (lf 6510321693)) (lf 3211535)) (node (node (lf 1319071) (lf 128653330300956) (lf 1319071) (lf 1319071)) (node (lf 8412670172895966150788) (lf 126457259802696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 6494001586253917896712) (lf 6778560549) (lf 6778560549)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 1116978478823964700) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1053967664244621352) (lf 1417261) (lf 1417261)) (node (lf 16174915785) (lf 8855491117547673960538) (lf 16174915785) (lf 16174915785)) (node (lf 15906726061) (lf 8781415882289246978086) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 1117002668079775816) (lf 3288473609) (lf 3288473609)) (node (lf 1499315) (lf 1080963973643714614) (lf 1499315) (lf 1499315)) (node (lf 12691900407449987498056) (lf 1130500272888872972) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1153058410315055288)) (node (node (lf 972878685320413320) (lf 900805692213379100) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691389089) (lf 1117021358502264890) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690034767) (lf 1130511270018580522) (lf 53332690034767) (lf 53332690034767)) (lf 3211553)) (node (node (lf 87046201075363972919820304) (lf 1026920777309929512) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126458200121538) (lf 8412724216084984234060) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407143526599) (lf 6272586616372495335436) (lf 131407143526599) (lf 131407143526599)) (lf 3490139))) (node (node (node (lf 9740205152083120300038) (lf 819749699509993516) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 129753983303820) (lf 9150404810258172526636) (lf 129753983303820) (lf 129753983303820)) (node (lf 6107603027) (lf 8855473108646722584676) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994799) (lf 855785096081817648) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161191059) (lf 14228217940) (lf 14161191059) (lf 14161191059)) (node (lf 12819308727) (lf 119858981978166) (lf 12819308727) (lf 12819308727)) (node (lf 16711950553) (lf 1130534358286712852) (lf 16711950553) (lf 16711950553)) (lf 2105565)) (node (node (lf 8043492070650799079562) (lf 8265060165114212745244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161584323) (lf 123158187999296) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 138002266783818) (lf 53332690018337) (lf 53332690018337)) (lf 3211569)) (node (node (lf 2885984291) (lf 954868679756480552) (lf 2885984291) (lf 2885984291)) (node (lf 13490512009) (lf 8265105231896812109908) (lf 13490512009) (lf 13490512009)) (node (lf 8121016393) (lf 7453250294686092181516) (lf 8121016393) (lf 8121016393)) (lf 3359083))) (node (node (node (lf 81000833945388945089052676) (lf 1008906381418037302) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 7822338316140471222316) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 131957099724906) (lf 121510599237829) (lf 121510599237829)) (lf 1007699)) (node (node (lf 1220741) (lf 1117018061242564708) (lf 1220741) (lf 1220741)) (node (lf 34638710399003) (lf 918839882200645690) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066955) (lf 1130496975696117792) (lf 122610245066955) (lf 122610245066955)) (lf 3318163)) (node (node (lf 86322065875085) (lf 8634058096983858167836) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 8412670170690432434248) (lf 117111478853827) (lf 117111478853827)) (node (lf 17248821409) (lf 1130514570432561222) (lf 17248821409) (lf 17248821409)) (lf 3408193)) (node (node (lf 100067236438178) (lf 13422362664) (lf 100067236438178) (lf 100067236438178)) (node (lf 120410282221763) (lf 8855464092651374805076) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030211084331) (lf 7969714100451206758426) (lf 61030211084331) (lf 61030211084331)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p28105 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e6e3668f7706322dba383c3370e0e1db27cccf811ad53e5e6b584351ae53e561e9803500b53bc60d28ef08e571cac406870a9f2733441654f9199ce18246794ea59d4a324a7c7c6cf1d3d3e1e13282671a493c1e21b84331f0d3b9e0d58f8a99a3036c7834ccf815202b47734caf99a2333c65781691961333e0b8816b199d33466688ce102da32d27c5cf8b06593e360528f130ea53de640587509e070bb478146538ca63de465e4f8b85d60ca27c2c439086a3e047988cc907be3b660208ed89eeb1b3c3668d431d72350278fc6cd03c23c7c7938a529e1b01cc14186cd047208f411f81db1e3d336e36786cd08163e04208802f00fd325e104820f192d194e12582451a290cfe0d582df067e0c94196832f0506194c0948f7c8ca73bc4797865319fe3bc46738129023e04b464d8cd519b63c34782c7410de71ff438646539de21bcc094811f1926194c6678f051e191bce094811f025a194c37987090e7a336c64a8f0d19a1336e36781bb038205a42ad8cdb0aaa157c66e4653809e09ac366871d0e92029421a84391e9a083c7a8865314a53d3636786cd194e3ae46524f0d809e083c7ba4cd39aca09ac7928f891f0a3d340d58ef105be0cfc672832519fa0cbc0c88129023e3264669804d02d23c327a6c6cd00ca01a40358ce51a4a069c7a64f8581823e1467e4d138482344a7c4c6cf0d9a10d421c8f879a623ae46974f85817e04e464c4f83903a1db27c0c6cf0d9a01d475c840b083e331a7bfc5b118e13df606080bf19293dee3668b6e9ef3090465b4f778d9a2bda7bac03100ad3dce69885bd1afd3dc63af80809edf203438b4eed9dda0a6a7b6cefd19753a3e1698ef28feb1b3c3668ce519e616f475c8cf08df71a0436a8e8f0fe91bde0368f6d009e06ac7a78d4703321bdc0528eef0e420cbc37d83250e9a0b4c0fe4f6d818202fc67f812319351bde0d58f4f1a8e13c40cc806d009e3bc411f86f7014a02d405f80bb193632f4770cf631ec91bde11f806d009e1c7c39086f70df61ccc3cf874d03fa07ec1698011002a3b84196815307ee02bc0b3841100f6024c65e4f6b901a1d4a7b4c19102d6029403f8f678e3a202c38a4f6580de01040464f638db6048c7b0c11d030d3d7e36d80410086062a798c435087235fa37fc7490e9e1bcc37f87090f363cc27aec6fb1eb71c840524f59814a1c7439086f30df61c243cb8f319e62016a7abc7fd0f2d3d5602780511a5d3d4e687833f1ac53d460f081fa9dfb01bc36786cd1df93d3e3678f489e9b1dac1418f4b804e08f278ecf1d1a013d2624f85589e8f1b3c366843508723d166aa8eb91aa53d0e304835709e20ff2778c0711de13d0675c8d829e7f33c475c8cf29e7b293c11089d69e6b3cd40524f3b81a202ca3afc717101a1d7a79cc07501653cde10d8c9e9e6b1c9414e8f338dfe1d8a798c00707513cbe034806b19cd3cb602b8ee9814a3ba43844f2b850e06ac794c2e506593c963478f2505ba0b22793c22113b53c9614381ab06590e6e1eb839a9e473c5439e4f21867a0b741924f1b85a60cbc78d4f1f84ce013c0528eef0e420cbc37d83250e9a0b4c0fc4f1d82fa3c2a78dc2991d6a07e278cc80d0e653c5e36c82609e2b202c3c94f13901a1c7a788c1a104fa0d041944f0f8e7a06f2786c1bb014a3ba439e4f0b8d9e0586038816099bf337c0b5806f19993c2605482ae9e0f069c3b54f0590161c22781c2f706493c06406872a9acb3c0417b8d649e030c941768d649dff10441fb4ef78d9a01cc77b4efd883e102a77dc075081d1f8640987e09df31d3c05286ff0e493bc63678ef09def0a0c11c433f85be0cfc1924ef580e23bc2779c1e103f13bc607081649ddf0a64776c0a51dd71d74774c80b0e39337e0b3816902d6337c6668ee7808e0232772c6cf0d9a10dc2198ee39b0a3ae46c54ee181523b7e055832c9dbb0bbc35e4edb808a3a8276cc0c300c51dae367832780e20592192c32701620c92382c7050ed507a60f381e90d2d1c0e38188069daf1df419c4ed5829605d23ffc7ff0ed93b4e15f82ca9da306bc2ab4ecf8dca1aea383c7070ef93b362318ec69d970ce416d87658efa20743b24ec988c6131c763c53701fa122235cc6990d713b1629586e29d871ab426986e905f30be435f47f98ff21a023d7c8050f5d1dce3df87d30ee51eae3d587b9903a1ee23ffc81d0ffd1c06380876905b53b0615682a501653afe2b087cd900620143e64ebd803600a41cc4ebb86c6101a75cc07506c6103a75bc6e70d853ad63a4880b0eb93ace05485549d6306b424f85528fab1b543ea880510293abe37486c29d5b1aac36047c190161f02755c0b103b13aa63668b409d4f09fc332440780ea101a2bbc57f0aee1b8a2b6c56d0ad21b8a752cca709e232aa74dc07506ba3a6a751c3d706b60ee2750c0cd07c6018a74fc1a30ade155274ec3df07713a6e20e84069d330f7c1db4e9787be116274ac6d5066e2044409877e9d2714e43714e9189ea1b543dc8e8f903a203a746c1e504691846364862907e21842127c24f1d171b543ac87f3102d3a263258e878a621b8a742c6c90a2e0fc427d444b889602ca741c6e705ea306e26f86be97c72f8c5fb84ab18352f8e25784b517c53a0634c86a30d7139fe2338469005939f636582bd06320c2c1824e7b8a261b2429e846109e9) (q (ReplayFast.packedGroup 6 0x82c01981f2892b3bc467c8069031e013477280a50e3e20343a98733015202b436786cd06060784114823f19be05440aa800309e2362c20584111ed20cce77e8ccc80ab40840d581ad1de21b3c36680551a6a35c467b83331a8e0c0c24a8435087222be7a08d88892b0ccc6a381e11de233dc034818f015a013436786cd014a1c7c390880d0ffa1d4c3cb822f0c12362475c840f1b060d441ae85bd1fd635ea199cef119ee01a40c780b1015a013436786cd047a00ac0ed840f1a4236241058033086a3be405285ad0b7a1c746c1880b19110156810819f0356063c02686cf0dae10ec24a834d00aa22bc03480a50e421ff43cb83331a3233f46958d31201a349a7bdc33516b5346668c8fe71ef5346636b81ab033e0d3405880ad0d9e1b340ed81dd1f4208f468c8cff1a86403619a900389e22d6a7bdc43b031e013403480a50e461fac3e287210ffa1d3436b81ab033e0d3477c81f90b7a0b4c80690031ef6342c2788fe2a01b16b421d818f016202b43668d6b1ad234f4278823d00560efc2488548a0073dec19a8cb71fc53dee034843b0d9e2d6c7bd8cb789e23552457c6d70356067c1a6843b1de2063c05880ad0d9a33946768ce119d2339c1078335047a22bc0ed8f7a80ab1b5c0d5819f092a0d3421d8ef1031e01ac02a8ce519da338467481e1041e0cd47bd449588764084778818f015a013436786cd092a3f046728cb71e5e339c7c880a50c123ae420787210fea33c41a8835d0ffa33bc3cb8fea996f3bc40c780b1015a0134366823d1fb200ac0ed8cb119c6019c017820b014a3be438e85ad0b7a202c6788c898e12403224ac43b2042067c0c7804d00d2029438e880b0e12125467e900919f5125621d9021031e013403480a50e421ff43cb805506661c8c3f587c50e3a202c3848715033e3bc405880ad0d9a12546448cb709e2350c11c8fd9047e400c6644cb7a042067c0c7868b0d0615242a284910abe32dc6a08d4507ba40a62e383bc996f3bc405886db0d9e3f640c4898502d6402465b4c898db61b3c6988d2509e23f640c48cbb02d6261224ac43b2042063c0268069014a1c843fe879700aa0ccc39187eb0f8a1c7c406879f03561b3c34586830d8a0e8c2e79029191234ac69884f106ae0ff459785490a8a30f42c485fd06020bfc24b84950aba1bea814c43b031e013403480a50e421ff43a6871d10161c5405880ad0d9a16f4812823d04723f640ed823f03f6082c8018cb6a04b1b3c6a184f118790cce05880ad009a1b3c36683e9081e00ac1a8835d047a34fc692901d1ee9015621d9021031e013403480a50e461fac3bc87210ffa1d343cb871d10161c540cf81ab015a1b3c36683331d72102c207841106a20d7477e9025204e0154663816b19b5409e0348d2d197600d40b5807e80ab01a402685bd1ea20ea402a83c71ed23312812c04d19fa3424683901d8b7a3faa199c18f0d9e1b3480f8333203a35aa199c6cf0d8a1b34181831d165e0c845a0833309e213bc27486070bfe34c4646902385ae0b5437d501f8d9e1b3480f8d04a043067c0d581ad1de202c436786cd017a02fc05b8ce11a0a343c6888d01196a3f6477e8cff203f342c181860909e22caa77ccef903f54076278901b8c12310a80cc6cf0d9a10d421c8fe0a02340440fe50178c1234f27bdc275009a02fc052871d0e42202c3fe875d0e9a0a7c0fd864f1ef5405669e82411a35404e13380b10d9a199c33185ad0cd207ec808ceb5053d403e11e8cfea01b0ee41e0805a8fef204c3fb86809fc71b3c7f18319165d402e3678b5aa0130134105803300ad3e8605880ad0d9a076c0f08fa0a00f109c0475003805e400a802c5ad0ccd400e0b5807ca0033bf46a14fff8f9a34e27fec26f04ca353a7fdc0b10d9a10c421a8d831b1e3fe62e186669fef19cc6934ff5809a00d41e980589e0f1b3c3668f069fe709dc6a44ff19fa61b5c36c86690cf2170c6a08d531a1235a413780bf1fdf0cd414f4fed9fa634527f5c3c707513fa62d682009fcf083c1058d189fcb10ec7724fe38d9e2b7a7f0cd0b1d7234227cdcf9b16093c4e00b80a51e261bd216fc2df1eed3f767ee8cf89fbf103c68f4fdd860635223c6c7fd0f193f6e13c8d249fb301bc366825504713d9e7b380a49faf1c7c0524fd59a720c0c6a74fd380e63ee27e8c04d016e01f402c8fcf8de61c627e6c51308c214f427b4fcb8a7a313a7e4c27b01653f1e03582289f5f3ebc0524fc586220a3c19d4fc384f208f27dcc6cd1f713f067788fbe8edf204c3b74fbf8eda0bb46754fbd9e2233a27ddc8030f013ee60f2828104793ede13d81fe9f6b1b54400881310213ec609384a28edb3bc43b64faf8fd61c8a3b6c76d1f363e7c17b8cea9f5b1b5c7c9c11f02360d2a3e6c6730cc51c0e38187b08ac71f342b14f77867a0c923b6c76d1d51334e3478f9299a3334c69347bb85ee0b223bec8130f751db63b686cd16de0bdc3478cd11ab51db67d686c5065e0c2c1928d5b1eee0af4183876d0ee22074402877d0ed23ebc17d8fb09f670a5c19b4fb18d9a32027d7c6a305b2084419b4fad8d9a294a76bc76d103a3b5a401c80510053eae39280a49f533bc46764fa79de233aa3d6c8130f593e9607d82ca99a30b2c6688cea9f47103c6b54fa1847a34f27cdc32f1f363aa27cfc6cd1f362c127cec33d19d5) (ReplayFast.packedGroup 6 0x1824667823f0459322e24b826f06061b3c36684f10aba0c746458d091d72407a645c6db0dae05a40dc8b330b0204b40908cd68abb1b3c3668ee2892f1b3c3668d691ae23ae42788d6a87fb3dd42788d4681af3bc402a8fd31e5e063c0268fa31fbe035c67c8ce707fa09c405240d781ae3f7c7d18ef100aa3f4c797818f009a06ac8078d3d1ae609c4052871f101a1e7c24b8f431ad5125e77880551fa63cbc7ef818f009a035c7d18d731a7a09c405280b1015a1b3c366840f1fd20d746b343fd9fbe3e8c02a8ef1016202b436786cd2042103c7f4835d19dd0c6e208840a83df33fc0b48cd481af3bc402a8fd31e5e3f7c0c7804d1f463fb405287230fd61f1438f880d0f3e1ccc36786c5198a408418d8d491916350c1ab819f19fe3bac0f781ad1a8e13c41fe8545165e054c2a486050bfa157418082ff01ae125c37d41ef86ae1c7c406879f0dea1c7440587890e123f7c77880551fa63cbc05480ad009a059c0b48cd51a2a011c0198ff9011e34fc20883c707ee0de402d814903de005a18dcfa3198a408477880551fa63cbc7ef818f009a3fb4052871f101a1d4c181902d045208fc18d502d9f4601541d180b103b61a2c34185c504010c6e7d18cc520420c0c77880551fa63cbc7ef818f009a3fb405287230fd61de41d1831f015202c434586830b8a081415782d3065e0c6a815c32f055d408602a8fd31de240567e08f9119f1401e30483fc9ff302a405690069dd701547e98cff1de2339c36d8cbd031205ac7758ff38d9e13c44c24fed84de3fca662cfdf1f463bc402a8fd31e5e063c05880ad009a1b3c366840b081e107477e8411198a352469f82771fd20292662cfdf1de201547e98f2f031e02c4026826f014a3fa46778cc5005e3da40cf8d069fd31c843fe879706a200ac02683c71fd20ea27f3ccef006a0f1c02c4fdf9f4610e421b81ad1b1d3e8e7f3831e9eb31b343e6431f863e3d640d58d4e9eb301547e9831f1a723bc467480b1015a1b6c36786cd06063d647a38d590cc63e646a983cd086e10c46ab8d550346102c77e8d01087e062465f893f82d624fa7cfc60916813e663668ff887eb09bc1818013002a055c1fa822e9eb33bc402a8fd31e5e0c7c69c826f031e013405287230fd61de4778831f19d201540c780b1015a3d640d68d569eb33f4c69c826f06061b3c3668b2f064213c41698d55081e00ac0ff4cfb84360f34498c04d1eb119461818b0a863f3bc402a831f1e4a3f4c328893119f63cf60cf8ce099f70c0c18f8055033e3f4c36c8cfb04b609045384b6f870616a2498c19f19fd1c3675c8d888ca3067c68245c38c123e8a18fc05501621b342e186631e4a24c418f83350cda35ca18fc5c300aa1b3405886631e4a1b5c0d8834d12623cf47e98fa11de21b64386831f19f2352412d8ee4863f3bc402a8fd31e5e063c05880ad009a1b3c36686511dde085418f81ff1fda3e7c01586091fbd0c7e77880551fa63cbc0c7804d0ca2029439187eb0ef20b4c18f470d9de201547e98f2f031e01346b986510e1a3bba328c6cd0ca22dba79ec291052627b2498c6d7036201542e18f25069a24c45b98fd30d9a0cd41478f3d1a7924c602a8fd30d9a02c42e186631e4a3e8436b81b1069a3bc436d86d916e60cd47cc8ced00ee05ac0c4825d12613e6619a8d73202a10d421c8f98a02b0cd477880551fa63cbc0c7804d1dda1c3610a8d1a8b8701547e985c31e4a3e843864f319e6236142188d8aa01f06b46b8470d8cd201547e9900f009a00cc10a80570e1a1ff43b0829b1fde090469e500f835a34827fbc71d01493f8677e8d6a9dd706b46a34ee5866a0c0c53145c3836201547e98ef1016202b436d86cf0db21b34775843b086610dc79f8ee51eea199c2e18d7f08163bf474d8f81087e062412e8d7502d609141e9892c9dd719a477880551fa63cbc0c7804d043606ac7758fa19ffa09a469e4eeb814a3bb438e880b0eba3fbc80a47459dd6029202acef1031e02c402686cd035a06ac0cf80550cc619a43a28fa119ca33f46958d351e0e01a405e80a50e3a202c3ae8fe11a4e086c7f74fe18d9a02c43e680549f4302c43668055033e06b4056804d1f423f8468780bd04263f9c6ab83352026076c0f0823d1a8d3f863a280b10d9a015433385ad033e3bc40c780ad009a1b3c1098fe119c202f479f8feb047a00ac0ed840f1df201b46794feb9e5e339c0f08ef89e7f1b3c3668433086e3cfa7f0c2130e8a02c436680550cce16b4331819f031e013436780691fd63fdc8068ef9086610dc7f0500d817e19cc6804ff7816202b436681db03c2403a7f5c06904263e843a280b10d9a015433385ad0cc6063c056804d0d9e1a2c34180bd0b960e8c75c8feb03b600140f0823d1eea10cc7964feb8cd23be40fd84330e92202c339875d1fde3552775ceeb053d3f9e36680b10f993e863a280b10d9a015433385ad033e06ac0d6818f009a3ea46828fa11ae201a405e8d191e83084c77c4d198d9e1b3421984371ad63ae46b447458d9a02c402a866303561d1413982670ce6353a3a2c6cd0162015433181ab1a5609a47fb40558356015424ac49504ea09dc69544959a6e09cc6b94055a042067c0d581ad1de2063c05880ad009a1b3402a8d3719f234446b98d8f1dca01a4052871d10161d1424a8d49047a08e40ed823f1a46))) (q (q (ReplayFast.packedGroup 6 0x1346448d4304e23f7c6b5832d201a029438f87210e4620343fe87eb0ea61d343bc82e52041403605e80bf201a342a7efcd430606226405980d31fbd40ae6c5868b0d0640aa644c14f09e2362c7f2819900d2322405f80b71aaa3f64664502d9a62355478fc20f1e3d40ae2e78f731679408613880551a6240ac6b5832d06520b4c810502b9a6207841388c8d033201a43628303045208bc18e83210c560c4430390229913013436680731f7208f4698802b03b609d468f80a5041600cc38e8ef9101616b46448f72a0430134779820f1abe0cf46aa4f5d9a1616be0928d5e829f01a402a804d0d9e1b340a785af1eba01d475c8fad081e360c6a3835d1af600d41e38efd199602dc80f826304fe0a246ab8d35048a0784107822900b61bcc3aa501f8d9a404638b86629ebb16bc0a78069009a36247ae826304fe0a2414582851aae34d46b88d47017e078410781972022360c80f83f31d51407e02680a51df21c742d6880b1d461c247ca8d7aa02310c42db8ef89ebb16bc6c4814f00d2015436686630ce6355c111821b1a8e3d740c88d0f01a221140594f5d84ca086c05f86cd0cce16b40268eb51b063e6469a81e11ea23be43a683f30ffa1d541174eb5817e10c467d4777841e0a7c75a8ef28ec30cf46b145af80d206643b0826304fe0a2414585af092e353c7ff8d2a8b5f1d84142828904fe098c05784e909de13c40cc814f00d21b3c36685af1d72102c77e841d081e0d4406b865d0eee10fc58983cd07a635d23bbc04d0d9a19842d687511a5e354c10787768ea3013421b8f5d0b69197605f80b7197d16d602687970e9a0ea41e38d2d1aa2078410781fa81af13c40cc8069009a331469c8f751a4a34fc05b802f086e083c06b45af850a0a2413f8263009a1b146468d431aaa34c405f81e1041e1ddc32e8fff1afe3a8c6bb803507a6016c384880b0e921d447a881f9045216d42d782d5048e090c37d4fff817e10dc2db8cfa8eef078436686610b5a07ec3a687fd16861d543bb822905260c7206bc3c701ae02923b1c3c712611d86278819900d2015402686cd1ffe198c33386690ce616b411187171ad6350c6aa8329017e099410d832f053e1d843b187fd0f8e1d343928f51014a34c421b8f991afd40367888d549fff13c40a780550d9a198c33386730b5a088c7ff87171fc3015436686630ce6088c7ef80b31aaa1b647f04fff89e206640348f75198a055421b80b704d233ea7f0c06f1992097412288609fbf35546a183170dae1b6406880c91a160d34664825d1f47091477247178d9e1b3403a8ff90815088e36c86cd00e608e47ef80b2829f053c1118d7105163b9c6b1422380aa1b6436683031fc2351a0a7c055009a1b3c36684f11f46053c24b828b065a0ca416982e5065e400433186671d7219a433985ad1a62084c6aa80bf04ce40420a7cfa309e2053c0a5814d00d2015402686cf0d9a0e8c21b8fff2002333c6b580b7005e01d4205840f08220d4403f87190e2e1ff440686f90e3e005c11180a4a0031a2c34186cd05160cb433382e50b953ffe02a86cf0d9a3d0c6a18d3d00ea102c14586631ff3111c0594fa380aa1b6436683031f460ff47f0c073050a08e433180b30ce63f7e06482609f5b01cc3668285047a00ac367840e9f470c0c278814b029a01a402a804d0d9e1b341d184371f4603447a18d43198a01d420580b7005e02cc208807f04c63d9a7d1c437074613c4034804d0d9e1b347a18d4319fe331403a840b017a00bc2088f6904c609a47ff4f438d161a0c36680731f720a14790c5cb0ccd035e39086f300b5015636680b11de2035c05f80b700aa33a46588efd0f9a4082775c6cd0cc63e643398d5280ab067c02a4cd99dfa332a667cd71198613c47f04cc59a8e32f42789000996f19cc65f8d571dfa32da0aac6731a71015606b80bf017a015468081551e42340a0aac0d7017a02dc65a8efd00aa3f4c67f81551a22407c0d68d0e82ab035c05e80b10d9a403433140d780aa3bc405886cf0d9a035c0aa8cf11d723e648104155833e06b40aa4c8b9a123314798431f800e0162116c3f5200d055602a8fd302aa3e8c05880d7199e3594138831f1e4234ea0aacfa300aa0c7c06b8c8b045a3bc47e98f2f031e013405281ab0e461fac3e2871f101a1e7c3a987331e5e063c05486cf0d9a33640aa8153002633741818d691ae63ae48038d6a99bb1c8c3f587c50e3e20343cf8d411eea33fc6a383f7082215142ad855f1a8a0f742294cd9831e02a405686cf0d9a059c0f78cdd1dc635a46828eb902d205ac6b58cd91986182402383fb0822023a771c6cf19bf0c0c5974cdd9a2235cc66f8303047e055c008822883df1b3c67f81ef1a8e15140dc8fad16b51c9e39380a4845b067c1164cd786061b347cf4cd59b1e13c42ae422d835a08b2667cccf04de09c46b48f991ae5333e7e98d3d1a823e647f64cc582d63e02116c055063e035c6458fd307fa3bc4797818f009a06ac24b830304de0294116871f101a1ccc3a98151002208a411f8ef100aa3f4c797818f009a029439187eb0ef20c7c05480b120560c72645c0b10d9e1b347ac8fe51b063fec386422d82ce01547e980d707fa06ac24b826f06063bc4797818f009a1b3c36680a50e3e1c8c40687eb0ea61de47d18c8b1b06363c6878eb902d205ac6c48cdd1996) (ReplayFast.packedGroup 6 0x1d47dc8d35063a1b343678eb91b06078c4988321841e355a18ec6cd0d9e3ae46c183c71d3635ea0f1c05504f2321206bc14f0106363c6c480d7017a02fc05b8d0f1aae332c7888d7105ae078a180c5bd16710b5e13c8fd881af053c0418d8f1b1210d406b8d7103fa351c30482d705ff3c9469a42d781061b341268d57041e294a126c05504fa1d8419441fd80d2015402686cd00e63ee41418ef71a6a08f41968329047e09d40ed82d3065e348410581f90e9e1d243e3880b0e4a1d7405282990322355c7888d0e81af053c0418d8f01ae3f4c0f1ccd71a8d035e0a780831b1e10d40348197009a09dc052871f101a1d4c69a80d71a8e182418181e1045d035e0418d35029e363c21a8069032e013413b80a50e461fac3bc84eb09e6323c36280d71aae083c0fe866b03c60c8418e8ea905ae0b5419886050df5078e3358069032e09dc18082ff03c616ec2dc86fa83fb01cc13b80a50e421ff43a6871d10161d7464786c50d9a0a7c7768331047e08ec0ed8ef903f234842dd85b905aa093437d40d780e61c7c40686f50e3a202c38a808300d2013436682791fb208e411e8ccb047e076c0178f5d00fa0fbc0a480168107053c0fe808301ae13a43a880b71e4a333a3a8c083029e07f406b84e907fa09c403a8fe5033201a402686cf0d9a029438e880b0e2a1d447928d4f0636333a3a8c1fd01ae1c5e02a85b584f63212274c19900d20c0c38b827b09d201d436786cd0e2e103c1ae8351005609ec137821d1d723f9402686d9014a16d439087230e4a1ff43f587c70f2e1de43f68321063a3bf412e8a711686195c3a882931aa52d0e16985ad04051d46026865707520a4c1e38d508e2f01d402a902304de087436686cf1d7201d47f28055009a1b6405287230fd61de4644831d1dfa3a6c38b825d081602cc5a18a7108820a4c6a88b13078e354a2dacfe504de0134052871d10161c546ac80750d9e1b34199831b848a0c6c7ae40d7810607f40a785b501ae1d4405b8ccf04fa13a23a8c14f03fa020c2da80d707fa01d436786cd081e0d741a882631d723f940cc8069009a029439087fd0f2e331413e8d730ea216f46684cc5829e0ff402684971a5640746b340d78d9e1b3413186831d721a2c2e78fe5033201a4026830301ae029405b8f8106662cf42de8f6c81af098c341868b0b9e066439187eb0ef2035c1908b3d13b607dc3b1c5b11a5d035e39187eb0ef21a0c34585cf01ae34da2dac1fd00aa16d464284e88b6b020c0a7876307fa09c436686cf03fa3ae403a8fe5033201a402a804d014a1c74390880b0ffa1c546628d731dfa3a6c205840f08220d4405985b501a216f48138cfc99a333446944d739ad234bc78f8d52998b07f4644c055190b01d42774763829e1a0c36686cf03fa3ae434585cf01060664034805506061d8c59e8b410c9e1c5c5a147638ec602dc19947639a6e09bc34186cd0d9e3ae434585cf1fca013405287230fd61de406b44ef81a602ca06bcb3d064207dc4ed40838106035c7e98f251a79035e0a7808307fa07f403a8fe5033201a436786cd01ae13bc131828304f2103c24b8d2b1a9e0d742de80bf041e1d8c6b344ef81ae07f436786cd00ea3f7a1fecd651ae5035e0418d3d07fa053c6a48d2504ea020c69e81fd00ea1b3c366827d081e0d7406b43fd9dce34ea041c1fd00ea053c7f2819900d2013436786cd07fa098c205840f08220d740418fd304f634fc69c8035017e331405280770e3a202c38a86530101020e0fe80750d9e1b341fe840f0056098c64482790476020c274cefd0cb9020e11f814f0d061b3436781fd1d721a2c2e78075081e0d7420584e909de3f940cc80690282013436d868d014a1c744058709199a3bf40418b41167a193c5a18443166614f459384a3024e04840c48caf1295020e034804d014a1c7440587150d9a01d4367840b08221b140a5830105fe020c66d8cbb190a32fc2de820f03c533360268d371b0a35646be820f006a0f1c02d4c89829e352466680b719890ff60fe8075029e3f940cc8069009a1b3c366902d19123f4c1fe8fed014a3a6c69f8fe9081d40b603a8055204702d40594c89829e0c5c24a86cd0d9e07f403a8fe5033201a402680a50e3a202c38a8c89199a3f7e11e802b081d3d760178080999b053c7f2806903320c5c24a804d014a1c7440587150d061b3436781fd1d721a2c2e7807507fa34942de8b3d02963314017831b00fd322603a80690d9e1b346a48239047a08fc015840d1a46104420f8033010233320fec4f1029e3f940cc8069191207f46a18f5d1ad60a1c13e900d20593d7627881fd1a863224131814f1fca0664034804d06063d7413d8d55017e029439187eb0ef23f7a7aec14f09e2362c0fe8d431912098c7f2819900d2013430380a5017a3d72810c12505d1181e2788d3103c21b341818b410c0e17fc64684e909de066403486c50e3e1c8c40687eb0ea61de41148321063a0c4481141fd9912098c0a784f11fca0664034804d050609e46b58d55017e029439187eb0ef207f47efc31d066a3d720fec14f1fca01a40cc8c8904c6013427882791aaa02fc0578fb91a62083c6c582831ad6323427484ef0d8a0c0417f85b303c7029439287c70fda1c843fe874d1df207f432b81e305ae19ac37d4c89829e13c46c584e909de3f940cc806900aa)) (q (ReplayFast.packedGroup 6 0x91474f825d1a1206240b589288ef31b343678eb902821b6c7c080771d3e322c0c4894a86670524041824d03fa0c0c21c86f506651d46144901e8deb01d436786cd081e0d7402a855508160c0c10e83170dae1b642ae8efd1d3e15ac221843d04ba0d3437a8717162229941498afc8e2f0f2c1e38d788deb1b6c0a081891aa232fc68083c7127d0cce03a86cf0d9a020c207835d00aa155420581410db635f420f8333078e3a7c21e8d11031224fa0a4c6cf0106015412685550ab2124403a86cd081e0d741a8840b08223ae40fe826f032e01a402680a50e3a1c8440587fd0e2a1e5c38b8d75006a052439285b51aa63e0412280808293093403a86cf0d9a020c207835d1d7201542aa83510ab212440fe826f00d2065c02680a50e3a202c39087fd0f2e1c5c6ba80350e3e203437a871503c2005c0a48cda8e2f01341d383cb078e15ac6bc424d83fa020c02a824d09d61c5c3a8476185123e6238bc08303fa09342758303086a0fcc366889300aa1c5c2ae83588e2f01547a783170d9e1b5c3668d531d3e34241a68605866a2c122aec27f09dd13ae36780550aaa156c1818197009a0e8c2188f3107ea3a7c7f08d0b04fe0a246aa8d31041e0cd402f8f05038109360fe808300aa09342758cd70ea113ae12681fd04de01a40cb804d014a1c74405875d062e020c02a85bb0aba13ac3a8455d8d9a0a247cc86630cce15746a98f8f04363fc22ddc05506b1157613d828d1dd513ae367808300aa15540fe826f00d2065c02680a50e3e20343a983030d9a1c940f0822f07e20d64274866108862c6a274c04d0b5a3d021accf4f1b0909360fe826f00d2065c02680a50e421ff43cb871f101a0c0c041853b00aa1b3c362824d19ae32342ac855509220fd41ac83a687eb0f2c2b58d8686b31d4c3998069002600541ac8151045e08a428c83150bfe3a42126c1fd060613ac1268d8b05123f82126c1fd04de01a40cb804d014a1c843fe87970e3e20343a987330106015436783f5049a0a242ac84e90aa913ae27581fd060615746988d55041e276a2aec1fd04de01a40cb804d014a1c843fe87970e3e20343a987330106015436783f50ab212441e683a689d707f418184eb04f609347f08d8a849b07f41378069032e013405287210ffa1e5c38f880d0ea61ccc04183f5049913ae1d1868b0d061b342758d8b09e709fc79044eb83fa09bc0348197009a029439087fd0f2e1c7c40687530e66020c02a86cf07ea09342ac855504fe13a624883a70ad60fbe1e58d8c849b015402686cf0d9a15642aa8491074e0ebc1e585ad0cce15ac6c641fd832e020c03486cf0d9a09341f480751d72102c207841100560d740fe83311f723eb411e823b04f208fc1f7855d1a5e354c6ba820f006a3e047b885ba87df1b343678eb9087235f41998ccd006a3f3c040433180ea1b3c366840f06ba01542aa840b07d20c5c0a086db0dae3dd469f8439078e352477e901f1d3e10f465e818904fe33fc1a6816b1a720cd44a641fd8d9e01542ac849100ea1b34207835d06a200ac75c8317009a07f47dc8fad047a125413c80a50e3a1c8440587fd0e121e5c66683310c0a34ba198c04d074e0ebc1e385bd1a5907f6367805500ea1b34207835107d201347ba81fd0f2e1ff439080a504c6407c7f6424d810601540aa8331049a09dc0cb808300d2015402680a50e421ff43cb83ef1fa6350c2758fd306ae07f602a804d0d9e15642aa8491074e0f2c0fe43ef849a020c27484f307de1c5a3a8cf4f1afd1c5e041819700d21c5c392c0551e9e34ba38bc277009a029402a866b9e9e181638e880b0e12402468e45bb84ee1b3c14c83351d3e34221f7c27700d2065c02680a50e421ff43a6871d10161c241d183ef1a623dcc6aa820f03f6001402b43ef80d2013405287210ffa1e5c02a86cf06ae0fbc2ac855509220e9c1e585b98ad634ca1f7c357009a029439087fd0f2e015436783ee89e701cc02a827909dd13a613b8069032e013405287210ffa1e5c02a8d431a4a13a4275cf4f1a8113a602a804d0d9e0d5c1f7c5bd075e12442ac424d8106055402a824d06633d3c798424d9a9201cc7dc8317092a065c034804d014a078e38e880b0e1235240398fb91a6e40246914155832e01a402686cd049a3f4c1448f990cc6350418f81e30f2e1ff439080a504d20552126c05501ae0c7412683219e9e0c7e0a78f431a81053e1d18431029d0c7613482731a4d093602a80d7032e01a402686cd014a1c843fe87970e9a078c7a78d41049a0a1480242ff850a088a126c04d0d9a34bc6a08d5300e60a1411e820f03b607ea0f1c6cf00aa15642488555009a1b340f18357075e0e9c2d683cb0cce0a140fec56b1a89078e1d1814f9e86350a06bc6cd04fe1f32041c6cf0d9a053c04180d71d72360c0f1831d03fa35c412681911ea509366c782ff04e210e4034804d03c209342de83211df107f618e8069032e07f218ec0b719b107f66c782710d9a1b3c75c8d83087201d402680a50e3a202c38a81fd1aae3bf418d8cca83fb1b343678eb9063a363c6c1843904e20134052871d10161c2439087fd0f2e1c5c6c78d830872013469a85bd063e0ea20f1c14f0106363c36686cf01ae3ae46c1843900ea01a46a38fb91a6a09d42de833103fa35c40cb81e28663020c6a380d7017e40b413c8d5683c7) (ReplayFast.packedGroup 6 0x32262db8f50845b0e8c0028f43191234f40cb83cd000500160f180051e06352a111c283044500160f1808300d201346a7819703f2356413b80a50e3e203439987530f3e00146478cbb1fa608b469c4cbb9ab2020c36b86d9191719e436786cd18861a2c3418c450c9e171c61e400583c607e404180051fa6322a0fcc1e30106015436781f8991f1b3c3668f44991b083c6684b4380aa0bfa0fcc2ff168500161d186830d16173c3678d2702923562001c069009a029439087fd0e9a1c7c40687330e3a202c3ae870901061b346928d3d041e1de402d85ad00060014330815703f219a418c829e99171b3c5a1cfd5165d2c367718d4e83c7078c13d808300aa1c32392c3fd01a6321439280b28e1b1b3c069870c8e4b0ccc6b5470d91de02ca35dc357200d19ae3678c168b771b3c59745b9832e06646b845b581063b8a0f1c1e304fa015404186cf0d9a16d40698c8501ae02cc6988d6500e623a43048d248b6b078c04180d71aca09f402a8329067a1b3c36685b51aba3ae40698d5f016601cc47486091a7516d60f1827d00aa020c367868b0d060e8c0fe8d650b9e16f447384ee8a8b015413e8329067a3c4468141e383c6034c04180550d9e1b3406b83fd055635a475c8d6b066602cc13c85b486671b3c3668073202e23a2155c3fd04ea34aa0f1c08300aa078c15580d706663d3c1f7c6cf00aa155404181410db61b34798807508163bf474d8e9f0ad610f40c48d75191636041e8895a86671b3c02a85550106050436683a308723cc403a840b190a3a6c2b5843d04f21c5c7ee8b0c85571b3c36680d71fca363c21c84350e1a0aaa0f1c19700d201340f180d7092a029439087fd0f2e0ccc2dc872503c6065c034804d00aa035c24a80a50e421ff43cb83330b7219aa199c6cf00aa15642488555009a16ec2b583ef0665078e04180550d9e078c0698b2f11de02cc1818fda83c7065c034804d01ae125405287230fd61f1404186cf03c6337c02a85451a8e152606989d48a8b065c06b808300aa1b3c34586830a9223bc2a2849101a602cc13c86bb078240a235dc0830d9e1a0c36b8b8d07ba351435d84af188d2c460b58ff283c7020c02a86cf0d161a0c2e782ab0292020c3678cdf03c509d6367868b0d060e8c13a4a65901a1e7a4eac07304f202ca3e6c07508150aae367868b0d061b346c285cf187a2cbc621864f060631146a0827905551de602680a50e3a202c384805b000a3be2155c6cd00e608e415580b28b6b406c69e433f9a4a0b5c65d433387460e9c1d6835106ae25347b98d8a84eb173c0a4c5bd1879051666182d71a79020e02a80830292051405a80bd017e02dc1fa83330ef209f403780b2828b020c02a86d7028a1f3413a828706520cb416e8f8f069d05160a286cf010601542da82750f9a3a7c7a7833e925b1cf40e0433f9a5e34246a98191067e35723e6c2750d9e020c02a855904fa044c19645b5810605241fe80d704ea13ce1fe828b00aa0ca436786d71d3e3e2c1a74275828a020c02a81491e9e35a20a2c0830d9e01542ac84910aaa0524034804d028a09d427983fd1e4a10e46a78b4307ea09ac1e58191000f029438e872110161ff4384879700b2001c1d344f38746020c02a814900d21b34144866709e616b47c7901f162240046a78ffd1d6a35aa13ac145074605240418069009a1b3c345868304ea0ff42e784390b721f343cb87fd0e4202940c8814d06663a7c67e85bd041e27521fac6cf0b6909d61d186cf010601542aa81490d9a3224532843104ea0f2c1fa8b430516404213ac3a3028a3224532843101061b3c02a85550292050436d86d90d9a09d4057828b050a353c6b58d3d1dfa3a7c2058cc304ba0624682843d02d609144964275874609d2644c68b0d061b341318f2094cb0e8c04186cf00aa15540a4868b0d061b3453283cb16860a2c7904b438ad635b2532c1450746020c36780550ab21244034804d14ca029438e872110161ff43848797074e0d440038357129a016c6aa820f1a6129960a480830d9e064413a828b0b6b3a7c68242758d161a0c3668f20828b0e8c367808300aa15640a48069009a05142da827b1f1e09d41fe8f3109e609c458880a514ca3ca46b54b1183223ca46824a6586ae09ec2488055009a1c843fe8797075e16b4100802301a63f22279cfd31e5234f213ac27b1eb105161d18149010601a402a804d03fa0ff421c82750b721e5c3fe8721014a06440a28f8f1a163414126c27d190905160a483a303fa0ff421c806900aa09d402680830b721e5c3fe8721014a05140a681910f26202c38a81410db61b3c36683e909e6093403b802f00fe0fc44a38e9f031116e621c83a30d9e01542ac84910aaa01342dc835106ae25347b983f50759253636786cd1df509d6131827104ea349403984ee8b7310e436780550ab212442aa804d074e0ebc1e585bd0b7124fe1078a4c8f9b09ac13a8d268293020c02a86cf029202f43e68e9f12633d3c68447cd8106052405e80b70ef201bc05f8333049a0c0c05a80551f923bf427947798d9e3a7c65a44f387461b3c34586830d9a07f42e78e9f1a16344467e860906010cce3678e9f1a0109363678e9f19fe0b5c65a41fd8d161a0c36684f2829307f4181824d02920ccc03a86cf0d9a020c75c8055043a050436d86d90ef215746a98f8100ee)))) (q (q (ReplayFast.packedGroup 6 0x19a43a68eed1de6090c11086a705aa2cbc27684e70df50fee06880c90319017e778805e87eb015405e80bf1e3a197202fc01500061b3c3668ce919e609a4036805f0512199c2d68eb50326001474f8ce080bf0d5c2188015000633a405f80550d9e339410783f50aaa017c2b58cf480bf1b3c02a8559092201341e583a70f26202c384805e87eb000c672806d04d200147ff8cf686673ff47d08d38802b000c7e080550d9e1b3406b833319da0ff403881650052170c199801504f234f2199c0d700aa0fd47e9827b03f20cca1fac00300aa1b3c36683fb07ea01d475c840b881e33c4014816487f7035c24a800300aa013436786cd07f61564248840b07d201d4207802b00520d443b58cf919ca1fd421c83af0f361f1c3a78fc30006013467382131ea1102e367805507f6156424880d7092a3bc41d18f310006013467c8ce519e616f41ab83af19c61e6c0ee820b0f8e1d3c0fd43fb8d06035c34583a30b9e12540018055009a1b3c366800507ea0fa403a840f00520d441ae876b19de33e43fa83c708720ea448387970ffa1c8405280b71dfa32c21fac0d71de201542a4833e83f31b6c36781f8867f000c80a433380063f0402a8cf9190a3e42116cd490b7a3492111c2731a4907e60388f0b02ca036c05980c7019e06320f1c3a701073c5438440158006015436786cd19da34f40388f4b02c900160cd8ef119ed000e02a86cf0d9a020c00180b5017e001400a865d00de3bf480680a31aca3c94693822303c634e2051c28b016500560028003017a1512002c003017e020c00a8b0d01060014051805503f209ec39241f9802a020c00180b7000a1b3c36680a319860ff46958efd1ad6078e30482131455053e69583fd0d9e1a2c34186cd0b9e35a42de8c38814716d400ac083000602fc36780a30cba34e40378fb9002a349a051c0550106028c13d870c8147000c05b833f01061b3c00ac213145d001600180bf016a020c02a86cf01ae001432e8d4f00de0c0c05982891a4e084c4e940038106078c001801501463594792814f045a3e22051c0150006078c041805500a61b3c36b86cd0c9a0a2c194832d0cc60cbc169866903f2407c05182dd069e034474f80b306663cdc42640a3862e028c279833307de3c1c69a43ef809a1dda199cd550866355a0fcc28b0c9a0c5c02a82ff203e350c21984f31a8d005604186cf002a337c0fc4331866a2c020fcc00303f23f9436786cd1f2e0ff46b88eb908720fba0fcc015000601540fc87610512407c1988d69086235aa198c6cd0cc6015480f80830d9e0c0c7f08b2b111e0fb40598447162907e600180550d9e0cc40fc8d191ae23d246b441f9866207e400a81e30106015436786d706060ccc74f834d16020cd4498433386661b3c0418015060607e469a820f13a50cce00181f91e0e083c00a830301061b3c4e9433183f2005400180830282015436d86cf0d9a10c421b83311ae235ac2aa83f51d3e01d477e8e9b081615ac21e818919861c5c0b5895a8663000c21b843103c6020c18183310dea13aa198c21d0d9e1b646c48efd04ba332c1228a6682ab3f8c80540158006078c04186cf0dae1b3400a8fe5029e055421c843505ca3a7c1f7834d20323ae46b5831b866a402a172c6cf0d9a22ba0aac6cf0dae0ff46a48d8f00e63ee474f8d37069a3444107833513c5053e7a38d58802b000c0f1805505fe34f400a8f7507d210cc0aa8d46802b10dc0a783311a8d001617f8d388007078c0418005000600547928c8d0d9e28ba00ac003000a078c041805500a61b3c36b828b06520cb400a82dd069e3cdc4268f3a802b1b34001828b03c60154002801504ca0b94331866906520cbc326831700d201342798d35043606643a242e5800a0054132805500060a7e145832d05a60ca4197804d0d9a083c779874910161d7414f81578cd2198a00ac05500060a2c19682e5000a01540f180030516088c10d86cd0cce16b480f8d430d161a0c69285cb1f0e1bda001c00503c6020c034804d0d9e1b3464780031fa63e84052871f101a1ccc3a9879f02ae2d0c18d8ee307fa35a475c8d6b0666182480383fb0026005420881530456059c11f824519860324049431b9686055c6478069009a00140f180031fa63e84052871f101a1e7c38e880b0e2a020c36786cd19160ff435d8d6b00ea3bf418d8cc2991716d45a1c157000a078c0018fd301061b3c36b86d91a9219e43368c4482af323c034804d000a078c0018fd31f42029438f880d0ea61ccc36682891686055c33387610b5a33ec6b441578512020c03480550d9e1b34181888f02ae00441148245203e199c0598fe10b5a03243b08eb5198d2d0e1448fd30d9a199c3b085ad19f63502001c00303c6020c36b86d91686322c69b4b43800a020c116c6cf041e28ba001cc8f000a078c034804d045a000c7fe80a50e3a202c38485b51ad234ac10781e109d23a8c7ca8d668007078c02a800305fe34f2001cc8f045a00140f1808300d20134347868304d2029438e880b0eba2d0c7ba8d250006083c1e08cbb0cd20a7c7f78fe3204233fa65dc069009a029438f880d0f3e020c36686630cc202ac2748455002a3bfa647c19703220fd42dc422d845a078c7fe8005010601a402680a50e3e20343998753191e34ac18181570022344c1144c8f8e421ff43a6804d041e) (q (ReplayFast.packedGroup 6 0x1b3c5808a67066a091465a41f98d9e340465f8d5702d613c44a141658d9e34e465e8cff1a8e05ac19a84f112a1053e00186cf1936327464a8ea506060cc2009c139001b1a3c34186d705d20d240aa40058d9a001405680b1031e00346768cf319ca01b4027827301ae405467c82d7047208f421a8ce3196208fc00e8039029e004c05c8f3c829f000c64984131d4233ba006c005016202b4001868b0d061b34006814f1942035c0fc8d3d047a00ac0b241f9829e035c1fe80051ad6003430480a9033e06b404f414f829e000c0e7c1cf194d07be3048f9a82cb171c74e414f81ae00341d18005016202b4366819f035a05241ef8f63029e0074020823d0299053e0548062829b05341818ee30d9a13c466a8d0f199618240b58946829b32f467f8b111a8d052600186db1d4a32ac64a8ee319360b5c0c4814596223242006c005001a35ac69581fd07fa35a42de86830d16173c36d86cf033e403c68284f1029e182469e814505ae05ac0c4897c801b001400681fd1b163dcc341868b0b9e1b6c367819f205630f4181814b1a86266c16b8188801b1a0c00281fd0d1e1b5c0cf81ad029204a4174834b001a0552002c54900090526341868b0b9e000c3678c99195a3294752814880273d9c04040058d161a0c3668013000a40540cb85b91ad634ac69e83fd1e9e18242e78d69029e16f40a68b38800b07bc6768165000907be2dc81659e9e07f204fc00319420e8c36786cd092e0f7c031804300823d7c657897e80bf0104031405586062262009c01301ae40540b281230026035c80a809f1e9e0e8c0b280550d9e1b340f78d6b1a0a125c1fe860907be3d8c02f897f02d6330a0f7cf4f0746405479781ef19ae34c468582e5009e3f94771860707be029402f80b9199107be7a783a319aa3b8a04fc16502461a0c34585cf02ca1b6c366809f1ad634ac6b483fd055616f43048b3902963d844ca409f860640ac18186830d16173c36786cd013e15542ac849b03de182459c85b30ec507be341868b0b9e1b3c3668d371b0a36341e485b716522ce458783f1087a2c5a04fc3030d9a3e7c04f8d8e839f04a46af416580061b3c34586830d9a32646508ca7195a0c0c3048b2b1d4a3d3c2e783011949055e0948d62813f0c0c27885ba8027000c64d81231a86035c6a484351a4a013c0018c9b0196339c02a8f2f0db61b3c345868319fe004c05280b9197a01bc020805f0b8e16cc8128d470aaa10f47b0808e80bf010406580628027352421a8d25009e1b3c39087fd0f2e004c7a785591a8212441ab822d075d004e39187eb0f8a1c7c40687331a9210d40018c9b019634946a384f103de054c13a801319b9015602a826f04da34aa02ac2231a7900362788d62800700340018055050e0cb416e8cd3001a102c001c0550d9e1b340ab807502ca055c03a800d00061b3c366805f19ce0a0c7ef405f80be000c6748ce5041e1b3436781571d720fa40068fc10d161a0c04f8d650b9e1fd479389ab1dfa3c5a04fc1cf012e027c0068055053d055e778815683c71fac397415780be073c04b809f001a000c02a804d0d9a3394674820f02ae01cc77b8283047a08fc194832d03b63c6a0abc003039e025c04f800d00aa1b3419f8ce705160ca4196832f05a6055c1f741cf801a073c0fc8f2503c507e6006805507f609341fa41e3839e01d402a86cf0d9a05940e7805f0d9a1b3c75c800d00060134345868319ca33c4674820f04ce090c6b285cf087216f47f588511e19073e00681e300aa0a1c19682dd06521b5c20780711e1607e41a781cf016507e602a800d050e07e2207c00d03c6102e02a8287065a0b740018cea83c7078c77883fb817e02f400680031f7a33820f1c1e31de2003402a82630652000c67282671f3a33a20f1cef100be003418b800319d233cc67281e3086610d42798cf683c7083c0018cf300da003402a804d014a3c34390833f19ce1ff4145874d1d1e0cb202fc00d0006015413e8329067a3e9a006c003001a3ea200ac4310ec235a2006c01500060154367805f001a3f4c199875103c6064c00285551de215bc67041e38d9a1b3c75c8075000601542058003009a3bc46748f2f19f202fc21c80a50e3a202c384894d06ba3f9a006c6cd0d9e017c75c801500060154026800d012e02840028559129a12441a8835d1de2126c6778ce919e2339438b8035041e078c02d400d8d9a1b3c02f8eb9000600347788cf0801b005402f86cd0d9e01d402a800d02cb0594014840e801b0c7412183e90006013467c8ce919ca1fd421c80bf041e25341ae8cef078e1de437f800d03f5090e36686cf1d72000c02a804d1f5a2534014835d0ed633bc6748cf119ca339c01a83c7017e083c02d870910161d24644405f80be0fec121805f002a1254778800300aa33e46748cf319e233940368435088e3d3c0024447817e0134052871d10161c2405f80032012338a121c05f04860fee7e98ef1067d0b5619a81ba8487017c00a8ef107461a0c34585cf000633e467285bd000624fc674405f80060154367805f04860a243b08cf100e23c2c0b280b301b60b52121c05f002a3bc412142d58db60fea121c31d000601543678cf319e233947a4800300aa0bfc67381e11f82180c305806d19d2083c05f8c87009a1b3c36286cd000a33dc79f8ef9014a13a439086610ffa) (ReplayFast.packedGroup 6 0x29438e880b0e7a05140df41498db606240a78cbc822f1b3c801410f800a003436b834d013e065c7e983331e5e1b3414487610cc619a408781170606052436d86cf0db21b3402180411ebe0114657842f1286251c1f88940829303343678063089206fa08bcd3919fe0c7c6a080c100a2029438e880b0eba3fbc10b8d14821f1b3414486630cd203343b081970dae0d347e983331e5e059403b806f0166043c0aa84f1196e343c6c18ffb066a030402882431e69027e7e980030d9e1b3464d8c9d192a08a41818117066a0a243b08b051602198c65283f115fe10fc2138afd078a328a006c0051fa6000c34586830db21b3413d800d01ae027c6508d6b1a7a0ff430481491ad2171410085b1003a3a8468d85a51ace167c62e409f81ae0034002827b1fa6000c34586830db2027c6538d431b160c0c0a48d7f0b8a08042d8801d1d42347c2d28d770b3e2cd204fc0d7001a001413d868b0d06027c0a485c50402008c0d684ee8293032c36d86d907be018c00c801f008201142778e99085e153c229409f9fa6000c6568cd7193500360028fd300061a0c346800d194235ac69e8d71019613c406b83fd0c12027c6b4812b1ada128c249866a801b000c0e780051fa6035c0a4800d03de05346c78d4705c207820a6cfd3029a07be6b184f11dc634ea0a6c4f105c20552006c27b1fa61b6c34586830dae0d2c0068189029a0e8c2e282f104090036065827b0d161a0c020806305e20f7c2e28204800b0014006813999d6000c09c8c92800b0034672804f19e601b40028ced063a33a47df86d70d9a0d346708193066a03040fc901519f201cc21a80a50e3a202c3ae81ef1dde3fbc11f864f0476076c77c41f999da33947df81f907e60c6a0fcc0c1032601b40fe866903de07e20fec0c10326013c052871d10161d741088fee83f3013c36686630cc20a142d68fea83df08246714129800604e4650400d801a04a46ad41bf835a1552094c00302523282006c6cf001a3a7c0df41e18d9a0c0c0f741bf801a16bc0068005000606fc1368caa837f13c40fe40138006326c7528ee2801b004c002831d0dae0d340df800d1a623554685804f066a03040f081ad1b1100360df81ad000a000c006822d193906fe36b8005069a004c18e819700d2000c36781bf194e34c46aa8d8b1a16013c19a80c103c236240fc80770aaa05143a187eb0e463e1405241f99a161b6c6648189029d0786685819700d21b3c7f280a516b62c2c38e814b10161cf40dd41bf800a004c13a800d037e340c0018129192906fe18e819700d21b3c19a80c1037e34dc7c48555028a1d0c3f58723014a3d3c7aa41bf81820cd40cb80690d9e013c0df843503f202920dfc04f01820cd40cb80690d9e15540a287430fd61c8c052843106b105162ad81c0801b1b5c002834d002600340a2822303c206fa111c2231a1d078606180410dae0d340f086d7069a088c19a824d0d161a0c2e78d830b7a2da20f0cd8f09e20c6a0a2c0030d9e32547528f7a801b1b5c1a686db031205140f086db0312051468784f11fe600340998cae83c30cd4111814f199505160018c95028a32aa0a7c16b12b1045e00186cd195a326c64a860906061812009c013033e045a009c6d9000a1b340098073050a08e41308117018a02ca08bc013050a1b34039823d03b6001408b8d311aaa347c685804f04120cd4060901305fd045e00286cd002601cc1428239047a08fc17f8667035a1b5c1a6802b063a065c034868b0d06045c0a785cb02223a620a7c003195610cc0a741178056000c3458683193a355c27885cb02aa045c74c414f8006326464a8f7d192e013c19a8eee80270014009814f1a62067c6a181e1009e3554685833501820844809414f8026067c00981ad029d09361ef806284531b6412e80031936093464e41bf844634d2009c0050006004c65381bf0272357a0dfcd430606355436b834d1a160cd45854013800a06fc11480130d9e3a7c278826d8272358a114c6cf1d3e00140018ea503fb049400641bf800a0c740cb80690d9e1b5c366834d037e34946938cfd06060cd4060888b160a2c041f984f1014a34d40fcc71d0aaa202c2ad892c837f1b5c002834d063a1b3c027814f0aaa15642ad856b03f203240df8303053e0aac02081fd05ae343416e822904da0a544ed426d8d9a2c141f88aff084e10f41368d0685bb10c449842d78d9a0cd458283f115fe10f403142ab8ad6000c36786cd192a32a419a8b0516020fc457f8427087a328c57e8f4f0786329214fc00504eb000c64e81291a9509b61e78afc84530784181804f032e01a4052871f101a1d4c1148243847e3b820dfc6cf0aaa15ac2ad85590dae0d3418e86cd1a7233fc6a28335018207f40df8b0507e22bfc7a78427087a350469f83c315f907f60898154837f065c034814b037e1d0c3f58723064202920fcc04f032e01a436d86d90d9a09740c481f90606078412181fd04da32d412280bb14d608a41f98f8c84db093418186db03120cd449e811d195d09360018c951f463242121c3031a0232fc0b5894a83f3065c03486cf0d9a34e465e8cff02d602ec19a81bf12aa25443a183f31f5d055e39180a4829f1b5c002834d029e07e42788156845b355c111c4f103f304a400641658db61b6412e818902ca0c0c0fc81fd09e2343c7d18cca83fb))) (q (q (ReplayFast.packedGroup 6 0xc4419c48118b0e0fe2407ce8106223ed2406c31105263a52399c733074d202e27883f6900b3f3c03e47fd892a0c7a305c03d0c151fee039828301651fe675c8ebb0c7a0b5a3fac52d03151fce23a84ba8e570f4423a80590e5603b23f7c5950fdb1acc34b424184ca077c120822a8ebf10e42d883a885371d7c14d47eb834a038408c42b989320ef2158c2b901560ac23f3c539011606323f2c27d06591f7e22e84a708f11f7617d8fa48faf14bc37147d58a5e121a3e9c6af0fa31b9435e47c788d60a7a3e2c0db02b91efe18b834a8f6f119424347b58c721b8a3d8c36307710e8637286e2872f0e5c00f83a08f53032404842cd859a1e9e34985a88f4b103c18f479f8dce1b8a17cc6ad05f11e76294846509111e5e20187248f271194246479185ee0b423c5c38b0f0f118c2454785860210242ba477b88c612223bcc6eb0dc51dde295840304991dd6205831e8ed71f2c2b04769881e201c35c47638f5e11e23b0c5910b1e00b23aec3f506351d4628a875083a33eec19c41c583a20714059475b82120b3a3acc7a909ce09423abc7bd0ea7200c35c475188be13ea3a7c06d086a141a3a6c52b04d91d261ad83d9076d1d1e024808e8e8b05c403e47438b2608a239dc0bb082600ec04047398a66063239bc035078e0ea4399c08300b11cc6020808e8e5f0694070815c8e5b164c331461d80fa18740de472588d6149c2a5824c8e470d6c390c49f076d186e31d861a8293166c0a445bf8b7e170434b471f80de062a302c36706ca1a5a1a2c3450dc5095e12b86048e3b06840594717857e0b22386c2b30dda0d2a37fc0590dfb3f3c03f46f98c7a0a5237bc765066d1bd614a883a8dab16342d146c584fe0aba33bc6770cea1b8a117c1ab01650546181826f013e3de40a88011045d0546181819702a1194e13e86528d77190c749468d835e028a340c6650cc619ae2c982948cbb0d4c1d34653835e13ba328c0d9023118860d580a28c3f06f403f861d9ede1cfa30dc58d0529186628487188c27027c0a9460f81aa03aa306c5071e1d182e23a80ec8c0f0a2c3324605885602422e7c4eb0641170e3ea83f88b770324213809086c30c84275833886bf0d841af86968b731b9436145b581a2114a2d7c0b91ed116860338fd08afb019c7ae405b809a016a02bc04d00ad0176026805c80b3013402c45758d8e184a2acc6c70c1d153e363860c89f31b2427c44f58d9213d21fcc69b0b41054603481508103019c040422b80d608aa0a9c06902a50eae02883aa875301441d4407d80ce01f21d6c06d07f10e9e02883a683f701441d6404f809e07ea1fbc06d07ed01fe033807e88fb1a7423e447b8d3a11ea23cc69d08f108be035822e860b1b2c18244fb8d9213ea27bc6c909ed0c263658308860f1b2c18344778d3a11da2a4c8050ff115164028768863b204c18e450f90261d5a286c8130e6d0ba63fe82e88a171ff43da45098ffa1cb2283c80b1fed13ce40587e689db202c3ce44eb8f0e1e12274c7870ee9139e3c3875a892f1e1c39d44958fa61f42223c7d30f7d103e3e987b0881b1f4c3d3440b8fa61ce2204c7f30fc90ff63f987a487f71fcc3eb43f5903a1f7a1f9c77b0fdd0fbe3bd87dc87931dec3c843af8f8e1fb21acc7eb0f890d363f587b6867f1fac3a14333901a1e2a198c80d0e8d0c8640d86d4863f206436a431d90221b5218dc80f0da90c0640b86d485ff205436a42f18ff61a0200bc6fd002d0ba637c8016829b06440a642e58d923f32170c0cd1d2d02560378094812301bc04842df80ea102216ec07508190b5e366861a847b01cc11e423580e608d211bc073046d08e60398238855701cc746423b80e608ea14fc6cf0a110a56366861e84eb1b3c285426d8d9e1432126c6cf0a0d023e037808e811b01bc046409380de024a121c6cd0c3908b6366862084531b3430c415f80e2057a0aec07102b9058e038816284471b3c28740a587d20292009c0730025000e0018f4c83fb1aac76741f986c60eda0f7c003195907860018ca4839f000c65141bf800632720b2c003193505560018c98829f000c650414d80d203540b481508293166401641458fe61d6209cc6ef1d0d04a62ba857d0dc5045e0d18558821f15542ab846b0a19029606b80a50d1e047416540d7801a029616f8004813f202c398405f80ce02ec125803900f9004e3668fc2801b000c64f40059de200140068013027233b46708ce9066a1b5c1a68ce91fa6339c36c8ce304b6090410b89a6802700340028fd301ae4052006c0131ab6004c094800c80270034091800d000a3f4c3678e9f002500560cf80b2801b00147e98f2f00061b64366800d00be32846b58d4f1a7a00541fe8609019a027c031804300823d7c12d8653195e24ba04fc3fd1a9e000c650868b0d061b5c36c86cd07be19e42e28d690cda3dfa00acd4f1a0a03040c8800319423f4c19986cd05121d8400a8d6900a20d5c05287210ffa1e5c33385ad07520f1476d8d6680bf1b5c006834d000a3f4c02f8d551a16350c19a865080bf001400686d7069a027c087805f022e027c0668fd30db61b6412d8f611ec9045e7e983030d9a3e7c36c825d1ab234443298ee480bf033436b834d1fa60ccc69c8d4919fe0cd408b83df00be052467f41179fa634e467f8335022e351c0608435032e3cbc3678d4100a2) (ReplayFast.packedGroup 6 0x52c477431780ea01cc0388e091c2a385c70c8dfd1c36157c30488f485f3049408f8700857722642ff8247825a008405681190576091c269891485771ba448a4247815a008408c812d048d0976322825c848f0be448a412d882a22640968247108217f437a82bb062e17fc40488788577210418783170a221b8434c86cb015e01d403986810bfe090c4048829121e0aec19084e90612088443a46f58bfa226420a812d048e210418b86e100ea01cc37a880910f221d43df8221121e221c12147bf80e601c43df4879815a008408c807500e2052c43c488780e601c443a885d0bc2242432c890f04421efe3df81251c0d1efe037807300e236fc6fc81711bc91bd644c85ff048d17f6123812d113217f43df85ff8dea22222fec06f025a1b84039825d11321054420830f0a221a6436580af00ea01c43408243110e22bc477890f119217f470585ff063e111c3a888df0a5e14d441d48c980e223246f6811f1c252326038806f1b8e05c470081251c2517f636585fd0c120c842748309057a2222457c075015a008408c87250a5620ea443c0ad0042046444c8415025a091c420831700ea01c40a588af101221e64778879110e11ac24d822290f301d4392852910f223e23aec0af0eb922be09680af0dc201cc037825d0ebb029c15b455984421d742ac4247882a091c42047bf8dc201bc03982a904b90c16365830d0609091e123812d015a02bc19687be90f7233430d88c885770bdc15d485f8d260b3a414c829121618c443748298c4a18ac43847bf8f7e202636f8f928f7f1c04092806f00e2241a2e7c5ed0bca215a2a2c6cb0609091e0968415113202bc0568323048e209443b830f0a221a64365806f00e2151418e877f067206c4380811f125a383a2a2c6e100de01cc43d825f10bd091e09685110dc21a6420a88990d9601bc03982bd0d46173c414830b05b61d9c2a2876f063a1e0473e8337051a091c12e88228b9f02b40578323082a22640108119014e01d403788af0b9e1c940ec8701023e24b40388e0e8e0301bc03887bf1261173e4a38700825b105442088990b9e0484096892f024e20222e7c5cf125f02b40108119128223ba443c06f00e60c0c6f0816d1be91efe4978df102da372a380c899082a20cc187887d0d460af405780ad00de0c8c4508319110e0b6c49783070c031dbc3b345cf815a008408c85cf0ef6105444c80af0e020c8c44486010deb0c6445846018c02052c03780711bd2370c0b888871161180635182bd0d321b2c03a8073105e20a422f851506160c6416d87670ede1fdc18e8e7d0b06188c30086f48e0302b401081190b9e1dec20a88990e021bbc0eb85810a7621040a587bf12aa237a498c9311bf925560a58519061e1a64365845f096e13dc22388c1089210f448988d3110718bc18f47018b9e1c0409282d090f312d446f4701815a008408c85cf0ef6105444c88830e0221040a588f90dba21e2441c82512b6052c3df4701815a008408c877b05ee1c023dfc06f00e2220c6f547018f7e1c02404c14b00de01c46fd8dc102e2379a380c6a3057a2024380883490130af445786a3105e12d416d86b90e0a2022457c6a3057a1c06187814b060e1c043b848839bfe05c46e245cf815a02bc19685ce90f701d4039862b0c6a274c44145cf90f61b742e7487b80ea001408d811f0dc60d2c3118103015a008408c8941128e046c08f80e90d32105444c86cb115e209443d8877061e14640a5845f063e102c223817509ee06e429d858110fd22be34c86cb057a1a8c457882f1052145418583190e020bfa457c8af1161251e08d811f082a21f44aa88328b9f173c4a34955915e22824a3c11b023e10544448841115e22c437788f88b9f0084056811b023e04644a08415113201c408185cf104a21ec43e814b096a37fc0dc887910ed173e4a085cf11dd250603a807111a311ac13645cf8ab6173c420814b10f225544684879815e01d403980710dda237c34084b50486387c70e8e0d0c12243a2e7c8af105e12d4468457d805e01647e7857c882b226401080ad023201bc03889410b9e10544bf894710f21b7c4be4947815a02bc03780710646072c4a349d38c3622024cac8d7096a238a43cc87903960d2a4bfc06f00e21b844bec1890236062a43cc075000a3b24037807300e203ec16586e3129a061434985390a5a06c414a8879110e255444e88a112fa22a2443c30b110d21e603a807300e221ec43f887910fa220c25a897d87e2397473c83031c39256e43d84b510fd255644f84b51145253603780710a6607340c448d180e601c47088e59060639b2443c6a3057a0c6476545cf80de01c4092811f0309105601080ad1282046476488990d9602bc03a806f00e225340d881cb02360494191818b0dbe144429c894311a2221c46e88ad0d3a0c2c18c8de31cd60ce420a85ce929b01bc038894781f606124a1c6ad0d7d250603780710242049c0c242bb85760b2a3b1c76305fd24fe3d28476926337a40b88dc2925f05a40b58dba920f383c6f1816d1bed22be0378907115e24b66f1816b1c45241e0388e0f115f0c6444c488b80920242428ca1314020dc44f843058c56088418d8f83060907ae0f581ed0d2d20ee0698456903b01b42198506903703fc1684819818e09540484817834e0572067c0cf0e3920560d180b29027)) (q (ReplayFast.packedGroup 6 0x3072696cbe5095a2e0a34fc6a30d3e2bc23e4c699062d13e628985610f9213e2695c1090a6e349e2468695059d1c7e038871e9a4b0fc43b54d2386ba0b7a5eccbd90c5234863158a8a97b32acc31b8bd88ed714f43b58e7a950b2a14314862b0c4a2a1a558cab10c5218ac5444ab1956218dc5eb4d1f8a6e03f426c848e9a3b19041d04ceb8c8e33aa621c2890cc52fa63648c4297ab06c40c34ba189c23ab219dc31d0efe0cea557c51b0a262fa2542ca8517aa18dc5574a858c5e18c45424b95974217942f88b94974331942f58ba095433474318862d154134766328635155d346e023808c976f14742898bb69a33118427a4d158a7a2b6a689c5ed124d344632089e29a1f1ac434b4d0d9a1a147428f89609a1b2efc29289869a17342c5e18525131d342e28e851f12cd34261478e94951b2a342898a8e9a0f18d418e479b88ba30521d7c3af0f3534162c885a89863145428d8c30986b145428d8c3488fb11f43ec4d038b92165c7db493f8d3a24fa20dc6b10766128a206c41b081a0fe21b5c36906d5306625584b51831257e313895e9a0301ec20d4cff81a60aba5e2c07b04a12eb65d686350c662a125d6caa10c6e2f124afc62b0c522a0a4aec95f175a257428e896a975b147c2928bac92bf148428d852312bd33f64b98525176533ee0dc836099f30a3412d447d881e11f2611cc4d094e308a67bc6b10b8933d61b182de92ef12ac4bb4cf38bee177c51e4ba38bca179c5d1477386320742184c773061133663508cd88ed71df43b54cf1819a018a0c4c141031133be2f68a5299db1ac425141ed83da1692675c38913c533a60d2816099cf034422c4ce589560c5a671c1b902f1338606982b696f71aac2e247ab895e12e45bd475188be1d443d584768f931ee43e447e38a921f8c2ba41d183a23a021c9c3930b51337e0ce80b28f0b1b1c3c24cdd83ca0a0411e4cdb87ba17225c4c4b3096a129c5c441d9833a076266cc4af062d187605c861c992303046484a6b80ce29aa66bc0bd0379332e3138cca814701bc0514cb7861e32da040c0390101033e13e80ce8e8b00dc3a245a1805e168261cc1a91871327e0d48c9e991b00dc6464b298dda2ca23a9c5310ea5204631388108fbf146c3ef42578192095a66ac6cf02c600a436681611df6069c00240e78352039a265c6e709951c0631b87008eaf03ec4f847498d962262155c281055508de055823700560b7a399c2850165003e24c8748800f1a843ab8e7a8003001c000800f0e65334e2c6863b0b490eae1a983aa99a3194409f4ccf8192024a666c1af0aa9332e1ba881099933324665862f0c5a2f12665ccc918ca18cc5ea4cc98c4a18a43138bc6998f14bc2444cc58d4a1a8463d4cbb8bce32ea661cb9f0c9e2e9265fc6b30b16171265eccbb173217cc4fa4cbb8bea17c452149ef86ea0dcc4f74805980e0dd45e84501805e2012073c0e70a01028e06180a28e63030c3984cb78a323b5265ac69706be32c62cb802c995f0d6c1db4805816e201402b43798b3e0de2656c6e519570bec35e4ca98c7a16642008228994f14cc37585cc865706ac1954ca58a720632648c1711921328e0be815e8ffb1ff42b34ca180fe059c40b4c9f8a06057a64ec56b0aad326e23886968f070cec2b384950f05326620f808e992f15e42b986e2992b107474d8c938f3a0e62648c24b00f9323e1498311067532360b880b900fd322e28487348c3300dc05c86188103092c04044cd899a114a644c2211cf9321e35086b8990b06e42b345cd8c8a1b8a2d7c0690b5d17262e686850b9118660b8861898bb12442ab4c398a0615525adc35707ed186603f861901d92d0e321863905bd2ce632085a2966b00d402c837916570ccc3854b2985520d3a179c6af05e6233258bc6490dc52c5622e84768e6f0d4c39b472d8b961cb42e64b118a5a1b8a586c6490f4e0b22585c58b0b95185e30a86170b892c161a983c3074d2c0600f8025005639fc2454aff88420d742034a6b84d602ec7ad45018a020c9a0f4c1e903fd0dae1b5869694cf140c75d4a2b877e0f9a4f8c2ed1da506860d087fa93c7162c2d1440d881a1f6207bc2c301ee0b3a4e9c381071e00b24bfc4d70f3925f602480948cd701d4039866a878f368472383c71c91256e71d8e4b0c1239424aac9050bba21624a3c5f30bb2214a4a0c6ab1199072e0378071039524c6110890e845b02bc03a80730d0a1aac11646fb8d4e162437d492f91121692496c24b1bb5241e35586bc91bf008c0ff48cd8dd21af2265c4cb128523260eb834e915f075c1a5475380ea01cc30d806f004a006431e875291131a4c16448878a420c5a43dc6410dc50aee31b82ba845b0a5411686390cc921e6320886f8b161692404cdef1bce05ac6dc47bf8c72090a3a9c42f087a0e72380c07500e618cc314886b0c3621ba37ac5250a3223122fec06f00e6192412f425d80de01cc154825c898701bc03885370212062a20ac52f09861dea191c323109e174c42943238bc217b447d43178ea60bfa17cc0ad00ea01c44a0855704e90aee03a80730c5618d443d424780ea01c429482468397072c0c2424788ca09b2096c247057604b420a8899004202b408c80af06460c5c17c82fb107d0c5e48a80af015a029c03a807309a6250c36e86df0dce1b944a0855503b21a0412183171082) (ReplayFast.packedGroup 6 0x107c0648454809f099c0274f359ede3232798c08300b93cbe2ad84569e530f9c793c0c9084e1d1a748c03d1d213c962c982d68fa70bbc3e94cf986160c6473e8337043a33e2790c3191e3f1b2c1858e9483cf07fc0f382c8850f0a1c0f44f17808e025273fc2c1059137ee324886e9beb19242d24dc18a6e39fa061c04101851d2e2c98df486633c5c6fd8dc083e71d2c19881f29e3b191c2d54f1b8a6e12323a1c6590e853c5e0b88dc09e2305c40b48dbc9e1f39a42db8e4480b702dc02d4f0d850a08f270fc6a703ee387a785ce7d06321c1a784c535091d3c1e34e852306393c0e1db8dc9803e018a6e0cdc902d237026fdc16d1bf5317e5248f03148629542e88a4a9493317c5248a410bb228f2524c5d30bca292262fc5e10bda17cc62f4f039e0631ac2ee8c609e07175c2f48c769dff17bc63548df91be02ca10ac03304293bf601980589df70a2c3314ef9805e01f277bc5ed12453bce0f582349b6b36d42788db2842b085402b4caf87ae32ba1d4c35708620ea249bc02f00b103960728118860f0af4183491d83520572140c937123a07dc4c441e583ca0a040ff4bfd98922ff425a8c609de30d8c1df43af875e19522b0c43b0ac139ee31d8e7a9ddf100c3a64eed82060b42381c703190d354e3568d528fa30bbc3e84eeb8b2a0ed42e54ee7820613642454ee58d9e14b41d04ee38a86054c78c87c29dc3164c2e34e7f9cfe121a76ac40504993b4e1758ed29d9f0c3c18e4ecb85d61c5a762c6cf1d893afe0298d789d6b13c47024a058c5e281201fc6250c52281a00bc355007e005a756c03101aa05a405e81531c020162754c43716093a962188357074d3a861eb87229d3b03540c881528dff0f4420986fe9d33157c0ca8cd69d2f038464f472b80621caa748c353078611d41bb4e8f87ca03342b584529d1b032420f808f003e101a73dc58d05ad39e673885bd1cd1397630a82de85cb052c1724e5989b21e72718c38b1671387e15e831905b1387632286ed055219e270dc6410716278a648c037192137d631c8df48727192c1c940a3835e028a040c0bb01011d1605c87448f8f149c3e3415b8a5a056a70bc6491bfd1ede29487b68df71b1c37d4d078d36341a70ac2971d29384e26b8cc697af384c63e862f17ad384e312862917b53846130825f054208f2706c06f00ea10ba705c2890cf1030e06180909c13163c1c285a29c0f145429088c49b0b36142d54e019e321c2a66cc51d19b10b7616e80049bff16442d242c7858e0c9a6f0cde116e937f62c88d3e9bf3097c13082a304791f1e2a587c696831b2c3638b409bef144c3b54b2f8d921b2c5974d89872a3622233c38508ce12326fac65905ad2f065e08bf90a3a2eca5e0c51b0a422f02496ce55125a38c26e5c6411b9616926bfc0fb03192f0e6bf8bfb0a422f0a6f4c0751bd137c628d8a1c9b07360c16f4def8b9235b40fc4d7b8bee177c526415b82b635ea60ecd6d183937b62fb8a2e9bd702c47844de986ba00b26f3c2f71b0135d616e858f1ae9350e3478d429bcb1824115436986d2101a5c3c311170d36c66d88e63041e39326ddcdbb157137865a2831915f5094611082509b971a4c6a2479b9ace1e6c5f6415982b20a7a162c6b3058a1a5a6e3c63704a537165cf85e113fd370e1ad85ba9aab27244ed831913d930d66aa8c349b7732041108b449b730a5432d82349b1f1694349858f0b220b3c6c6c0f3005916ee16082c300590c5e34c869f062d0b161628d8c809301242dd4d8d858e00b26c5c5e114a536261c280fd1b0f03dc16782c1005936161cc8d838b1e16926bfc51b0a3a2ed20e8c319061607423bcc5371cfe00b407a8488897314cc3bc41c3831a062c0e18326896f35fc25b84b89b0303ec1684d7f9756304c2598c5a896f12dc25a8b90800301440004d799af239041098dac9afb14b41264d7b88de0a7a6bcc21104363682443c6990956221a6bbc08b04bd35d61ae85a89ae73de439e4d7184f20aca27bc45f0a2a13da6b6c6b10b8d2be63518af89ad71fac0c34501849614024fdc5eb0bda17944fd49e98bda27a25bbc37516ed35a60f88a5889ef13dc18d4b7786e62dda6b3c45f08c22f92222c445016535965b18311154d358e2578be099b31a6466c4d5f8d621a5c658c595196135762558c1e9ab717b451d4a0f8a36283a6acc4c50ef5332e2f689b288fb0dd423e8cca9aaf174c2f68a3282af055c1ac8542986b30d45fd4ca5820a02246524d558a36144c5f744cf8d5a133c7674d53899e1b02550caa10c4a18ac3138aa29aa3146c5464d4f8c860e82273c4e70fb530fe36486c7187d047e08f8125030d352e1c38d1e975b00ac238495f92be2eb26a4c605077d351e14481e894e70a5c5394d4581f60b3a6a1c2f71f49350621f86f09a7f19042d24d3d81d20b3a69dce8115c934e6780879489ef1ee427b4d37820a0b3a17ec2fd1d5d34d61c785a69a671b1c6404d318b1633da5eac14117a934be14481fe9a5b162c2d34cf7876633da672c6a119c92fa675f86b88ea30fc43a84b8f803a00ac1cc47ed8b161fb25c2c6c717d112e65fd84b917092e2628d851518652e1e147833696fb029c22c47ab96fa2e243d58d2c8ea314543a84b7d96fa2e1c5c74bdf8a262fb25becbdf17f212c45be4b87895612dc5c34c1d876e17225c7cb8f0952))))) (q (q (q (ReplayFast.packedGroup 6 0x228c3808891044239f443f825185da24b20a2c663067601943e982bb004205142fc806f00e609440dc889d04ba01ec6ec8217108d09463a48564828b198c19d87d300ca1d2415d80210d320c743e5814510ca218c4118869096a32120a2c66306761f4c03287490576008434c8301028a09443a685450acb1a6418e87cb00ea01c42b287fd0a7620fc7a889948e9b198c19d82bb0e921f4c010869905fe200c41988311d021d3441243239e820c8a3a6c02110621fb2128c8c70e02224441a807b04a115160dc889d04ba2f1219dc663067601940f0c1e102590ad646d88cf11562254442890b10e2148418582bd063215120f0c0a7015e17f415a8f4100de01cc17687570e9a233c41e81e110e201ec6ed474d85da008403985f3108e1cb44158293108a088472a472d9e822152179c2f3104e0c3441146638e9a19ac19d852b0cc61cb23a6c8370041198e03880750a5601cc3a686910df2198a41bc839106d198e038807504da1a4434388d1004202bc012843d076e198c2e288c10bbe17c448148498d42221a3fac06f00e21fd241fc83f095612d4470483f91aa12bc46c48398a56110c17c4837887e22dc2fb884c9063091c4178071095612d441887c7106920b601088950be62112415c5fd1085208643881e1105a233a1c8c64707211ffe74087ff1cf91fb6123882f0d9e0afe41082bf0e9200842f685f70bc220dc41588390c8217f43f689e319d6116c1b682bb127d0fbe769812c84bb223412e8f410bfa22a4110886284bb2234039825d107e21243a5822111510976010825d07dd2126010886b0bda210a41fc021114a174c453432380e61d2c191482d80ea01bc039807100f6377c6df83f10296224a3ebc6eb0fad0bce1898315061e223417988608deb1bd44198517087e20b23e9c7d30a46149428f88c3101b110c46c47d3905e148428d882d088620d23d2c5170a2622cc22188b88deb147c28c86f50886238a380c02100e623d47a0874b11e2174c47943918a6a0e447064681917a17dc42b466b804223ac2f9884c8ccf233c2f9884a8c07180c46385131189180e28b851d11c517e601088430bda1784435887910d9173e26a8cc686470c8c01042bb85761c0454543ef914a17b4423433d9c0e235c28b88c286770bbc01042f3804209742fe82ef85de213c2f988fc85df173c010c9150042009417783b9077e0bec6a942ef8042009435582f3076e134c17742f389c21aac177c2fb0d810bae3ef869d0f490ade36785270dc5089e31f866a844b192c74942078d121a4c2e2405b805e17e402d83ef0e250156316862511fe3d0448640238c622032010c05500460084100c2bf05de0b22010c2fb015a029c05788df0402008410386bd0d5a0462103c0af014e1b9415b8ebf10b90806179812c8287084c10d82191c4d0196765812c804704b43ab8897107e21640a1890d00aa086410d8213015e008c03281ff04023b2c2fe80af014e01cc1578873044238ba100c0af004607fc42c8143121a015410d88ff0d3617bc2f48627117e244422488f7028e3b2c45641478a3e0c3c36581b90675050e0398f4111fe175c2f489050e962442032c83f1c56050c03280731c49050e03a8e2c80cb180c02a820100de01c40328dd11b7a32e4181814b1baa23b419e8247115a23742918f1e80cb0d5c2188227044a01340328071016e00bc7018143028e3c4a100c04d00ea01bc032807300e2392c6e98e051c9238ec05b802f0286051c2188357044a089c7894055815e01cc01180551e8204b41758201040e1f4c4868905112e17f443982210cce1a02103c2eb025a015410386af1d061abc424872d0dbe3b72396c6470e59212605384568fa324c444c472d96fa0e2470646c3911e088447446818d0216cc2d88e3c8d03396c2db8e3e85d704b402a80af014e32fc175868110f20152175c6c30e5a17f47a080730fa6243442c889710e608846d3828f115a0bac6d4472d9e8202bc33146c39e8202bc3318edb1a211a062fe82b2840f2554488410f8bfa21d202ac055021e24540538019040e1b9403184e1045b0bec3614207815e02b405388df045a1a04103422d8d56081e7aa8908821f015408e89f080ab0154116810f11f624143e989030bd2214a087c0551202175c2e888590d5e1f444894055845a043c39680af0046081c056807300e236746c8832d00aa368a396c5b712111a06057872c899f05ac0de422d922a04b435580af00ea01cc17786bd0dba1b94340888916f50786438890b04422252087c22d122a01c46c980731b5601d46d981e1015e02b435582fb0d7a1b7436f86e70dca19ac340810f1b6e36d413a8f4e845b24247a9822d1eaa22042eb85d5015a008442484cf05ea0462440c22d015e008c42782011b4a07dc17788809eab3d542eb85d110ad3d5647e85dd109d3d4e47f85d710b13d462358222845b01c46c980731b5601d46d981e1015e02b411686bd0dba1b7c37386e50d02043c13a8db7048636d47a7c60911d108b60578023045a1abc33382071b6e16cc6d24f4d8d120b227a5c6470b450e8632283a09e931b1c314852506393d1e014846d0e9a24741264f4592e6146c4c64f438a3e146c4b64f4180e601d430d4f3f818e023a79ec6c70c4a1f22273c63504a6139c1fc4f3b9e2a1eca79bc3af03f5020e0418ea484cf) (q (ReplayFast.packedGroup 6 0x39122b0c2c90d121afa16cc76505b1153e31d86d48a831b2c15e87f68a7f1cb43488eee8a6b134c4a1450b894e1d7a27ccd7f0a5a14cc66642f18b0a1a9417844db87123c72263c4c712560c2c49444c786220c3449e4481862a0c3c537416382ba058c0d4824c88ff214423f836f13e911fe4f78850874f1b2c767409b89761ecc2858f150e820e9c050809b0379106621b855f09260e9c79d84ba882f1e5438583a701360162204c319168d086610c859f00ba2cac1bd43fd8866157c2a143f587a23a64782866287e7035439541b78866202a0dac7610f4905be1878775196d031606d815e80f30314005c047011d001e003800b09b6131c617400b800e14d400584db17b9002e00580070a5214bc28884a500f2136c6928c4680f3136c62d400b800e136c6404007800e11fc26c8ba50be217ac2ef8c7f18d2344463a4007800e14d400586e108fe13645bc85eb00f22f2a005c52907e213646f68b8c800f14bc29485350ed6002c0b78629170a144425280071722131460f86a10f9214bc1878b32800f14a43b5800b094a13645c684c7000e2e2a0b9c9ff0bda2e6a0b7c4d916f1002e0058535090205bc2f58bca82df14d446987a680f3177c2d1858b17a5002e2948b850902129403c800b0bd630dc29488ef0f4d01e6314852f11f2144403c841706e21e9c62740798d321e8c1fe880306020c4c5af8ed31a75002e2948b8508fe144437084a50bee002c2f585830b462912005c5f70bbe17c4314869900f210643d083fd07ea1f3c180854f0aea159c18a830f0ac209c403581b5036e002a03cc62900ce01ec03c816f0ffa0c043c281b502d6102427c854f0a7e09c432b83f310b61c9a0b7c06702e60c3c0b7856709f21f2c2a0853f0fc2153c2ba82710017195c3f483f31ed61c9c0058fc68ed7267c297853512ce14a44c283f1131e1444252876b098e25ea3d3c6e10fa61e9c16745db8dd61ed22e8c82f0ba2176c4fa482f93ee179c51e454d8a9a056211dc02b046a08ec1428ca8905b1b2c18787c89057190c3758e868c2f18e43a1874b1d76185a3dac6cd0f691abe27086af0d8120a632d80b2904f3d3436048258b760b3a411c85f0b4d20862c58d3485db0bb438b481d87662c2a40ac41f0f99203e03a8814901b1b741a4480985520d22402c6450c9611523fac0d308b11fb6263877a8fa70e141ca84851b0d03ce16180f3059d0e1e1c38f088fa30e2c245869116711e9632485a88f0712ac3afc45d06ea148423b474d8622341a3a4cd5b189d1cb620186f88e43042c167471f9e8a148c28f8bf88e3b2e245ef8bf889ef1b2434e84f68e030a2c38e468181821a0237ac41d08a91b0e0f2825e8d0309ac7ad460387be180a335c63f04c1199e0ca881c8cc702f402c461184e23792301c721019a37222ffc67308b1151e1858f0a847b07ac11e4215817e08521acc4931d52151c1ac87988bf316c41e68f3103f515f60d78c9c823306ac08c43ad86aa0eb22b2c16702b915160c982690a0d10a620e8d2287df15bc2ab43918c6a18cc54543318662202219ecb69167a0c64578433b95d62d8c18c8b36865329ec530831914e10c8e7408aea85e726cc2f08aac82b314b40ac42ef86a61d7a15fc80518c1097605b857c84a3107c67a42138626147c3c1420d8cb23b820a1c143042608346cc41439c5208646d0410f819210a422940af821e050c057810f0286365a123c59f16fd072e5698b2106322d420a2cb2715b60c645ab410f842e08641068d9e815f08446ca40ad808a018a032c5a5072d008644c8065021e00840e58145057e3d0405686c9061a02bc45488a7108e18ac68885f706da091c44d82ef04a211241c5845f04ba24fa057c0a7015e0194087823f055e00840e58145057e3d04056885d0bee0a3c487807500e6088472b83f110f222ec21f88ca821f043c0a242ef914e226c70d889e857f00842f0885c857706e465b42b588c6343a12ec113107d0946446869910ee0af42ff8304848f139403780710a2a144c3d286f5048e10fc07e8603039a0612123c80d0679078634c8e948397008417780ad00423d040f085fd04a210441238821107a1a6407d875703960ad2123c0ad0d9200847a085fd1052094428b869904ba0c6c1fa82470be602bc0538845056600842f982bb0442210a15dc0ad07e201d403986110cda395a12ec0210be617f417980fb0396211c185882c84a3097446782bb19d6094215dc6810041097612e80210be217643238f1d10de0e2445d425d8cce0082128c021128e215c2f0890283c30e4408183ef03c1091e7a08021121617cc39640ad815a091c33580ad048e21340568247004217b42fb85e111ca22dc70d88e6815b02b42fe814482f303ec38f4145804221742f68900815b029c05780650042198c3a482bb028a0bcc15780ac828b1a6407d8757129a1fd443e860310ce265440788a0815b0194458887510820cec0a287d300ca198c15d874900421a6405780ad00ea01c418f840b06460944293832904da1a54469807b0fa201bc0398ddd1bb20cd469e817884a3223c19d87490fa6008434c831b1f0601bc03983230d8639f4128887c828b198c15d833b0e921f4c010869905fe200c0a28833106220bc3678e81057e20920a2c33b0fa6198c15d874900421a64032831b1f0601bc03985f9028a) (ReplayFast.packedGroup 6 0x246e500852512352466290891891ef279c4ee89df11ee2782328cd2d19a60f5c32849298bc22aa246cc92910ca176446c8a3290cb219451b49298be6178462884b51809208e01085a71046163c07849138bc231e2488ca570bb22792487c6c714a5243648685f30bc2301428d8c508567034c159490d92161764519851b1429242e51b851b1431238618689a690c72f8c2f9886311c1202e49385e11335006e00d880a92131b1c18e8f491a4108be227822e920b03d478d49038716347a480cc530bc228ea47fcc090bc2287247ecbfb095e2f9a47dc97712d5202e01085ab0b4a0e543b045a38a7a314a2c8cb290042387440585a281e3164407848f99af6371247bc6c710911de61bf877891e312d44788bfc91eb174c2f68d5711b312d450a44c7898e2364187831514c523ce2928bae91e3178450948ef955a0c3459e48b1916228c2475c8c111d523b62908bf091d72914474c5e118c523062e985ed149922c62f08c488f2b00ac11a42ab8f2a22c43ca88c113e9058e232852902c6036c136420d8e9619641068e1d0555173e28d85211405123605485568917173c245848d098a14a42a845978d9e119434b45958042171c2e486910b2e16540788cdb07ae122a473c1331e51239650e85ed1805238e6b18bf091c328342578a1091bf007416780470f4523766658aa691b727b42f68b6291b30c4c26348a582e617dc2f58a44831b22940c646798dc21b7c33c45638a26158a46bc8cf0bda179452b42538c6e094a46ac51d0a362eba469c6c718d1233e63685f31489232e7a18523130d23265ff85f31425231e1898f06918b05cc5d546bb8d9e1aea461c6f11d251f8e0f28dee8cbf1bbc46444fb8cbe02ca204c4fb158613ec2048afc89f72c4c18c8ac886130884184446184421f8a184c3f108c2052c18484fa8ac712bc2b148c18bc22e4a45fc14b1d0922f608189f0917702ac75544698a6e1e742448469038522e611085468b7f16fc1dc40c7818e024a45bc1b9191d158e29e85628fcf03ec3f342d983ee0b62459c64b1aed0b6e15e83190d460b6a37dc2bd0df522c62f685d313ed22be0138bac90873e0c4214095812a25f4023848c915b040c24648ab97062ddc5cc446f88de3b5401648a982921a5a453c63d1d8922960828d8c9147192449748a185ee1bbc45741398c8e04e244fc6890f75227631f82d691370b3c34a8cc69133149c2ed47938a521e4a44bc4e502a51b8e31f86e2912b13643adcec70d2a1d6a448c08b0c960982381c4ab0e06148c448430786160c1a449c195037916f671a85bd1c6d22462558b14911f040c4bf488d861a0c3c49945d58baa223463085ef173922362f185d7173117564fe8a430baa292a103c6930d121a3c34a85cb1a8e081a444c229052a0a14779423d850608f2443c1030f21221629b848e9103010c031487f972a319c5d18c7c90fb01c466f48778452384227fc4ff13f632f45cb85f7148113fe27f8ba71dfe295227fccbb197a17a44fe439d873a0e64323886e86d313fc1b44875851e2dca439c4ab184d21c61478297156921b634d869d18010406350810090d711d420c437b88ea00f41bd416f861e05ba433c6cf0d2e11be237886690d30734299818690cf11b40164865896a2862431c4ab096a287a430c2f7068d217652a89b1052627aa42dcb6113d22dc2216c42d0e8d21663658b44909f1fa4700884e8b3718fc2cd823305ad1cce039873290af02a422c48339066252a42ac53d1715214e022839e90a333f4291852112c91c3605880a90356067c3868dea909f00c405e805680d701ac1328f5a909b26f44e384b51371212e32485ab1c2e274a423c6890d26171a422c845179218dc55248458c6a18cc54448438c5e0c6a1c3c4d9070d0b6616c83388ec7052c18343a78d3618b41d346f786321bdc70f4601860e13de3008e1e82df117c0a586cb09ee1d8c2af816e90830c6476b830687130e242a7483f9a26264a41ec231048520ce41989589073147c67d48379906296414b8b74860f0c64183483592ea147c5fd4833863224ea418cc110a363162417cc7f0c4e31b2139cb610c4e2daa137c27304de38ea11ec6890d1e1a5411e40e381c604620f5c6930d121a3c34a81eb19ba3c342e3416382c609b2080c6a315b503c607881010059133e0c884ce9017034438040078a6e001a404c1911d590fd601a83f487ff0ffc7a346af88622d6a32bc4d90cad17fe06985fe85eb0bd435745698c963b12087c569021d1b1606986c48ffb02dc49b47f78d623baa3f6c4931d511fa60b48e9c8f1713143c54079830201e23a1c6390e851f960d28ef48fc31b34341868b0cc2172c3678eb91df600123e9c68b0d06171c36686cf087e1f3479580048f9f1a7467247cb8c7236e23d1c6451bf11036319840c88fb148423e47a18ab635423cac5eb19e51e161ad836509191dd61eb8452899f02e4267476b848a3be23b2c1a70ff50a6e05d829b00f90bbe1e282ee87370d6c1cd475f82061fb2109c1b904251c9e18d8f83060d158e2b18c868caf04041c6848a8ca3162c5858c430b89193e34e87628bbf039432884888b6b0c4c70a45a38dda20220f9cc7b1906193c640403984120774125803903e5094e18a807b0a4a3a2c12945838af616d229ac6e50a6915d613e82b301521f922b3ce3b0606))) (q (q (ReplayFast.packedGroup 6 0x277a24bc2ed0be21344410874d0f76125a3a6c02111b9125e00d85f109a2218c15d85f319d637ec54286910d32125c3c082ff0d8e28d449089e7116e26b224bc2ed1006321c74089ba857717c42688ceb1bf6208400d8a850d220bb434c80210e9a1ac4698881d128e0a240ff80271bfe0d2469686d906da32d4167845b08d603a461f832105fe125c3d7847b163a2fdc4b88b4d05762faa3a6c2ed003616545f185f109a233ac6fd8a850d2224c43e444d18d22006c17682730be617945188a3f119226fc25a88b084e71a4400d884b0d460c14363849504e61f2224ac2a310ca12d42f68bfe85470a8c6254305803631942f68a4e84e7006c42586a30d2217c417686231542236c4648c4b04e612d435883b309a20c14676853b17d109ce00d884b11b6312c464869117c630847408801100e1eb424a87df01d21d343c8827291bb081c1d885ba91b7006c2f68627149d21ce43985d90be6247a46ac46b0a96106a0bbc14102ed234e57084b5159d232e77b89908d23006c2f8895d11a61a4467585e51195234e34885d911a6146c291898891a72fcc28f896e810f25fc04348bf9a62310c40e48b18d463cf2445c625140921ce49185e1132d1136176844d1389212e1768ae90bda27123e9c5ed18d91b0e36185ed146e12bc51147a386ea1c0a3b9c01b14911d366258c8513211b0e62584af18411a4634889710a3e2fda348c51b0a46262a2efc92d0bc221cc60245c58d421a8c56a45958d421a8c56b444d8bc22bb2151c5ed146d07ae06c813e810f2ec42928970803717c404387730035042608182ce810f021c2f8802103d614dc0848d27071a0dfc6c341eb803617c4226843f010e191417681eb054619cc2e287d30bbe237c04786c30b2a25643438ee68bbf1a5434481e9108d07ae226843f0c8a096c0f588df0e99021e2f8801b0bbe23ac348801b0be20bb40108d450582081c3d183b1010e16ea2e2c6b10766171241fc8fd096a35723b9c8eb0bbf00842ef4691803617c401085df0be2112400d85910d211d3604782608d2320fc46d83130ee5164617b85908bbf212c426831781de0b3a182c2070d22172c0f282cf0592239c12f42f392aa0bca078cc1911c5006e2f884490be203c42ef801b13ba2f645e18b41060a0bb43a6831711de17844d9830d13b5006e32080211c620e2c00d8691120a1d82426c69305820b0c4e98b388fa323544768bbe8d3f33d421483e681e317c422480f085e723cc4b640f18d3e17c42ef80f1094a0bca078c0210c8238c470480f10fa1202e60184b5189d1a7e17983050e990bce18285f11016240428f843f10161a7c18a82f28d3f2f64176869f062e24246c589368e9b240425a88fe8e93117c45f446991ea1adc47884688bbf0c1447544699aae22c2182c5f108920bb42f888d3060a3b2429b8749094a10fc08484690152177a234c885111611a23a4c8d3060a14dc2f88e1b05da1d340848d590202213435c88010ede257c5a085f111f21d2446e89a711b627844f587c919122eda472c38d06fe16ea3a6c8d3060a352c2f8430590f217c422483048cfb2d7c28d8b50860b0c143a4851b11c90c164f28304820b0b2416881050b750c1618288790e990c16426867d10f22d044af89e9060a1a8c3e488f991ba0c344f045c58ce6340c2e2484d9bce234a3a6c98f0e9119f64b385f119d619f43a689e3061a268a3a6c3110616269233ec9670be233ac4f4830511b61d343a443058d3223e44cf89b5060a0c3433e884c8e9b239425a874c92cf190c46986ed1a863a4a4b0c96112ea14844b349618a4614945da47738ee620fa4aac5230a422582469c87911a51d460a587508e9b1a8c5a087c91d0220044aa874d0c4e2aca469c83f0be211244e1897b11a617c434c89e913de040c1c3895f11b620e43a449ef92f61dca4f5c1031cb125ee18a831312f617b453a49e985da0cec2f688db13c20c644e449e5889217c24f1c9cb0bda2c0a3b9c2ed11b61d2447281b9096a27843b9898693c3276c2f68b36909b234c17686b711f2267c3158aeb0f9217b442649a5934a17b453449dd887e17c24e1c5f105ee0bb401082c905a2081c1d889bd81fe16ea4dac2ed136a17b455e49a785da261a48dc6c715ed246648d852312312076358881c91973d0c4658bf0934729d42f689a6933f0bb452d85ed1345266e01084630766195c4cac207021a357a4c7c4b511c9261e4e485ed15d5234e3638cef11a523e61768ae70bda270a230c2bd08c117c62f888f88ab319342ac49098d321ae448488009303146c3e449638a5e1d7a452c8a512c6145c4c048a58a4a14645dc45f1914a17c45d485f313fd26164c2830b062229b24c2ca77061a2c1a2f8c8a50be217dc52b497f8a4614844b144778cfe11da4bdc3150626269a4bbc5230a36263a4b5c2bd0611256665785c8914b21e4452495596c631a45538b3704421ffa4a6c7ff16c50d263c887bb01fe251a0e3c6ed038e0d224a3c021040e0ed42dd41c78696071c760493f826204dc1a547a18f422a3428a8a9a925f24bc2f08c0492770c4418589a50be629b2488c9110be617845b2403f927617842ec803f149d24ee49d8c710c522f3a49ecd7d0e5d24ee312862f179924de3638c7492631b1c63f492f942a176450c492d9256176450a84ab144124ae50c84ab1445) (ReplayFast.packedGroup 6 0x4c616b824300ea052208cc2f701960bdc0988ecb05921a24656811903a60bdc1648ecb025a1a4c69f8689195a1a3c34a82ab038e0a1c380884682331bb4594834f0232138c2218675192e1b3c3e680d689b707e406b42499c52374c1248e3a899322041684131899204c209cc4db068d04c609c82f702623b2c3dd87910d260b0407f812d0ac221fc6e185a68ac31a2446682070406050c00d8a50826304e409844db90ae3b7c22c44c985ee032a09cc01b0271046608c84c9068d032e38b82d1008604bc03180ab0152032c196886089931c34668445d971a21545c84341868215d21ccccc317510ace05e81c0854f012c16841398992158426d8bab0ac204e43008c1282730bdc377865f0ac20e642f38d61056604e42c588511826268461782d101d203fc153845c8c0312a461742a79e7e0bdc5868649054e2e3c786825e88bb117431286c70902193a26dc2f702420b42216c5230a2a260a1ccc56119050a9e17b8b0d0c92136c1538b1707320d742168b8f10ed158617b86ef09be1582264c4c91756320c2fa8a588bcf179c63745d185ee227c46644c98dd20bdc26487f5069d13260e98458856707cc26441318dd20bdc75788cd0d120b2c098893f069e09f463f8ba50ba2228c15945d185ee25042fa85d08aeb0d3c2ba834a8a2f145c5a48519129d17f665882c4896312c441644db872617f458682c901fe136a2fcc0fb07251766039806f04bd175676c8da08b9f10fc46243938c960b3c1c9869316dd0e4e2fe82cf104a1a4c1c945178a4a145c4a84595952a12ac54c4559839a1f9a07bc10301ed151660184ab184913762978103039a35aa26bc4d70eb5119e18c8fb28837119c69383951b0d0e3e2908a80870317f458682c907020e3c2dd40f7883617f407b82cf08ce0e542dd44db870616ea268c5bb05910e161c285ba8993198473a44c38bfa19242d286931a6e363a07bc0f7036a1e94349872088ff02dc23f44b586161802155c2ab0ba9125e05b876a86930d2469543ff8a560ffa171c69910d9038e17180e28433013479640338066086224ac4390bf111fe01d86fe88b70664771444d882211fa178c69b05e10ff60ca83fc889703042a24359886e0d6200bc06d002d106e2fe87a6836b17f40da438b91f612d425789688693130c6c443058c8a1f5a16dc2df02c50aee1af804b073d03ce601851b189d021e6188aaf17e9006e04380f300360bdc451403f8422398a00dc0f3007e006c15d82db062a379c43942bb85da17c404388210e9a1eec079c087007e006c2f882bb0c9200846fd89110b560c4c1c780f310e50b6e26e85d90be626aa15dc03f003626142f9893b11c2272a151c4c90835021e22d865080c301844a2831316050186185830f12a500fe176803f0bb217cc03089c105da018448d85f10576006c01f85d90be60a8c0438ceb117e26e44db884913750aee26882a280c30184151c45b007d03f626488d480c301842f880fd071634b2139c5cf14221474500406185da17c407e88210e9a01846a282ba81fb17c423d803f0be6006c2f885d9010e018452386c70d46136a043c625148e33ac44540618be211ec01f85f30bb2006c2f882ed00c2021c52640f39c2e03cc4e981b4810f14cc0e680fb030e125c3f54061807e17cc2ec8061149900fe00d803f10960bb400d8595007e17c422680871206234c5708ceb159614742ac40878b2a134415d403f807e09cc2ca801b0be20c14363882f05461a8c1a480fd1d920e1c0438cd905b50d2615184951302112a01fc2730d4617c4176803f112a0d24410874d1a890d262ca801b06921b1c26dc90d11b21f22139c6a30b2a006c2f8869909b619bc139810313d60e1c61f88a519920c7440082ed0d721b0c3af86db133519be3b984db8b2a134415d8699007e0d24363801b10e6165426d851f063a200435188d90d7116562ca89630b2a006c2f882ed0d6e19ec3378c5f07661a461038d448cdf006c2ca85f1092e19ba33dc061003619be4898a568b2b1654328c01b0fa6295a2cac2ed00362be42ca85df81f607342998d6a8b2b006c34c803f09a201842ef8873125e0d2435c85230d8e3ed22acc01b007e37ec49887c9003624c42f882ed0d3219ec351859515e6297455f85591a61137649489ae89b728dc2f08c5089a317c423dc38b10450d2600d8a4f0bc231c201fc01b0be20d2426d803e869333ac6fd8a8485b7281c2f68bc6810f288c2f68c2080c3006c2f882ed0d320aec1a48dfb19d62a140308497010e17cc4878919064213a447b82db1372285c4d48c89139d0b6e34c83210e0a1f3c4dd82db13a1021e17685f100360aec1a4849700c237ec6758af91262021c542869906421f24274847a892f1ac4328447b88f612ac6058acf169a2a446448b1c88f72b5c6168b53152e322459143498692116e2f985e514890d2617685f100360aec03083491196148c225cbff0bda2862030c4dd00420bdc0eb88a10cbe09f403081190222112a030c0610e9a1eea08cc1eb02310d2600d82bb0be224c442586b70d32216c1a483210e0a31b42f682db13ad0d2621e8cc88577006c2f882ed0d32008434884d11bf633ac5428821057617cc3a684970d6234c440e864d051207fc0138dff069234b436c836d196a0b3c22d80e9121e0bfc18e87af0fe211ec33789a90526)) (q (ReplayFast.packedGroup 6 0xdd43658b1a818f1ad406382cf0216052409987bb1682131c200801b10a20afc52c4133859e1ad4063810b029203fc17f846d05921ad436782bb026e04cc51582aa82931eec35a80c7059e0c94669801b1bc205bc6fe80ff0b11042e367810b0b2e05240b1416f856219841af81f31cc9031e3dd810905e2031c16780e90d6a317c0b780ff05b50bfe36688a885e3031c16780e90d6a040c18087bb02df1544192801b156237840898d6f02dd031e3dd80c7059e2cbc35a810918be03fc16d801b08020bfc17842db8d9a05241b540c78f760b3c35a84c702060c0400d84f50a160d2c558836f072219046fe84610d3a35d410182db0892031a180c6cd06010bfe3cd836f06120bfa1b5c69708e222bc1b582a486bf12a442e43018c7616341af42bf92be0b8c18083fb057e175c55545898ec2219a2a4c313107112a64388b7110e212a2077c0ef01fe00b228ec51d0a3629fa2a0c30b108112a61488a78861f208446e43098612175c57743098b0e1a7425481c3061e162415e85410a922d9c3b883088b13175c59d4541857a1a742c485410a921d9c3de8e1f16b21d244ab430f963225945e88b4b061e2eea27ac01b17ae214469981c307221e6c34e85bb09ea177464144f583862f4427a8c768b77006c5288a4b138e1bec4ec45a79cfe080a29fcc23180113de10e87fe89eb2d9c421830887230e445a744b591ca3b9a254c4a915b21a9457744a98d4e1aa461444a39e820e142a743f18c7637fc10142ff80362bd45b682ff13390e461c88972857f07c429f85d7057d0dbe0e989b1145a249428c8a2d14a2249451289c713b225ac50442ff89462cfa16dc2a1130625944bc8949133224e44ce8d6707e21a9417f40c788c20a3c1c880c706de0af42518c8909ee0b6a1b7cac7159a2b6456e8af506de12a43a844a398820c3c63940c796762b045968b19167e07dc1f8807b1c86031c6eb44619362297c5558a6f12660c3c54e4447931a25cc253897887232fb45688c0714362c7c187c14b09690bfe2c4846085af0e44544862f1569070e16b8957061e2c22044c2cf0c7a14e434a86890d260b0c14288890112100c0e142f185e22d3a0b7c16f05ae111c584416f85421c7c17f832102de0c7a223c71f09ea255a1afc35f0b5105be3d7844709d2169c2f385bb02de128c2e145e792e625e43ef898c82df16ec2e1816f02960c1c57145c3982a1f7c61945bb97ca2fb41728bf88b4f2c7c59287df166116665ee852513410b4616888aa8b171a6c2e142db85b62cea184cb3b133230ec3b18aee85b726646148c3b17a20c24555416385b60dac0b142f185422b445f68be5180e300458f858b1ace0af427482f08b172b446068a9319122c7a29fc3f91022161463945178d9620e2285c2ad14f2255c5628b4b16aa2c2428b8b5912d62db227acb59169e128e0b78b5c85af0c4c185894884870b5c1218599080d0e4631b863117b50d7e1af8c9a869f0e441a7448196ae12ac5a8447d92ee20d222fc4f51a32117c5f0442d860e10b473e44518cb2164c67b442d843a050429f4401803631ba1a7cbcb0c6e2a9a156c2ad14f20ab41a743ff86160c74190877f09d233e21d3c833039605143818de086830e9c1a043b580362ae400d8c81168a2dd46448afa872b06b46684385872a0e121d3c30d06222c221a0ca6f061629e2153c6cf162108ee153834118d508be2cc823b045d0dce5998b5f06322b921a7c31312650d06316863317b50b46168834118010d2e2168bed0a3225ca1a3cc5b185e2f742858c12838f18f437c81c704510d061b7837317910b461b8837317650b2e36f86be855b0c541888956854f18bc3168bc8850b16ec11d8284854b18e43e5822885431b243658b2c850b1a4c11785ba846b30bc62d8c13094e08d2130cfcb186d08d66408bdd182611f4637422f88021be20f4c557053d04e63658b3682330464318862f0c5a2a0a08cc119154618dc5e341198c6618d4543411398b6311c29e8c2e819724d455b8aa7074e29c203cc2f70196379c17b80790d1e0b2203cc0790226046203cc13905ee197c09c81d700f204b415281390dde0bdc117834a80f304e437782f705a20b241538e8903d20d3c03c82610c7e08d20f4c2a7054207a40d58284854f0bdc09c865f05ee04e4377834103d3228409cc2f7001a04647618ecb0271074e4468481129104e617b82d105ee04e40e986ed02360d3a0e9c13903d20ab409681d30c860bdc1648693054e16a415541e985ee0ab408c83b50d620b2434a869303d217fc60e41398fea0bdc6738138855b074c17b8119068e1bb43218ec505960d3c74f82ac85970bdc1a386ed03a6190c76282a902320b4416486950d120b2c3868554868f04b40e982f702320b4416486950d12046c07f82cb0b760ffc3fa8ccd068d074e0e984508597048425142ad82360b2c34a86891f610a9e1538dc283a7074c156845283a71bb417b834f03a6114a13dc2cf0d2637d20f4c27b03d1158618a807b1b8d0ad636685930569106e3d3841a865b121c37085a8850f05cc4fe41199bce0462142cecb0659096629b8539072d04664438118847b19643a187e30e9508d6406834f00f208f412c420d841a16cc2db8e72841b39242d88e50823308d408c87bb0ba2334c344820d055508d608c85d119a613fa0e3c2850469) (ReplayFast.packedGroup 6 0x59411f8203186a100c079858d0c3607b40e34203986a2f0c201823d0e86080c2eb8234847b07fc41881bf178607bc0b286d30cfa0a4c108c3190e0e10b20e7c6e5120d06fe0e781be8407314c28d8c0883ff2ccc28d8b2083eb302c28d8c5482cb05940f7cde708f905960b2820308fa07bc5e085f903ea300428d8c4c83eb07bc23e8bc10c9617e438e86cf11860a342f785ce83df11f40f781f509861f420fac1ef0bda09ca0f7c2ed08fa17e404480f282cb059410141cf8eae11f20b2c1651786096c23e41bf95a6146c57241658dca059423e851107421a3c3ee416588fa1e8435d823c82ab353478f414f88860b4206bc49307861fb43cc834d097d0296281840680571d847a5401389ca1542002c4f108b5000e00f8cf10026001400f802900560fa46f48003078a073a002c2c30009004e00f8cf10056004c5d4868b0d061b3405287e103de171c66140a59f6e07fc0df82890cda07ba009c01f19e2003400f8cf100560b140aa8013139a07d41604013803e33c401582c502aa1b3c34586830d9a08447bb801301ae02940a781651d72000c20483030b9616dc154876d044229f2108c01f19e206fc10889fe858b1b5c36c8fb71c1607fa0fac68b0d0607d410887f70b96136c0df42c380f20c92160cabb139a07dc58742bf89a60ada15dc6e7183508263558cac840f0e2c22341dd8c82334c6c141d19672163c2c682de809f014403684311eb500e60ee80390412013a09bc3111a11041e1d8820681eb119408381d1005a04dc1ec80f50915052630b86b3029109861308c24856f1ab436042b5893e1faa155c6e71d110a9672484371c9d0a8e3248d04853f303428d8c56851b28e428d8a1a850b0a14508851514510a162898a0e84b722cc448827919c1041e083838d1e3505be0b788a6847b14741c78a8e846b37c451d4203953e146c54a41d38d9a074a0f9c6cd0dc507463bc8dc0811304cc04481d10a72006c36686771121078615581798b2608f2044c133003614e4366817901f602220e8c13303c215640e841e183a204cc0f08ec909b907860e88133039a006c3a98ca5050a35120e8c1d1003618f436681330d6e230a09bc52d02b604da0e8cde70267167446b86b7015e006c2ce88c10b2610fc099416f880614ac17c846b11a21ddc0d4863d0ce220f47fc41638f7626f43c840af8196058c5e5806185da058c065806102de042c057869916c6264c1018c4e80c3042c065816300c105be00d82ed019623ac46b8593089208f2057c2ed0c5e001c0f980af02c6032c4c98b3715d6309462781b9095e0742057c16300361b3431180cb166e29145758c6d0bc21f5c631854509ee1d2a003c01b03e605bc17681630196078400380af12c634320f0c0cb02c60bcc00380af8216032c0b1863f00c20cec09c81e1051a19ac12d873103ca02bc52240078d6e0084003416f846a22f411a86b7019623ac2c9816f026508d617682350c6e1b440f981630216032c14f833b064a264c151878110062bac4058e8085470ce419b81b9051a28c4335821704361cc46cd429f82c6032c553423585da18bc35b8163019631b414f814904690a7e235854b053e164c1518132853f317c11ac4490555080e19d8517166d07ce08580cb16c6058e176816283a7164c16241638bda17942f5801b0196295c47589ff08a205244f58162826f04dc237403387a600ca085c10b019623ac00d88d702e7196470e410b9d96042a0b7c3b3040e0ad209bc07100ea09d2085c12d0d6e1e4407d800682031eb40804109828a10241d2833c820311dc18e40ff8a4a3402011c6eb056d001e00380cb0046040407f801a820301e452288eb003617942288a568047006c01180ff91d617dc2f685f302e61144636402380361a644d989ed148a249c50589c913b6149418c86cb004623ac2f58a5708a205ca063c527053d001e080885903a6031c16182c10d261a544d08bdd1572166403d800718de04dc34d810b18260dd40b78791021203a478b80ff068e08d46e78de9081e0a944418c8282df0c946f08dcd12fa38e2085cc6f0d362f7455c8637134221640e98887020637845ba8e131072316a003c10117ba2ae431b8599185e074c06382c10d26001c609869d021621643c8810901d20bac62d410b93422f7455c807b0c6e29642cc8afb10b20c946f08b750b6a320c32088790b52080c63d897d03ee3752003c0c70d261a542518385065a001c456410985ee01e422486ef02110406065810b069e04044b081630bda151459b882d1325058e50e8a45124e282c3d18a26826708f427f410b8196031c34a81031c26042c4628101069e342c2fb8927144e12c44ed410b8d2a12d2084c1d70ae9032e669801a818f0c5c06382cf0212032c3dd810b1e2e0c946f089a117ba2ae409b807b1b99042e6f0832510b221440e9887919a60ac41af82d71a9a0c8427483b48197042416780e9018e1eec07f801b1962334c00d84c7020225841a780cb0cb21d2c3a181e51bde112441f8162819725844f086cb069e131c080869901960c74085877f0265058e35c87c910021eb40b140cb8d321ae440087ad01960c740b1c6cb0cfe11e459041498cb21d2c3a181e51d761722065c6d301960c54186894a826f31bc6b48ab8826712042ca85450bca2e1c495410b867605140e583a70f9e)))) (q (q (ReplayFast.packedGroup 6 0x2a09ac70b066607ac6e9800f023a05ac0628e471b4200d47258355078204d4005841106f238a209ac11d02d6129406283e703d6374c6d08e4702ce060471083f5026a393a0f5c11d02d603146d08e471c960d541e080b708262cd40eec59f1c5106fe13180b280bb36840a1805c82d7012c081800f02d610741ae845703ba0e7a0b5c0c5023638841eb8e4907c636841f08e4d0782392c0b581a503d6059c0bf81bf1ba6393c62e80a883d706947938dd30152124424985571c9d05ae7258103018a046c71083d71c920f8c6d083e11c9a0f0470281eb1e4e374c054816b0922124c1038e4f05ea0e520f5c00f018a008408d8e211c0a06441eb8e491c9610c41f18da1017a0f8472683c102ce06fc72781ad0166098c62e8000837f124c0df8e98826b127c2ab40d78de63fd2062c1210206031425b8e4c818b031406b81ee818b393c06280d792861b940078458818b1adc72680c51c8e046c710855f026a035c0fe83bd1c9104d60628e47001e157c06b8e4903f2392c1aa843305c2368401a83d1017a016422e870909ca13b41fb841108a50316007804b02ba392409a81eb1c9a07d47278493018907d609a81ef835a155a0f5c10303de108c007813509c634a46a78458826b003c0f5813508a612440ae8e491b42109c6e9841d1c960f3405441eb892205747248e4d03d636840f78427083a374c05a8e4a83df003c22941eb8096003c03141bf9e463a920d9c3990cc23942062cb8b079603120aec02100960d6c268412f823a368206fc11b1c4103761ef8da081a719a42fd80211c92003c059882904c6394410684391e6d034679d84bc818b018c6d040b5879602a604187fc814f04bc710406b9012381202fc16b09ca0314702400f81a603347208da1001e0854714400f819a36840688e210192374c0698e410e121c2c7b7806b07820f5472681bf1be6003c02f80a709063a8c1ad804b0739017e1e08da1009a019c1e382a50906112c7228e290102017c208816702d63af440b8e04801f368400783cd1c91003e1ea8e4d001e029e1e98e4680d703240688e2100d606540c981911c9e391470284f90e5d01ae3858f6f01a238840648dd301a6390403581b31be501ae0f7870b1ede029c72880cd0192374c0688e2101a6390405a80dd0152037c208815d0e163dbc3798da1009a0f9c34f8e9b0c2a38ec0358497054a05ac2818e0482bb034c0668d7901a639040648dd3019a36843858f6f01ba037c05481ef0de601340688e21016a07ac0ae8e3b00d6125c152816702d6327c702415d8822029c72886150f9a10a411b87b71c8e11343248d82815307bc06680d3015207e415b8d7913fa032c14340a986c61c2c7b780a71ca203346d080d11c4203246e980d31c8202a42208e5d1c76125c0b3816b1c0a07ac0ae40dd8e163dbc0648dd301a6390472581ff1c9203741eb8e470826037e0408e2881bb392c0ff8e49014e394469481f50052037406f85be83ff07bc72687091e2a029c72880cd1b4201340648dd300ce034471080d31c8202a42188ea50752112c24884930b5a39147278607089e155a0face4b03de1c3c19f870b1ede03346d080d11c4203246e980d31c8202a410d81f50ab6113c2678cd705662ea470281670526057c39d8725195e391a0face4d014e394406881f51c9a38844f9849f0abe393a0fac3bd1716170436089f3095e27f20f7c0d11c42034c72080c91ba606fc0908df283db1f1470241bf8e163dbc0d9cc911c51036e0ca81931c9e391424d857c814f03346d080c91ba600bc05a81bf01b60f1c02c80db1c9210e40d98e4f01a6390413580cd1b4201340648dd300ce034471080b50e12029c28381911c09036e06d8e4d0366393c2b58499091906ce0688e21032a03246e980cd087602d40698e4104d607b206dc0b501a603340648dd301a238840df8e471b4200bc1e880db0cc5029e3858f6f0e1206fc72380d31c8203346d0804d0192374c017806701a2388405a80a7089639140708ca10826392c28187e4814f02a405580a7087210d47248e4b14ce140c2228eb281b71c44799870b1ede1bcc720826b1b4201346bc8e291922020402f824b1be6104c0b3816b0532392c70281b301b629ac64f843b1c9d06fe0698e4104d603346d0804d0192374c017806701a2388405a81bf1c9210e40f78e4d0796198c384870b0e22141c7b78f331c52017c12581b31af20a620f7c1bf1c9210e40698e4104d603340648dd3016a07bc0fa81ed80ce368401781ec83eb034471081951c9e15ac24641ef81a238840f781950936393a0f7c1bf1c9210e40698e4104d603346d080c91ba600bc03380b5043203340698d78837f034c720826b019a36840648dd3005e019c0688e21016a06fc0078e4f087606540f641bf995e0f5c39181be83db35e410c41bf819a36840688e211c9a12440698e4104d601340648dd300ce02d4727855f08760654306815702ce05ac272816599d23812079cdff1a5d021e0f681ff02ca021c11081ef037e151c14780f303ea242a079c0f300360a320facbc30c8605940ff81bf010e08842a3828f08fa3b94142408783de03cc00d8bc308fa021c0fa829f0c863b920f7c1ff037e19a40b2823f01e60b4c0f7801b064a07b414983190a8e088414f82b104070bec72f41ed83de19f2079cbc30c7a) (q (ReplayFast.packedGroup 6 0x38a47208d790a01038e00784210e8e01d41ae810481c30f8424e80c5883a014c2c18e2080ff0f043d881f90016003c20e86f508a621e420a839680bf002c6f9816d01aa1c24385809f1ede054c0058df302da003c0cb8e450342033c06240539c92003c694805300fe36841f28e8f08aa114c727805f1ba601040488ca70e6101fe0298e49017a0384384870f1e2a0cfc03f81670e5d01fe00780e31c8e039c22b82ef1ca219cc06d80d91c823ce4033807e81cf156c2b581bd032a393a071c00f06ba0f8405284531c9e156c44940e1817a002c6f980311c920f3402c40539c9206c40058df31c0a03540b4819100a6368401880bd01c21d0439f86f31e3201640a980bb078d03860d88e4900a6368405e800b1be600c4702819102d212941f4800f037a156c22983c107c201644048e470e121bcc6fb8f1501ba19740d682a480a73814005800f07ca3a3c2298e4f0ae6014c6e98041030e023a063c00b1be605a406a8e4d018e182c6d080451c8d037e6468dd281bb003c79c800b1be61cd40a680dd1c82275413e856681bb002c6f980d503221cd40a984e5001e3ce406c8e510182019c0de8e450506037472680df1c920d8c1ee8eb90ff2164c1dc40df832201a402884390d0103762ad8e9b1c8e002c6f980d50c16157c3948e4f1e2a154c75884911c9210e458240d984fe0a2c72080671c8901161ae804507c63252063c00b1be602f474c83f31c9e391c7508e9b1c9213941e588088177139474d406781820b5202fc55b00ea002c6f9800f006e017c710857b033a21f41318067012e066c7228283019e038471d8e41048a02ec2b2807c817738ec72687190e2a3d5c7bc87ed1c8e10a42fd80a1848238a2033ce4d00ce01d4005800f014202dc05d8da11c8215744ea83591c8e0d7474d8429083a1e7473d88528143124c21b80511eb6055c7ab84e50fda3a6c723405f80ce10dc028800b1be6003c0ca80b902e2183413181a51e71014e0058df3006e019c21b80510ab603540cc816d009639342bd8e210172133c30e860d0e7e08fc1318f1902a60534272821f080e1e5471d404b801637cc06a84370926116c2728e9b1c8e011e3f68d390c1500be3e380c7077e1a1c2e3402b892604ac726400b8016012c72381211c9a04746d083d1006a017c710400b808e39240258e4702423934029855b0e1e0d34005802b076e124408e8da107a212fc0178053008e39241db84cb015e110c06584fe8057002c02981210096007c01280d91d6e0284221802b09fd028609080531d6e012c723802f008e39241b287d506ce003c22a8b39015e053a005c00f005e014c21e800b1ba61c3c19f855b0236388426780818e5e381202fc02f00a6003c69487fd1ba615fc68d8e89001500d601a8662808f012c0178053001e34a402f80811ba6011c68d80d9088606d4155843d09fd020602f8053087a012c03b84430a6204847268e47078604740408da11c9610bc05b84310c7a1cdc2d681b280bf0484726804b1c8e0f0c017800f0016374c0508e4b082604746d0847f0ffa02d4384849309da046c72786af1c4206b402f40a1801e00bc0058dd301030484726804b1c8e0f0c017811d1b421ff43848f150fda393c74b808080ff069c722404b8242393401780530ab605747248f271ba6012c725807f023a36843fe80b50e1e124c19f8e4f0ade06b471084cf03d901fe0ae8e49024239341e580a68097057472481211c9a3b6c6d083cb1db636841ae841d085200bc7938dd302ba392402587fd0e1e0cfc1a6807f08e6334c1cf407f8242393401780530ab612ec24980d90236393c64f8e05099e388201dcf271ba500be01d8e47005e374c0c08e2102fe38140c8805302ce156c08e8da1017a02840de403b805e374c0c08e2102fe38140c8804702ce014c007842700fe00ec053cedb1b4100ee724855b1a5202f40de87410de638a477e8215079639047268257192d00be0538e050236388408e8da10076391c02580530a66003c694802f1c9a120c1f08579192e10941cb887b08a900be03880b702ce156c007802f00fe39241e587fd0e161c3c7b7833f037a3a640c98e4f1c8a1d9432980c59c76125c720407f87ae0e6c6e58454805f00bc05b8d290822109403f856d0e36393c19f8e98814f046c03b80530a66062201dc03b016e02e40538da08143035c3a0403b83d600ec09780819c0a014c2ad83d10ffa1c3c19f84cf01bd00ee06c8167034a05ec71080811c920f0c01d84131c9604746d083f51c9e140c193403b8076016c097408182f6388403880d90076059c029855b1a520204208807f0e360cfc0de81950326393c722849f056a038c17380f91a92181407385fc810305ec71080710076059c029855b001e020403f87150e3613b419f81bd014206540c98e4f1c8a299c3b2868d1c96256c1d640818826392c67a8ebb02ce014c0078a6702f6393c710889907ea037422a405b8ffa02dc37e405381f604d40078053083e002a029c12f00a6050c0b58e47018a0f046e987fd0e163dbc0078e290b3e016c208843f04ba020411f82491ae2390202dc457015e19a402d4135826a07ae0908e4c826b05ac723811d1b4200d406283c100ba07ac6e9800f023a36840b58e471c960d54384870f09da0cfc09a81ad033e06947278e211c0a3a640db81670822) (ReplayFast.packedGroup 6 0x393c01b800b1be6003c00980451b4200c405e80590e163dbc2b584530822109c06f4045802600dc00780ac802700dc00980b9017a17546e940138002392c0168e4908620d5c01b849b1c8e15ac009870b001637cc01e805900ad004e53280011c96003c229841100260fda01bc3e10002392c0168e4908620144036800f1c8e0f946d080bd1fea008438480db0a0e098c0d680b2805b002c00784990ad60f742298459076e0ae42a8852b0f0a073c2714001806e011c6e980451c42002c6f98171005a391c01e800100a610440958da1078e016a02fc04d00af04ac6d04047883e011a025c731194e030a023c0451c420004007805307ba13340fc4045824e000201bc057000100b600080e101f20f840624001801600dc6e980010082011c0168e4708420f6c08e402d8096059c0238363005a38140228e4f0332002c6f980d5006e374c726860b0e52027c0a984e5083e101a025c0371ba60004020800f1931011e01b8dd3000201040078c99008a393c7268e49001637cc0168e0501aa00dc6e98167008e038c7234001808a393c0168e05006e374c72683e9001e34a46d08001017e02f47208e21083e01ac72483cb00be059c0c1804b0cee3cba02fc493001637cc79380af1c8e11d406887ec808b00dc6e9841f001637cc0168e0501aa00dc6e98e4d001e0114723805f012602440618167003e368430583f3080e1ca404b84e50c25017e0058df3008a391c01e802d1c0a035403480371ba63934007823f00be007c020840705be368471484e50bf601341e888091c42203c13182311c76077c115875505d20d4c0358e4880bf0114723800b1be600b470280d5006e374c726800f011e059c3058729013e017c710818300ca1f342728153012e1cac0918da080bf002c6f98e4d005a381406a860b0a1206b402f40658c7e17ec0b383691c0a01d4005800f030e07cc40781a30ae208c471d81511c8a1a341a18131048607a408a8324808b00dc0718dd2805b00dc6e983e9001e34a420f80451c9e019427e802d02ce1cc40478ccf1b42000400f80bf017a0b7c7208e210c7e0d142bb81d8805b01942828d29001e00dc6e980451c9e107c726802d02b206743988f271c4236841fa8e46805b019427e800b0f3a34a400780371ba60114727841f1c9a0fa46f98f39005a1cc40478ccf1e4e3684000801f1c8e02bc05f82df08ea25cc720863f0f3e0e8441d402d80ca34a400780371ba60114727841f1c9a01d41f4817d02b638840ca807705be00b46d080bd000100b62fd82630082030c016823f0462076c2cd8e3b045635cc06c40778abe002c6f9835106ba0d8c7238e4908ea0f0c249809a80cb34a400780371ba60114727841f1c9a002c6f98e8d15fe3aec203817d1c8e39241a88e2108ea0f0c20c4045883e140c0d480a5102a007c048863f0ada155201bc00b00ee011471080371c9e01947028e970e7230e2032c0451c4200dc727800b1be605c472680d5032206b402f85090c16031c723873f1d363c6444b405f8e820372022ce4d00ea002c6f981231b4202dc0228e4907961ff40328e0502da0fcc02f80bb1c8d01960918da11c9a011472483cb0ffa1c3c1a6870b06661c2478a83e90102393c0058df30a063a6c08b8e47092211d41a983ab097a174c1bd404587d2048c0408e4f1b4239340228e050ade30e2022c363016e002c6f9816d07e6041403f8e46806f0fa4040800b1be600dc726800f017206540b8855f0c3e06f420880450e82391c7ab87ed1c920f7c03240819b4202dc000406586c63aec032845480d739340058df3001e107c1288ebb0f3a01ac1eb83df1c8e153c23a8e290286167c509406b883e3aec1b1826700cb114c5a1802280af0f7424e81f880030004725402f801637cc0cf81a500d63882000c53b1c9a002c6f98da10062003c017805708a6115c1e080590e121c3c78a84f3069a019421487751c920a9424980d303f6063c0d5820d0002391430a826e80cb003c22983c108ae39340058df31c8e074423a87ed1c9233d475d879d027e17ec3348075001e0054131865b1ca210ec32a85ad1de2124423484bc80af002c6f980310822107c20e8dd31c8e0f4402d816702da0202017ce4d001637cc6d080310ab600bc208843d083a110c72383d108ea01645d4870b0e1e0ccc1a6837d0bca1302017c55b0a76393403a800b1be63684018800f0286015c384870f1e2a1f041a680651c8e0f4423a87ed097639242488cf51d760d8c77884e50b260bb43f58e05005e213c27d81c91c4101962ad8e4d1b42002c1ae8e9b08521e740978449168601942c68396825f3a6c272853b00ea002c6f98031001e1bd41eb8e49054a124c24a85431ca2066c3108e448107020c02c40e781ce0f0403b82491c52092c7208279047e01e467f40e7825e38a41258e4100ee092400780e704f208fc03c82ae81cf0f8c22480e6825f002c6f980371c5239440978e4100ee053411f824904f204d41f083e307ae050c07385c9041a10fc2dc8cff0216292a09ac2490fea09e411f8d29026a3b6c0a18916829b168405341358472334c12c8676825f092c10b826b0cda0a6a090c60f1c09039e11f8077001e039c6b88248823b0d746498eba8237048c710410580ea002c6f980370ffa016c2088ebb014a139402f8e0481f30f640fc40e79b42))) (q (q (ReplayFast.packedGroup 6 0x1ea2012c0050022391c0008e4b001210cc0ca806d004a374c015802d1b42013406b8f5a805b0094016402b817a1752012c017000a004472380011c960024219819500da002c6f980b90826017c02940178002392c0088e470012002c6f98e4d002e381401284e50fc900960008e4b00da00447238009086606540028e4d006a36840058df308ea157c01787b300560f0401284ba805739340058df30002392c00480111c8e005c702806d0866065400280351b420d540078d2900760ff43e18a6507ee1044209802a8077069429d80011a52124424987eb1c920edc1de83650fde24f4163402f8002392c03680111c8e00242198195000a00d46d08355001e34a427687c107ee0ff42088413004a00ae22984550096374a00bc0d502d213c43058c8b0fd10016004800f000a124400b8da1004a00ac7818e48805700ac004402587be0f9472484931c99005e1318009004a0f040078021002d00960088e4707a60044002849104c6391c004800f005e39241db8025002f005c059402f8132098c0008e4b08660e8c39b85ad0082390410686730cc9005e0008e4b034a3ad401740058132002c6f980111c8e00f40008e4b000a368400b803b008a39241e38082808b12741e98b8a807706c4005813e802f002c6f980111c8e00f40008e4b001210cc1e080590e121c3c78a834d0cba39241ee8e4d0abe1fca002c0011c96004472383550012002c6f9800507820f7c1f28e4910d63932002c00b1be6001406a803b1c0900160208e411c52027404c80111c8e00240ca80011c96002c6f9800f000a38ec137827103be391472880170c4217fc19f807100de156c78881bc800b0104720826300e6001472882771c8a06ac27740058002392c0048433001637cc2ae85ff034a156c702816900090106007826904ca09ac7228e3b1ca201cc310401180223b6c01b8da080770694038800f037d00de1ea83cd1c9a3924009c49d195d00460088e4d0026381403881a500ae00047258009001637cc007804d006202f402c8709037e199a009c0111c9a00240008e4b001637cc278880900ad00460088009032a002c6f9855f014e00c43318f0519ad00460058df302ce05c401d40098002392c7278009086239240088ea11c8d004672780130002392c00484311c9210d472880111c9a002c6f980371b4200c4331870b06661c247bc800f08ea0d541bb841307da0fac6e9880900de38140d487330aba38ec0508e40806f393c0008e4b001210c43018e48802339341e08723079e391a004c0131c9a00241ea8da100223b6c7234011802639341e780098012394401b8e450326004c7268e4f0002392c036800b1be6003c0208da1006202f433180110e161c3c134826f1ede0cfc7208733008e06a46e98e0504aa05a41f980491c8d01060048e51006e3914727800f008a0144020826f035a1cca028c0131c9e0144724849f1c9a002c6f98ea107be0edc7238b0108ea22d2022ce4f017203046e98e4100de06b42ae40419c9e002472880371c8a064c0098e4d0002392c036800b1be6003c7ad8fd71f56141c3c68f6f1e661cf40238dd300de0104022816702d2023c0468e05082208fc0d480b304fe390419a81c1053a156c334806305c20f8c7248e911c8d01160c980011c9601b4283873d1eb61e3430680670ab639042ff83e3008a391a023c193001637cc0b8874500ce06ec11f8e41065e1b12008c04d00b500260088dd3001637cc0b880b90012391c01b8e4504ee19340c98e4f0002392c0368ea11c9201447eb8f6f01ce1d12008c0091c8e393c0078d29008e0f0402484270021011e01b8e4504ee064c0008e4b00da002c6f980471b42013401880bd00b73ba433140478012391c727800f1a52012421383e3002320142b68452801300dc72282770326004c72680011c9601b40058df306da11d401a8da1002200240288e4900b6374c023806508221cc444283df116901960008e4b06aa002c6f9803d06ee1e243c784ed03c60fdc07684e502ce05a40b2405b88261862008c0011c9601b40098e4d006e39140c98277006a36840058df30022011c6e980b90826014e79a8fd6808f0f0476c40118002392c03680131c9a00dc722819304ee00d46d0800b1be611d41b68e4f002202e40608dd31c82010412b80450f123c541778e4907be043c71485ab091e091a022c0011c960d540058df303ba0dea008c0011c9601b40c98277006a36841aa800b1be611d401e8f5b1fae1d3c284878d1ed61cf41bb84110826374c02087310186059c11f80670c16390400888190c2238ea01ac04d07a202f47748034806f004c0d8800b027e002c6f980131c9a00dc72384751c9e0004725800f008a3944051868d1ba601c4209861901aa3812022c00b1be600dc723803d1c9e06bc00787fb1c76004c0d880011c9609c4022865300e201bc70281850662374c40f84130b5d01167208e3b04e2000472586090c9a002c6f98e4d1c8e11d41e7866d008a39241ef8ba90cf2123c3df8b80808b0bbc2d883ae806f029c0098e4d07aa02f40058df30062393c0d7800f0ff6198c3858f6f006e374c0b8824900f900de3858f010e123de40058df3006206bc00787fb1c760004725806f00923c9c346823f02ce3944308801101d500b676c8dd28027393c009802d1c9204ac1e68da08027) (ReplayFast.packedGroup 6 0x1a44057401380b2032c176801f0026032c01b805905da1adc00e80870b8a006c057803b00b2042c01980cb006e046409c8d650f910166065803705da007c00d86b700a60164031801d064620043be805d0e86235a02ec08707d2100c003826108bd016600d80cb05da007c22888d68067032c01b801b006605cc467403380b200cc00d80cb0292235a02cc2ed0196006c00f86cd0d6e0164112843d1a8100ce065801b0066196446b4033819600dc176801b044e18fc00f85930b362274114821d03ca101403586b10b9201742248987006603d4078894d166d017617680cb00d61a1c01b805d0036164c31f8229080a2274118859b044e1adc29682a70de207142a680b3010a0632035c01b0b260bb444e81e50b8d01a601b80cb1489019e3c9800680cb0eec0fc874280c710f42f84061849a001a02cc13300b90146396800680470164045853916ea03ec3ab818b15f605042a08b44802b2dd452c89a1062600542b48403168a008c00486f100a21d0c6178c7b198a0bb457d8de1057a0b62011cb4516ea0c4c3258023106e0844030401596ea268452c869b000e0a8428c80630a62176c641862d002a16d2031c9a1000e2dd40048b4502961504030c2ed15f5017e2958006803f006c35b801e80bb00cc57540318c7603cc018405b86e21124007405983621f9a029c103070d00ce169813316c60b4c09980330bc22912019c2d30266006c0298993015e235c2c982d30e861d2c32c84430806313c01981b90ac630940f28d6c80a70b4c0998c6280630794792401d81e214fa007c031001e007437382fb09be1afc3558b9e803b0bb403c8b4700b2003c3558cad00a600745cd869b13fe2b245d482970c5a3c84589401d80b20074437405380a6021a02cc031173d015e34d8635026d00c62d682ed13fe2b240fb82ed0092003a00ec9ff003a192400786d90dc20e845d485e91735007600e89ff00622e6c00785d704122e7a029c041001d007603c801c806301e437086d9001e347400ec2b100620bb403c800f08120072007c00f118901463cb816e809f29640f88c6e809b32cc09e8cc08097385c13d85a50b1e03ba021c2fb0085011e40d84d080871b94021403d920e1b7443740078066311c1008a2f15be00cc6238047171a0bec5d080068067032c61b86b7008e2e3401e8bef112a00ca023ca2f008e17dc6234047808e1aac6568c450bea28ba023ca2f0bc630f2020c2fb1dd900f60238c47007a2ef402085eb0ba6305c5c68c3d08a2006a024c2fb0009011e62285e9145d001e0038c3c805b139401a80470226040c01640478296139401a8887020622f46f08325005a154470c40458dce137c11640439e9a1af2020c6a10f0612ac3b4403d85da022201bc2ed0266006c46085e5006e00ee32c874b03ca211c6a240378bda295a01ac4631dce1d7c1bf84630cae1b8424285d91b0d00ce45e8132806327fc5d4829114e500be0a58540805b135444d402b8c6e03fa014c69d020100963ab85de8043134c73640038d9a1b3c00182dc803f078427f401d864a080a00cc14b1665001e2d38006802f161c2c54013912a02ba006c6410b4a00343458641192d0036320800d003e006400e80ef10be1692006c00d08921bac00985810a5e110c3208d848027190469f868b0ad900360068d3f0dd61a14655400d8c82004c09d813d001a04a2009c64110f2112400b83b91d46004a00bc125019611245d5801703aa19040108063015a010c166402183ae00841768324804339b473483cb1b5d005e06581d7002b0bb46f0401386ce16a2008c58f0b51003e0658baa8017082c2de400996ea316c0dc89a0800f07dc00040058b4e0006008800500020f5c7234001801239340058df3002e36840008e4b06aa11d40198e28800b005c6d080131c8e0f4c00a8011093a00540098e4700220014710800b1be6003c726878708ea1284010841108a6104415d81cd000e2e0a010c0150016004c6f98e471c9a11d400b810d0222000472580211c9e10cc1aa8da10062001471083770f120f24276871307ee06dc3fe84e51c0a328c6e94021802a127c0084015800a388401080151c9e068c1f740218026391c00b83d31b4100560058df3002e3684018805d0002392c219801500220edc01480131c8e0d540028e210e1213b41fb81b709ca38140ce815f039a117200ac011076e007c0098e470002392c0078d290822104c0158dd2802700447518caf00420d6c0058df3002e368401880051c420004725806d001e067c3918013006e005472782b704c610cc0128e45033600b42ae8e411af202fc10c402d983a164c00d8baa804b008400b80051c42000400786210342033c60e895b1af2164c4fc4017800a046a008c0051c42048c0028e211c92368400883cb024e3932008c00b1be600c400b8167002200047258e4906ae001471080a9082e374c780817d0241005e00880051c4200047258e4906ae002c6f981231b42049c0188e4d016a0f2c6e98ea5082e3c9c3cc83331c8e0d3474884750822018425e4011800a38840cf8e490922002472684931c9e155c72480091c9a124c72780050ade3882004c005024e3882002c009032a0004725800b1be60044723803d000a005c01283c107ca0f746d08e49017a0164379804e805700ac22984550972023a015c42b100a)) (q (ReplayFast.packedGroup 6 0x1a6c04780150066027a001c027002e00ac00f808f00261a6c00a8011004a0bb41928003060a027a015c0270052007c04c8093013a00440158033917a0212015c01f011e004c34d808b1d2900a600f8070802f009c00b801d003e004c34d808d056200ec03680db01d9005e01480270112007c04b809d00260044038806d0076007406d807b006e005c015809b0b0a10342c583f909ce0fa436487d9066a02dc00d8032806f00ec00e806d00f6036c00f807100261a6c1b6805b001200dc129828f00e500de00886c9016e006c04a804d090d00a60138089003e025c04e80130d360044014807100da00ec00e807b01b600dc1b6805b00c600242a488130d921dfc033850d01d2029a01bc013002e00ac0184033881605dc05f402b80f61d0c3a583e9043a1d640154029804e007c04b807100da00ec037801d05260cdc3bf850f01b61582013c0130022014c03040258146007e443801180e6007c2ee809b002217a400980251d960042012c079025a0c3c3dd40238162155a00fc06f003e01cc00880791d9604b4164884d0026008c08381628047175c04d401f85ee0046013806f00b2007c01d80710626004404788c70efe0bb40428fb300e5007e3ab806b00e2017400f8023010e0c2c042802701f621a40a083070ede1dfc19b80370a420094054803280470c94042802700ea004401480fb0022008c26182e280470c2c36580a517aa0d8200fc325010a009c008801f004600a604682b102a9007e0438559004e023402c801d00e6145405688b90a8e026c00f821d0b260142013c06b05da012c014802705c60044042804f013a026402e80d70075013e014802705c6013c0388087002202e4042808f06160d8418d8f83036203ec0c38141060e0172027c325194e156422480028097012c02c40278c8a009a025c69d005200bc043808f0c8a0044176807700e100c604d85d700e500be05786eb016a1732014c071005e02440148531001a1bac171801d00e6013c1478059011e00443da80310106093a014c01d005202040388091010e004402c80730d3a0c7409b877f1f8a037c0044029810e01c401780910022007402c80730d3a0a3c01487430e9602ec10e86c9049e21e4027402980e601c40178091013600a42eb80128053016400e80870c8600441c4804b096e1dfc014836d0da9012e6e5838900e602847e240318a2a021c057882a805f00bc039801d007601b402c869d00e20a3c008808f00d6051c031800d009e094a017c07300da007402c85211b96004c038808f01be015a008c011002a01b2013c07f0095005631986290026334c00f40118062009c2c880110026189c00f80230029009e00880130c6a0072008c031001a01540088623087e01e4176807f0096019401380710076002402e802f00d5019603f86230096037400f40278b1a009a02ac5f91b960362008c6230022007c315807f00960072018c05500dd004602a806f001a0e2427187ab002208bc03282ed00f205e4042803101aa0c9404d8e531cee07dc067807c80233d04311801080ab18bc036862300aa18b40098625003e03bc008c0e10021009e059802681df19a406c40118726004407740e18b1a0a8c11980e081db345c12940eb8b4630aa073c2df017d0376315801c802f007c0408016806b00d402080dd01c7018400940e184be108414a40dd8206010403f841a806b11ec0818035117a04b406e4035808200d406d80e10892131476680410026026c2c28053006a0224231888701c60db477340e387f21f6c2758073003a01c40048fc481c3040c020878b18be01fc06ec4c50ef61b6c3c3838d117a118c1d9899480eb02e406e863300ea004a06ec53900d902e628880b90a6e01ac03880dd0d920164039801d0d3a04dc06fc7570109037628880b90d9214dc26182e30dc21d5c03bc3ff00b901d631b84c3003900de03a8077052e00da06dc04f0039036600e863100dd035e0a580a480c30344039405f803602dc24440278176017c0e380bf00c2009c48e40d5808601ca007c3cd001d034e1e8800e81a317bc00740cf874a003a065c4ad001d031e259800e818b17d400740c389ca1552060c4e502c1001e13a8006817f09b400340bd8446001a05dc403000d02e62968006816f14a400340b58a4e001a059c46b000d02be3678006815b0c2c37b40a98616119a053c51f014d00c601883f0814f0c4c67140a58d961c9a051c2ed0109027605280a30076146404e40a58076148c02c40a380c6147c01d40a180f2002204fc06300e2152401d409d911e001a009c01318dd008e0098022802b004c00a404f8026013a016c0130059002600980088137004c63d40998026070a04bc0130559024e009823a8123004c1a0408f80262162046c01306bd022e00988368113004c42240858026378202ac01300a9020e0098dba8103004c699407f8026245203ec01315b101de0098b4a80eb004c5ed407380262962038c01316e901be0098c8280db004c5ee406b80262d12034c013185d018e0098c5a80bb004c57d40598026304a01dc013134100de0098a088067004c50d40258026303a00fc013190100760098ab88023191c1c18010803711940034013819601a401b88e900b202bc06582ed003e004c299801b01fa1f9408f8d8080370094009c0cb00b20bb400f80130766) (ReplayFast.packedGroup 5 0x305f61c5c001800109c2209a000c00503ce00241618007000a000c00081cf00f2005467084590192002c6f18e5f007238ca004c0030586002c0068daf001239a41de800f1cce034c010400f80160b0c0048ea31cd10026161800b001a003c6d74007800a16b41028007058600441de80088023001c16180050b5a0814000800b0022000c2d685350cc900260058f0e800f000c6a980030b5a001400485b90cca00142d682050002002c00a8013000616b400480171de20bf4002800b0fd60cac7078e6b1cde13c405e80070d0e0b2a00bc00305fa00142d682050002002c1958e7880273b44008c5b31ce100262708002800b00640558015000a11640218002800b000c0058017002a360445d8e2309c22e847368009000a02c40058015004639bc2af8c1f092639a43f580e51de202f2004c2bf000500166c08005016200640058015018639bc00d8017002222ec0608e230012383a002c01b00090026001800b002a004c2698e6d0abe002200dc003015600545d081cf08b1004e00981f701d5004600180111d8602c400a80c300160c947378d810006134c0058e6d002a3b0c45d8e230abe2b92008c0b1002a030c00580111cde006619280178ba2000a005c0030ba2002a008cd1515c9002e1768003002200f40018019002e00440218d55067a006c3ae82b11d4e011c586804906b6002a00dc003002a0dcc02081cb1aaa004400c801b018e005c2d38003000236c410784d302120ef4730401b8006010c1c08ba10562169c6bc4019800601040e580110086355400a8373001a0e046a9801909c20ac40a285a7094e00fc0004019807a000a00bc0111146000c0218d5505620ca400b8dac8023355419d80d1000600445d0833c802f0a4443a4015808a000a009ca270a7a28ea006c00d019a1322008c33b0bae3552006c2fb0005002600c82808007004400180f70006007c008803508f60024009800d003a01c403480730076018c14780cb0425004e008800308f601bc0628072801300441a480038006018c00a803b003e026404e8013004e01b43198011006a01a4071869b011e01ac18d87b905ca02dc00d800909b2121a004c011003e01ac00a803b0006018c01a8069013a004c34d8099004e01b4319808f06361ee4172831f08160024071801702ea03a426c805e802f00a4013806d002618cc00a803b0006018c04e801f01321a6c047806b002200d4034831b0f720b9405b801b01c60dfc1c6800906c2021403f814101ce074c01840158022225407140038006135c008400380d6009c036803b0006005c0158011002a00bc1828cd50059005600f80110026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28105 : (runProg 6 (evenMask 217) (s28105,get4 s28105 0) p28105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h75 h76 h82 h84 h90 h93 h94 h103 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s28105 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5138 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1903,Z5777,Z1903,Z1903⟩,⟨Z2726,Z7306,Z2726,Z2726⟩⟩,⟨⟨Z270,Z4348,Z270,Z270⟩,⟨(R u71 Z1167 71),Z5261,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,(R (R Z5871 u63 63) u127 127),Z2175,Z2175⟩,(R u57 Z2948 57)⟩,⟨⟨(R u76 Z481 76),(R (R Z4692 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1459,(R Z5513 u93 93),Z1459,Z1459⟩,⟨Z2334,Z6308,Z2334,Z2334⟩,Z3333⟩,⟨⟨Z689,Z5033,Z689,Z689⟩,⟨Z1741,Z5668,Z1741,Z1741⟩,⟨Z2503,Z6640,Z2503,Z2503⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4052 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z5160 u84 84),Z1032,Z1032⟩,⟨Z1957,Z5804,Z1957,Z1957⟩,⟨Z2771,(R Z7413 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z315 7),Z4440,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,Z5299,Z1210,Z1210⟩,⟨(R u75 Z2235 75),Z5996,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z4917 u84 84),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R Z1579 u63 63),(R (R (R Z5550 u63 63) u93 93) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2365 62),(R Z6392 u82 82),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3385⟩,⟨⟨(R u71 Z739 71),(R (R Z5056 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1764,Z5702,Z1764,Z1764⟩,⟨Z2585,(R Z6808 u28 28),Z2585,Z2585⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4120 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R Z5180 u84 84),Z1077,Z1077⟩,⟨(R u104 Z2069 104),Z5833,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z2809 126),(R Z7578 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4512 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5429 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2268 u12 12),(R Z6063 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨Z599,(R Z4968 u93 93),Z599,Z599⟩,⟨Z1640,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1640,Z1640⟩,⟨Z2405,Z6468,Z2405,Z2405⟩,Z3471⟩,⟨⟨(R Z783 u12 12),(R Z5097 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨Z2656,(R Z6922 u28 28),Z2656,Z2656⟩,Z3750⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4200 u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5221 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u57 Z2095 57),Z5855,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7690 u28 28),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4596,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u75 Z1375 75),Z5491,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u76 Z2288 76),Z6236,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z649 u93 93),Z5006,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1695 65),Z5640,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6556 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3547⟩,⟨⟨(R u1 Z823 1),(R Z5118 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1855 104),Z5755,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u52 Z2675 52),Z6978,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,(R Z5146 u84 84),Z971,Z971⟩,⟨(R Z1920 u103 103),(R (R Z5782 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2735,Z7334,Z2735,Z2735⟩⟩,⟨⟨Z291,(R (R Z4368 u63 63) u127 127),Z291,Z291⟩,⟨(R u71 Z1174 71),Z5266,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u122 122),Z5902,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u90 Z485 90),(R (R Z4708 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1472,(R Z5519 u93 93),Z1472,Z1472⟩,⟨Z2344,Z6324,Z2344,Z2344⟩,Z3351⟩,⟨⟨(R Z702 u94 94),Z5037,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1750,Z5678,Z1750,Z1750⟩,⟨(R u57 Z2518 57),Z6664,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z5165 u84 84),Z1044,Z1044⟩,⟨(R u104 Z1965 104),Z5809,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 Z2780 62),(R (R Z7491 u28 28) u82 82),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4456,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1223,Z5304,Z1223,Z1223⟩,⟨Z2244,Z6016,Z2244,Z2244⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R Z4923 u93 93),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5561 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2380 126),(R Z6412 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3412⟩,⟨⟨(R u71 Z746 71),(R Z5063 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R (R Z5706 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6819 u28 28),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4144 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z5184 u84 84),Z1082,Z1082⟩,⟨(R u104 Z2073 104),Z5838,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u126 Z2816 126),(R Z7590 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4532,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5453 u63 63) u127 127),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2273,Z6080,Z2273,Z2273⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z606,(R Z4977 u93 93),Z606,Z606⟩,⟨(R Z1654 u94 94),Z5600,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2427 u63 63),Z6492,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3498⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u52 Z1826 52),Z5741,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2662 u116 116),(R Z6936 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4228,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5229 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R (R Z5859 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,(R Z7734 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z440,Z4636,Z440,Z440⟩,⟨Z1389,Z5496,Z1389,Z1389⟩,⟨Z2299,Z6252,Z2299,Z2299⟩,(R u126 Z3303 126)⟩,⟨⟨Z653,Z5012,Z653,Z653⟩,⟨(R u65 Z1703 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2482 104),Z6576,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3575⟩,⟨⟨(R u65 Z853 65),(R Z5124 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5764,Z1871,Z1871⟩,⟨(R u52 Z2679 52),Z7059,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z977 52),(R Z5150 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1924,(R (R Z5787 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2743,(R Z7358 u28 28),Z2743,Z2743⟩⟩,⟨⟨Z296,(R Z4396 u93 93),Z296,Z296⟩,⟨Z1195,Z5274,Z1195,Z1195⟩,⟨Z2189,Z5956,Z2189,Z2189⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 (R u75 Z526 75) 76),Z4724,(R u76 (R u75 Z526 75) 76),(R u76 (R u75 Z526 75) 76)⟩,⟨(R u62 Z1515 62),(R Z5529 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2348,Z6348,Z2348,Z2348⟩,Z3357⟩,⟨⟨(R u7 Z707 7),Z5044,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,(R (R Z5692 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6766,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1053,(R Z5172 u84 84),Z1053,Z1053⟩,⟨(R u7 Z1990 7),Z5819,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2787 62),(R (R Z7502 u28 28) u82 82),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4468 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),Z5308,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2250,Z6040,Z2250,Z2250⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z585 76),Z4934,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1608,(R Z5570 u93 93),Z1608,Z1608⟩,⟨(R u126 Z2388 126),Z6428,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3441⟩,⟨⟨Z758,(R Z5071 u84 84),Z758,Z758⟩,⟨Z1794,Z5714,Z1794,Z1794⟩,⟨(R u52 Z2619 52),(R Z6844 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4171 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1101,(R Z5188 u84 84),Z1101,Z1101⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5844,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z2828,(R Z7596 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4548,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5471,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u76 Z2277 76),Z6112,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u62 Z3192 62)⟩,⟨⟨Z620,Z4983,Z620,Z620⟩,⟨Z1659,(R (R Z5616 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R Z2448 u103 103) u127 127),Z6504,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3517⟩,⟨⟨Z799,(R (R Z5106 u84 84) u93 93),Z799,Z799⟩,⟨Z1833,Z5745,Z1833,Z1833⟩,⟨(R u52 Z2667 52),Z6960,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4244,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z5863,Z2131,Z2131⟩,⟨(R u104 Z2912 104),(R Z7740 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u76 Z470 76),Z4652,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1426 76),(R (R Z5502 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2310,Z6268,Z2310,Z2310⟩,(R Z3315 u127 127)⟩,⟨⟨Z663,Z5018,Z663,Z663⟩,⟨Z1724,Z5650,Z1724,Z1724⟩,⟨Z2490,Z6592,Z2490,Z2490⟩,Z3593⟩,⟨⟨Z877,(R Z5128 u84 84),Z877,Z877⟩,⟨Z1879,Z5768,Z1879,Z1879⟩,⟨(R u52 Z2683 52),Z7073,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z986 52),(R Z5154 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z1948 u40 40),Z5796,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2766,Z7367,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1203,(R (R Z5284 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2220,Z5980,Z2220,Z2220⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z4910 u84 84),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1554,(R Z5540 u93 93),Z1554,Z1554⟩,⟨(R u62 Z2358 62),(R Z6360 u82 82),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3375⟩,⟨⟨(R u7 Z720 7),Z5049,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,Z5696,Z1760,Z1760⟩,⟨(R u121 Z2550 121),(R (R Z6796 u28 28) u82 82),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4104,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1073 u93 93),(R Z5176 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1996 7),Z5828,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2800 126),(R Z7531 u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4488,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R (R Z5312 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2259,Z6049,Z2259,Z2259⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u76 Z589 76),Z4964,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5577 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z6452,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩,⟨⟨Z774,(R Z5092 u84 84),Z774,Z774⟩,⟨(R (R Z1814 u67 67) u103 103),Z5729,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2626,(R Z6891 u28 28),Z2626,Z2626⟩,Z3733⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4184 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u104 (R Z2081 u103 103) 104),(R (R Z5851 u63 63) u127 127),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨Z2852,(R Z7648 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4564,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1363 u28 28),Z5479,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2283 76),Z6136,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 Z3197 126)⟩,⟨⟨Z629,(R (R Z4990 u63 63) u127 127),Z629,Z629⟩,⟨(R u1 Z1674 1),Z5630,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6532,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3531⟩,⟨⟨Z808,(R (R Z5113 u84 84) u93 93),Z808,Z808⟩,⟨Z1846,(R (R Z5749 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u52 Z2671 52),Z6971,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3782⟩⟩,⟨⟨⟨Z262,Z4328,Z262,Z262⟩,⟨(R u71 Z1158 71),Z5245,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2159,(R (R Z5867 u63 63) u127 127),Z2159,Z2159⟩,⟨(R Z2926 u116 116),Z7783,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4672 u63 63) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u90 Z1433 90),(R (R Z5507 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2319,Z6292,Z2319,Z2319⟩,Z3321⟩,⟨⟨Z678,Z5027,Z678,Z678⟩,⟨Z1735,(R (R Z5662 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u104 Z2497 104),Z6616,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3610⟩,⟨⟨Z938,(R Z5134 u84 84),Z938,Z938⟩,⟨Z1894,Z5772,Z1894,Z1894⟩,⟨(R u52 Z2692 52),Z7295,(R u52 Z2692 52),(R u52 Z2692 52)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5141 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1905,(R (R Z5778 u63 63) u127 127),Z1905,Z1905⟩,⟨Z2729,(R Z7307 u82 82),Z2729,Z2729⟩⟩,⟨⟨Z271,Z4356,Z271,Z271⟩,⟨(R u71 Z1169 71),Z5262,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R (R Z5872 u63 63) u127 127),Z2177,Z2177⟩,(R u121 Z2954 121)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4700,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1461,(R Z5515 u93 93),Z1461,Z1461⟩,⟨Z2336,(R Z6312 u28 28),Z2336,Z2336⟩,Z3337⟩,⟨⟨Z693,Z5034,Z693,Z693⟩,⟨Z1744,Z5670,Z1744,Z1744⟩,⟨Z2507,Z6644,Z2507,Z2507⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1034,(R Z5162 u84 84),Z1034,Z1034⟩,⟨(R u104 Z1961 104),Z5805,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2772,(R Z7444 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z316 7),Z4444,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,Z5300,Z1212,Z1212⟩,⟨Z2236,Z6000,Z2236,Z2236⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z4918 u84 84),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R Z1600 u93 93),(R Z5556 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2367 62),(R Z6400 u82 82),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3386⟩,⟨⟨(R u71 Z740 71),(R Z5058 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,Z5703,Z1765,Z1765⟩,⟨(R (R Z2607 u116 116) u122 122),Z6809,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4124 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1078,(R Z5181 u84 84),Z1078,Z1078⟩,⟨(R u104 Z2070 104),(R (R Z5834 u63 63) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z2812 126),Z7582,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4516,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5431,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2269,Z6068,Z2269,Z2269⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨Z602,(R Z4971 u93 93),Z602,Z602⟩,⟨Z1642,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1642,Z1642⟩,⟨Z2423,Z6472,Z2423,Z2423⟩,Z3472⟩,⟨⟨(R u76 Z785 76),(R Z5098 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1820,(R (R Z5737 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2658,Z6923,Z2658,Z2658⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4204,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1129,(R Z5222 u93 93),Z1129,Z1129⟩,⟨(R u121 Z2112 121),(R (R Z5856 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2875 u103 103) u127 127),(R Z7693 u28 28),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4624,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u75 Z1379 75),Z5492,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2289,(R Z6240 u82 82),Z2289,Z2289⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R Z650 u93 93),Z5009,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1698 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2477 u64 64),(R Z6560 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3550⟩,⟨⟨(R u1 Z827 1),(R Z5119 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1857 104),Z5758,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u52 Z2676 52),(R Z6992 u28 28),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z973,(R (R (R Z5147 u63 63) u84 84) u127 127),Z973,Z973⟩,⟨(R Z1921 u103 103),Z5783,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z2738,Z7337,Z2738,Z2738⟩⟩,⟨⟨Z293,(R Z4369 u93 93),Z293,Z293⟩,⟨(R u71 Z1175 71),(R (R Z5267 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2186 u122 122),Z5906,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u90 Z486 90),Z4712,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1504 62),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2345,Z6328,Z2345,Z2345⟩,Z3352⟩,⟨⟨(R Z703 u94 94),Z5039,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1752,(R (R Z5679 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z6672,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4076,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z5168 u84 84),Z1046,Z1046⟩,⟨(R u104 Z1966 104),(R (R Z5810 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u62 Z2781 62),(R Z7494 u82 82),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4460,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,Z5305,Z1224,Z1224⟩,⟨Z2245,Z6020,Z2245,Z2245⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 (R u75 Z581 75) 76),Z4924,(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨(R Z1604 u127 127),(R Z5562 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2382 126),Z6416,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3413⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5068 u84 84),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1789,(R (R Z5707 u63 63) u127 127),Z1789,Z1789⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),Z6822,(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4148 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z5185 u84 84),Z1088,Z1088⟩,⟨(R u104 Z2074 104),Z5840,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z2818 126),(R Z7591 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4536,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5461,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2274,Z6092,Z2274,Z2274⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z609,(R (R (R Z4978 u63 63) u93 93) u127 127),Z609,Z609⟩,⟨(R Z1655 u94 94),Z5606,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2428,(R Z6496 u28 28),Z2428,Z2428⟩,Z3500⟩,⟨⟨(R u76 Z796 76),(R (R Z5102 u84 84) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1827,(R (R Z5742 u63 63) u127 127),Z1827,Z1827⟩,⟨(R Z2663 u116 116),Z6937,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4232,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5231 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z5860,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2882,(R Z7735 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4640,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),(R (R Z5498 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2304,(R Z6256 u28 28),Z2304,Z2304⟩,(R u126 Z3304 126)⟩,⟨⟨Z654,Z5014,Z654,Z654⟩,⟨(R u65 Z1704 65),Z5647,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2485 104),Z6580,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3579⟩,⟨⟨(R u65 Z854 65),(R Z5125 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,Z5765,Z1873,Z1873⟩,⟨(R u52 Z2680 52),Z7064,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 Z980 52),(R Z5151 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1931,(R (R Z5788 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2744,(R Z7361 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z297,(R Z4408 u93 93),Z297,Z297⟩,⟨Z1197,Z5275,Z1197,Z1197⟩,⟨Z2194,Z5968,Z2194,Z2194⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R (R Z4728 u63 63) u127 127),(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨(R u62 Z1516 62),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2351 62),(R Z6352 u82 82),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3359⟩,⟨⟨(R u7 Z713 7),(R (R Z5046 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,Z5693,Z1757,Z1757⟩,⟨(R u121 Z2544 121),Z6772,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,(R Z5173 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1992 7),Z5821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2789 62),(R (R Z7522 u28 28) u82 82),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),Z4472,(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨(R Z1231 u84 84),(R (R Z5309 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2253,Z6043,Z2253,Z2253⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z586 76),Z4935,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1609,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1609,Z1609⟩,⟨(R u126 Z2390 126),Z6436,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3443⟩,⟨⟨Z761,(R (R (R Z5072 u63 63) u84 84) u127 127),Z761,Z761⟩,⟨Z1799,Z5715,Z1799,Z1799⟩,⟨(R u52 Z2620 52),Z6863,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R Z4172 u84 84),Z141,Z141⟩,⟨Z1102,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1102,Z1102⟩,⟨(R u104 (R Z2078 u103 103) 104),(R (R Z5846 u63 63) u127 127),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z2837,Z7601,Z2837,Z2837⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4552 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1341,(R (R Z5472 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u76 Z2278 76),Z6120,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u62 Z3193 62)⟩,⟨⟨Z621,Z4985,Z621,Z621⟩,⟨(R u1 Z1663 1),Z5622,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u103 103),Z6508,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3519⟩,⟨⟨(R u76 Z801 76),(R (R Z5107 u84 84) u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u52 Z1834 52),(R (R Z5746 u63 63) u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2668 52),(R Z6961 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4248,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z5235,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5864,Z2136,Z2136⟩,⟨(R u104 Z2914 104),(R Z7753 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u90 Z472 90),Z4656,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1427,Z5503,Z1427,Z1427⟩,⟨Z2313,Z6272,Z2313,Z2313⟩,Z3318⟩,⟨⟨Z666,Z5019,Z666,Z666⟩,⟨Z1726,(R (R Z5651 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u104 Z2491 104),Z6600,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3595⟩,⟨⟨(R Z885 u26 26),(R Z5131 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1885,Z5769,Z1885,Z1885⟩,⟨(R u52 Z2684 52),(R Z7097 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z989 52),(R Z5155 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1949,Z5799,Z1949,Z1949⟩,⟨Z2767,Z7369,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z306 7),Z4424,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1205,Z5285,Z1205,Z1205⟩,⟨(R u75 Z2222 75),Z5984,(R u75 Z2222 75),(R u75 Z2222 75)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z4911 u84 84),(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨Z1574,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1574,Z1574⟩,⟨(R u62 Z2360 62),(R Z6368 u82 82),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3376⟩,⟨⟨(R u7 Z725 7),(R (R Z5050 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,(R (R Z5697 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u121 Z2551 121),(R Z6797 u82 82),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4108,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u93 93),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1997 7),Z5830,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2803 126),(R Z7568 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4496,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5419 u93 93),Z1235,Z1235⟩,⟨(R Z2264 u12 12),Z6052,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u76 Z590 76),(R (R Z4965 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5579 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2401,(R Z6456 u28 28),Z2401,Z2401⟩,Z3458⟩,⟨⟨(R Z779 u12 12),(R Z5093 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1815 u67 67),Z5730,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2631,Z6892,Z2631,Z2631⟩,Z3735⟩⟩,⟨⟨⟨Z164,(R (R (R Z4185 u63 63) u84 84) u127 127),Z164,Z164⟩,⟨(R (R Z1124 u82 82) u94 94),Z5216,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2083,(R (R Z5852 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2855,Z7672,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z418 65),Z4580,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5480 u63 63) u127 127),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u76 Z2284 76),Z6156,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3198 126)⟩,⟨⟨Z632,Z4994,Z632,Z632⟩,⟨(R u65 Z1689 65),(R (R Z5631 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z6536 u28 28),Z2454,Z2454⟩,Z3534⟩,⟨⟨Z811,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z811,Z811⟩,⟨Z1848,Z5750,Z1848,Z1848⟩,⟨(R u52 Z2672 52),(R Z6972 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3783⟩⟩,⟨⟨⟨Z267,Z4332,Z267,Z267⟩,⟨(R u71 Z1161 71),(R (R Z5246 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,(R (R Z5868 u63 63) u127 127),Z2161,Z2161⟩,(R u57 Z2939 57)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4676,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5508 u63 63) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2320,(R Z6296 u82 82),Z2320,Z2320⟩,Z3322⟩,⟨⟨Z679,(R (R Z5028 u63 63) u127 127),Z679,Z679⟩,⟨Z1736,Z5663,Z1736,Z1736⟩,⟨(R u104 Z2498 104),Z6620,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3613⟩,⟨⟨Z940,(R Z5135 u84 84),Z940,Z940⟩,⟨Z1895,(R (R Z5773 u63 63) u127 127),Z1895,Z1895⟩,⟨Z2719,(R Z7297 u28 28),Z2719,Z2719⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5144 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1914,Z5780,Z1914,Z1914⟩,⟨Z2731,(R Z7322 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z287,Z4360,Z287,Z287⟩,⟨(R u71 Z1171 71),Z5264,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z5878,Z2180,Z2180⟩,(R u121 Z2955 121)⟩,⟨⟨(R u90 Z483 90),Z4704,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1469,(R Z5517 u93 93),Z1469,Z1469⟩,⟨Z2339,Z6316,Z2339,Z2339⟩,Z3339⟩,⟨⟨(R Z699 u94 94),(R (R Z5035 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1746,(R (R Z5671 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6652,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R Z5163 u84 84),Z1038,Z1038⟩,⟨(R u104 Z1962 104),(R (R Z5806 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 Z2774 62),(R Z7489 u82 82),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4448,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1217,Z5301,Z1217,Z1217⟩,⟨Z2242,Z6004,Z2242,Z2242⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R Z4919 u84 84),(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5557 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2368 62),Z6404,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3388⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5059 u84 84) u93 93),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1773,(R (R Z5704 u63 63) u127 127),Z1773,Z1773⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),Z6811,(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4136 u84 84) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨(R u104 Z2071 104),(R (R Z5836 u63 63) u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z2813 126),(R Z7588 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4524,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z5441,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2270,Z6072,Z2270,Z2270⟩,Z3124⟩,⟨⟨Z603,(R Z4973 u93 93),Z603,Z603⟩,⟨Z1652,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1652,Z1652⟩,⟨(R Z2425 u63 63),Z6480,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3488⟩,⟨⟨Z788,(R Z5099 u84 84),Z788,Z788⟩,⟨(R u52 Z1821 52),Z5739,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2660 u116 116),Z6928,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨Z194,Z4216,Z194,Z194⟩,⟨(R u7 Z1132 7),(R Z5223 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5857,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2876 u103 103) u127 127),Z7704,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4628,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u75 Z1384 75),(R (R Z5493 u63 63) u127 127),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z651 u93 93),Z5010,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1700 65),Z5644,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6568 u28 28),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3572⟩,⟨⟨(R u65 Z849 65),(R Z5122 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1862 104),Z5759,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u52 Z2677 52),Z7056,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u52 Z974 52),(R Z5148 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1922,Z5784,Z1922,Z1922⟩,⟨Z2740,Z7339,Z2740,Z2740⟩⟩,⟨⟨Z294,(R Z4372 u93 93),Z294,Z294⟩,⟨Z1182,Z5269,Z1182,Z1182⟩,⟨(R Z2187 u122 122),Z5930,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u76 (R u75 Z523 75) 76),Z4716,(R u76 (R u75 Z523 75) 76),(R u76 (R u75 Z523 75) 76)⟩,⟨(R u62 Z1509 62),(R Z5524 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2346,Z6336,Z2346,Z2346⟩,Z3353⟩,⟨⟨(R Z704 u94 94),Z5040,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1753,(R (R Z5686 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u121 Z2538 121),Z6700,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3635⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4080,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1047,(R Z5170 u84 84),Z1047,Z1047⟩,⟨Z1968,Z5811,Z1968,Z1968⟩,⟨(R u62 Z2783 62),(R Z7495 u82 82),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4464,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,(R (R Z5306 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2247,Z6028,Z2247,Z2247⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 (R u75 Z582 75) 76),Z4925,(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5564 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2384 126),Z6420,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3415⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5069 u84 84),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1790,Z5710,Z1790,Z1790⟩,⟨Z2613,(R Z6829 u28 28),Z2613,Z2613⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1089,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1089,Z1089⟩,⟨(R u104 Z2075 104),Z5841,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2825,(R Z7593 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4540,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5462,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u76 Z2275 76),Z6100,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z615,Z4979,Z615,Z615⟩,⟨(R Z1656 u94 94),Z5614,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2431,Z6497,Z2431,Z2431⟩,Z3501⟩,⟨⟨(R u76 Z797 76),(R (R Z5103 u84 84) u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u52 Z1828 52),Z5743,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2664 u116 116),(R Z6950 u82 82),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4236,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5232 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R (R Z5861 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u52 Z2885 52),(R Z7737 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z462 u12 12),Z4644,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5500,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2306,Z6260,Z2306,Z2306⟩,(R u126 Z3305 126)⟩,⟨⟨Z657,Z5015,Z657,Z657⟩,⟨Z1712,Z5648,Z1712,Z1712⟩,⟨(R u104 Z2488 104),Z6588,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3589⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,Z5766,Z1874,Z1874⟩,⟨(R u52 Z2681 52),Z7067,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R Z5152 u84 84),Z982,Z982⟩,⟨Z1934,Z5794,Z1934,Z1934⟩,⟨Z2761,Z7364,Z2761,Z2761⟩⟩,⟨⟨Z298,(R Z4412 u93 93),Z298,Z298⟩,⟨Z1199,(R (R Z5276 u63 63) u127 127),Z1199,Z1199⟩,⟨Z2200,Z5972,Z2200,Z2200⟩,(R u121 Z2963 121)⟩,⟨⟨(R u75 Z535 75),(R (R Z4732 u63 63) u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u62 Z1520 62),(R Z5534 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),(R Z6356 u82 82),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3372⟩,⟨⟨(R u7 Z714 7),Z5047,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,Z5694,Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z6793 u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),(R Z5174 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),(R (R Z5822 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2790 62),(R (R Z7524 u28 28) u82 82),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z334,Z4473,Z334,Z334⟩,⟨Z1232,Z5310,Z1232,Z1232⟩,⟨Z2254,Z6044,Z2254,Z2254⟩,(R Z3069 u127 127)⟩,⟨⟨(R u76 Z587 76),(R (R Z4936 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1614,(R Z5572 u93 93),Z1614,Z1614⟩,⟨(R u126 Z2391 126),Z6440,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3445⟩,⟨⟨Z762,(R (R Z5088 u84 84) u93 93),Z762,Z762⟩,⟨Z1805,(R (R Z5716 u63 63) u127 127),Z1805,Z1805⟩,⟨(R u52 Z2622 52),Z6866,(R u52 Z2622 52),(R u52 Z2622 52)⟩,Z3727⟩⟩,⟨⟨⟨Z157,(R Z4176 u84 84),Z157,Z157⟩,⟨Z1105,(R Z5190 u84 84),Z1105,Z1105⟩,⟨(R u104 (R Z2079 u103 103) 104),Z5847,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨Z2848,(R Z7633 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z392 1),Z4556,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,Z5475,Z1352,Z1352⟩,⟨Z2279,Z6124,Z2279,Z2279⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z623,Z4987,Z623,Z623⟩,⟨(R u1 Z1666 1),Z5623,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6512,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3521⟩,⟨⟨(R u76 Z802 76),(R (R Z5110 u84 84) u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u52 Z1838 52),Z5747,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2669 52),Z6962,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4252 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5241,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R (R Z5865 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u104 Z2920 104),(R Z7765 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z473,Z4660,Z473,Z473⟩,⟨(R u76 Z1430 76),Z5504,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2316,Z6280,Z2316,Z2316⟩,Z3319⟩,⟨⟨Z675,(R (R Z5020 u63 63) u127 127),Z675,Z675⟩,⟨Z1729,(R (R Z5652 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2493,Z6604,Z2493,Z2493⟩,Z3596⟩,⟨⟨Z917,(R Z5132 u84 84),Z917,Z917⟩,⟨Z1888,Z5770,Z1888,Z1888⟩,⟨(R u52 Z2685 52),Z7114,(R u52 Z2685 52),(R u52 Z2685 52)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1023,Z1023⟩,⟨(R u104 Z1951 104),Z5800,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2769,Z7384,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z312 7),Z4428,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1206,Z5290,Z1206,Z1206⟩,⟨(R u75 Z2224 75),Z5988,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R Z4914 u84 84),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨(R Z1577 u63 63),(R Z5548 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2362 62),(R Z6376 u82 82),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3382⟩,⟨⟨(R u71 Z733 71),Z5052,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,Z5700,Z1762,Z1762⟩,⟨Z2560,Z6806,Z2560,Z2560⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4112,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u93 93),(R Z5178 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u104 Z2067 104),(R (R Z5831 u63 63) u127 127),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z2806 126),Z7571,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4504,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R Z5425 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2266 u12 12),Z6056,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u76 Z591 76),(R Z4966 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1637,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1637,Z1637⟩,⟨Z2402,Z6460,Z2402,Z2402⟩,Z3469⟩,⟨⟨(R Z780 u12 12),(R Z5095 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5731 u63 63) u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2632,Z6919,Z2632,Z2632⟩,Z3737⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1126 u94 94),Z5219,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z5853,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2858,Z7674,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z421 65),Z4584,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5486,Z1372,Z1372⟩,⟨(R u76 Z2286 76),Z6160,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z646 u93 93),Z5002,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1692 65),Z5636,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2458,(R Z6544 u28 28),Z2458,Z2458⟩,Z3545⟩,⟨⟨(R u1 Z814 1),(R Z5116 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1849 104),(R (R Z5752 u63 63) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u52 Z2673 52),Z6973,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3800⟩⟩,⟨⟨⟨Z268,Z4340,Z268,Z268⟩,⟨(R u71 Z1163 71),Z5253,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2162,Z5869,Z2162,Z2162⟩,(R u57 Z2941 57)⟩,⟨⟨(R u76 Z479 76),Z4684,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1439 76),(R Z5509 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2330,Z6300,Z2330,Z2330⟩,Z3323⟩,⟨⟨Z680,Z5031,Z680,Z680⟩,⟨Z1738,Z5665,Z1738,Z1738⟩,⟨Z2499,Z6628,Z2499,Z2499⟩,Z3614⟩,⟨⟨Z942,(R Z5136 u84 84),Z942,Z942⟩,⟨Z1897,Z5774,Z1897,Z1897⟩,⟨Z2722,Z7298,Z2722,Z2722⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u67 67),(R Z5145 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1919 u103 103),Z5781,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2732,(R Z7333 u28 28),Z2732,Z2732⟩⟩,⟨⟨Z290,Z4364,Z290,Z290⟩,⟨(R u71 Z1172 71),Z5265,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u122 122),Z5890,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z2956 121)⟩,⟨⟨Z484,(R (R Z4707 u63 63) u127 127),Z484,Z484⟩,⟨Z1470,(R Z5518 u93 93),Z1470,Z1470⟩,⟨Z2342,Z6320,Z2342,Z2342⟩,Z3341⟩,⟨⟨(R Z701 u94 94),Z5036,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1749,Z5673,Z1749,Z1749⟩,⟨(R u57 Z2512 57),Z6660,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4068 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1041,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1041,Z1041⟩,⟨(R u104 Z1963 104),Z5808,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 Z2777 62),(R Z7490 u82 82),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4452,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R (R Z5302 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2243,Z6008,Z2243,Z2243⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5558 u63 63) u93 93) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2377 126),Z6408,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3390⟩,⟨⟨(R u71 Z745 71),(R Z5060 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,Z5705,Z1787,Z1787⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z6818,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4140 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1080,(R Z5183 u84 84),Z1080,Z1080⟩,⟨(R u104 Z2072 104),(R (R Z5837 u63 63) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z2815 126),(R Z7589 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4528,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5452,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2272 76),Z6076,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z605,(R Z4975 u93 93),Z605,Z605⟩,⟨(R Z1653 u94 94),(R (R Z5597 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2426 u63 63),Z6484,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3489⟩,⟨⟨(R u76 Z790 76),(R Z5100 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1822,Z5740,Z1822,Z1822⟩,⟨(R Z2661 u116 116),Z6931,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4224,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5227 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5858,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z7733 u28 28),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4632,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u75 Z1386 75),Z5495,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2297,Z6248,Z2297,Z2297⟩,(R u126 Z3302 126)⟩,⟨⟨Z652,(R (R Z5011 u63 63) u127 127),Z652,Z652⟩,⟨(R u65 Z1701 65),Z5645,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6572,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3574⟩,⟨⟨(R u65 Z851 65),(R Z5123 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u116 116),(R (R Z5760 u63 63) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2678 52),(R Z7058 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,(R Z5149 u84 84),Z976,Z976⟩,⟨(R Z1923 u103 103),Z5786,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2741,(R Z7353 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z295,(R Z4392 u93 93),Z295,Z295⟩,⟨Z1193,Z5270,Z1193,Z1193⟩,⟨(R Z2188 u122 122),Z5942,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u76 (R u75 Z525 75) 76),(R (R Z4720 u63 63) u127 127),(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨(R u62 Z1510 62),(R Z5527 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2347,Z6340,Z2347,Z2347⟩,Z3355⟩,⟨⟨Z705,(R (R Z5041 u63 63) u127 127),Z705,Z705⟩,⟨Z1754,Z5691,Z1754,Z1754⟩,⟨(R u121 Z2541 121),Z6708,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4084,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨Z1975,(R (R Z5816 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u62 Z2786 62),(R Z7501 u82 82),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4467 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z5307,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2248,Z6032,Z2248,Z2248⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z583 76),Z4933,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1606,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1606,Z1606⟩,⟨(R u126 Z2386 126),Z6424,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3417⟩,⟨⟨(R u71 Z751 71),(R Z5070 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,Z5711,Z1791,Z1791⟩,⟨(R u52 Z2617 52),(R Z6839 u28 28),(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1098,(R Z5187 u84 84),Z1098,Z1098⟩,⟨(R u104 Z2076 104),(R (R Z5842 u63 63) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2826,(R Z7594 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z368 71),Z4544,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5470,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2276,Z6108,Z2276,Z2276⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z618,Z4980,Z618,Z618⟩,⟨(R Z1658 u94 94),Z5615,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2434,Z6500,Z2434,Z2434⟩,Z3505⟩,⟨⟨Z798,(R (R Z5105 u84 84) u93 93),Z798,Z798⟩,⟨(R u52 Z1832 52),Z5744,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2665,(R Z6951 u82 82),Z2665,Z2665⟩,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4240,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5233 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R (R Z5862 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2902 u40 40) u64 64),(R Z7738 u28 28),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4648 u63 63) u127 127),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 Z1424 90),Z5501,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2308,Z6264,Z2308,Z2308⟩,(R u126 Z3306 126)⟩,⟨⟨Z660,Z5016,Z660,Z660⟩,⟨Z1723,(R (R Z5649 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u104 Z2489 104),Z6589,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3591⟩,⟨⟨Z868,(R Z5127 u84 84),Z868,Z868⟩,⟨Z1876,(R (R Z5767 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u52 Z2682 52),(R Z7072 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 Z983 52),(R Z5153 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z1945 u40 40),(R (R Z5795 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2764,Z7366,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z304 7),(R Z4416 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1200,Z5282,Z1200,Z1200⟩,⟨Z2206,(R Z5976 u82 82),Z2206,Z2206⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u75 Z538 75),(R Z4909 u84 84),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1553,(R Z5537 u93 93),Z1553,Z1553⟩,⟨(R u62 Z2356 62),(R Z6359 u82 82),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3373⟩,⟨⟨(R u7 Z719 7),Z5048,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,Z5695,Z1759,Z1759⟩,⟨(R u121 Z2548 121),(R Z6795 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4100,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R Z5175 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R (R Z5827 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2792 62),(R (R Z7530 u28 28) u82 82),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4484,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),(R (R Z5311 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2256,(R Z6048 u82 82),Z2256,Z2256⟩,Z3071⟩,⟨⟨(R u76 Z588 76),Z4959,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2393 126),Z6448,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3452⟩,⟨⟨Z773,(R Z5091 u84 84),Z773,Z773⟩,⟨(R (R Z1813 u67 67) u103 103),Z5728,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u52 Z2623 52),Z6868,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3729⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4180 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1118,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1118,Z1118⟩,⟨(R u104 (R Z2080 u103 103) 104),Z5848,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R Z2850 u63 63),Z7637,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4560,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1359,Z5478,Z1359,Z1359⟩,⟨(R u76 Z2281 76),(R Z6132 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3195 126)⟩,⟨⟨Z625,Z4989,Z625,Z625⟩,⟨(R u1 Z1672 1),(R (R Z5624 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6524,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3528⟩,⟨⟨(R u76 Z803 76),(R (R Z5112 u84 84) u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u104 Z1845 104),Z5748,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u52 Z2670 52),Z6965,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3780⟩⟩,⟨⟨⟨Z247,Z4320,Z247,Z247⟩,⟨(R u7 Z1149 7),Z5244,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2157,Z5866,Z2157,Z2157⟩,⟨(R u104 Z2924 104),Z7778,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u90 Z476 90),Z4668,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5505 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2318,Z6284,Z2318,Z2318⟩,Z3320⟩,⟨⟨Z676,Z5022,Z676,Z676⟩,⟨Z1734,Z5661,Z1734,Z1734⟩,⟨(R u104 Z2495 104),Z6608,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3609⟩,⟨⟨Z926,(R Z5133 u84 84),Z926,Z926⟩,⟨Z1893,Z5771,Z1893,Z1893⟩,⟨(R u52 Z2686 52),(R Z7128 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3898,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z5158 u84 84),Z1025,Z1025⟩,⟨(R u104 Z1954 104),(R (R Z5801 u63 63) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2770,Z7394,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z314 7),Z4432,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1207,(R (R Z5297 u63 63) u127 127),Z1207,Z1207⟩,⟨(R u75 Z2233 75),(R Z5992 u28 28),(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R Z4916 u84 84),(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨(R Z1578 u63 63),(R Z5549 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2364 62),(R Z6380 u82 82),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3384⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5053 u63 63) u127 127),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1763,(R (R Z5701 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u52 Z2576 52),Z6807,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4116,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5179 u84 84),Z1076,Z1076⟩,⟨(R u104 Z2068 104),Z5832,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u126 Z2807 126),Z7577,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4508,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5428 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2267 u12 12),Z6060,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u76 Z598 76),(R Z4967 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1638,(R Z5582 u93 93),Z1638,Z1638⟩,⟨Z2403,Z6464,Z2403,Z2403⟩,Z3470⟩,⟨⟨Z782,(R Z5096 u84 84),Z782,Z782⟩,⟨(R (R Z1817 u67 67) u103 103),Z5732,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2651,Z6920,Z2651,Z2651⟩,Z3739⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4196,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5220,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u57 Z2089 57),Z5854,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2864,(R Z7688 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4588 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u75 Z1373 75),(R (R Z5487 u63 63) u127 127),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u76 Z2287 76),Z6168,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3202 126)⟩,⟨⟨Z647,Z5005,Z647,Z647⟩,⟨(R u65 Z1694 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,(R Z6548 u28 28),Z2461,Z2461⟩,Z3546⟩,⟨⟨(R u1 Z817 1),(R Z5117 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1851 104),Z5754,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u52 Z2674 52),Z6976,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3801⟩⟩,⟨⟨⟨Z269,Z4344,Z269,Z269⟩,⟨(R u71 Z1165 71),Z5258,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,(R (R Z5870 u63 63) u127 127),Z2173,Z2173⟩,(R u57 Z2943 57)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4688,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1450,(R Z5510 u93 93),Z1450,Z1450⟩,⟨Z2332,Z6304,Z2332,Z2332⟩,Z3326⟩,⟨⟨Z683,Z5032,Z683,Z683⟩,⟨Z1740,Z5666,Z1740,Z1740⟩,⟨(R u104 Z2500 104),Z6632,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3615⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1902,Z5776,Z1902,Z1902⟩,⟨Z2723,Z7303,Z2723,Z2723⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28105 ok28105)
