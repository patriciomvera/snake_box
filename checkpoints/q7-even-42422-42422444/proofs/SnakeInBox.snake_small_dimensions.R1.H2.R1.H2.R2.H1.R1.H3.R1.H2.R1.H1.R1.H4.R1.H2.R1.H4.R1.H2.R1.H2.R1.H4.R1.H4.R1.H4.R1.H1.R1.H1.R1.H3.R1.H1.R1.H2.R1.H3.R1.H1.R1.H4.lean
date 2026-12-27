import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s33511 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105562176487435) (lf 7674755353052736733222) (lf 90117)) (node (lf 2214846491) (lf 1080949679992668188) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 128657088233556) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1974503) (lf 882806691430170636) (lf 1974503) (lf 1974503))) (node (node (lf 9740205143287027277830) (lf 14227767307) (lf 8191264204709729747014) (lf 9740205143287027277830)) (node (lf 12013854883) (lf 8855464070661142249516) (lf 12013854883) (lf 12013854883)) (node (lf 1477224663142154308) (lf 12349292570) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1859763) (lf 7674593213570546450452) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 128658162089995) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 12885491776) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434569) (lf 7453160220494521352200) (lf 62127843434569) (lf 62127843434569)) (node (lf 3522841) (lf 7305703369191469744150) (lf 3522841) (lf 3522841))) (node (node (lf 47832447049751) (lf 1080947480969412632) (lf 47832447049751) (lf 47832447049751)) (node (lf 101167217803412) (lf 16108044400) (lf 101167217803412) (lf 101167217803412)) (node (lf 1576312652513787934) (lf 7231979435594699227144) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3162443) (lf 7453277327278972731424) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 83571943997464) (lf 7674755355251759988778) (lf 1204359)) (node (lf 14966579355) (lf 9150593952646429409308) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1026943867054456918) (lf 13356277955) (lf 13356277955)) (node (lf 1925325) (lf 5682272796012252938260) (lf 1925325) (lf 1925325))) (node (node (lf 81000833945388945089052676) (lf 119859653468224) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15369347237) (lf 17047126068) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478226456714) (lf 13289062470) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140204310388927) (lf 909828289731313684) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12013707411) (lf 702645110525100056) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 16107044936) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670284) (lf 6493974564656153624584) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3309861) (lf 8191237156723686408214) (lf 3309861) (lf 3309861))) (node (node (lf 18143619751945) (lf 128657491427352) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968320663) (lf 1035947773948379200) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332689952801) (lf 5534689831825006821388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 8191246169420499304480) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483134469) (lf 139648446849052) (lf 7674737344151785357360) (lf 2483134469)) (node (lf 87046201075363972919787536) (lf 11543314476) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289283) (lf 9150612004428334268512) (lf 117111747289283) (lf 117111747289283)) (node (lf 140203773485287) (lf 6272586620770541846548) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 385041) (lf 1008918475777507404) (lf 385041) (lf 385041)) (node (lf 127005875298467) (lf 139650057027636) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 6272523563778688778248) (lf 112713566560397) (lf 112713566560397)) (node (lf 3482023) (lf 7674755343157132083220) (lf 3482023) (lf 3482023))) (node (node (lf 46731190509573) (lf 1144008873553002520) (lf 46731190509573) (lf 46731190509573)) (node (lf 62126769446957) (lf 15705210964) (lf 62126769446957) (lf 62126769446957)) (node (lf 186922681532436) (lf 7453223270889304653832) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211569) (lf 7453223280784909303834) (lf 3211569) (lf 3211569))) (node (node (lf 12416393365) (lf 94568469331996) (lf 12416393365) (lf 12416393365)) (node (lf 106115288703129) (lf 1080976068271767624) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007331) (lf 828744804203675660) (lf 15504007331) (lf 15504007331)) (node (lf 3391845) (lf 882806693040783396) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 1026919677798285323) (lf 1071965575314260038) (lf 1105927)) (node (lf 123708011454609) (lf 8486421102795223040044) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687899719) (lf 108860778528776) (lf 56630687899719) (lf 56630687899719)) (node (lf 202317723713584) (lf 7674566191972782178324) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433759) (lf 123154362794070) (lf 1433759) (lf 1433759)) (node (lf 1515657) (lf 981890284097372214) (lf 1515657) (lf 1515657)) (node (lf 7449731143) (lf 7010429355525432049672) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 6272631657866327261206) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626117) (lf 131951596797976) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 2080986) (lf 12148170899) (lf 12148170899)) (node (lf 16644833492) (lf 7453250292487068925960) (lf 16644833492) (lf 16644833492)) (node (lf 3408193) (lf 7674737332057157451802) (lf 3408193) (lf 3408193))) (node (node (lf 1286173) (lf 112160655638556) (lf 1286173) (lf 1286173)) (node (lf 1432179319744348190) (lf 8855392030659290234956) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 196819964190790) (lf 7453205258689818394636) (lf 196819964190790) (lf 196819964190790)) (node (lf 3482023) (lf 7305703377987562766374) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 123154362793995) (lf 7453277332776530870314) (lf 286731)) (node (lf 2080595991) (lf 8412670146501176623132) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 1053965472334872660) (lf 106115691323553) (lf 106115691323553)) (node (lf 2040037) (lf 999900281742016524) (lf 2040037) (lf 2040037))) (node (node (lf 684626317392527492) (lf 15033491552) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8338730055520019054755) (lf 8855256909476329340980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175202411205714526218) (lf 108862389141536) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712130743) (lf 828755799856988180) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 139653278687332) (lf 11879456905) (lf 11879456905)) (node (lf 11611234469) (lf 14631305280) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192781) (lf 5903651732698609958920) (lf 62128917192781) (lf 62128917192781)) (node (lf 3277083) (lf 882806692101259286) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546408279781031942) (lf 8412634115505134338072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 170428463505430) (lf 17047617648) (lf 170428463505430) (lf 170428463505430)) (node (lf 123710025195679) (lf 7453367386077380771848) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342667) (lf 891813892027105312) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 83571944112152) (lf 891813893100847152) (lf 1335435)) (node (lf 8191210140627843104918) (lf 1144039660147474460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 131957099724886) (lf 13624729795) (lf 13624729795)) (node (lf 1974445) (lf 6272568606372032331796) (lf 1974445) (lf 1974445))) (node (node (lf 95118293082253) (lf 116557292929096) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526040113556504708) (lf 8412634130898297126964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 108864805060676) (lf 44535388921925) (lf 44535388921925)) (node (lf 140204243271870) (lf 7305766418486741418004) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14161207443) (lf 9150287705672744402968) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 14631403596) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670224) (lf 7305631303900850290696) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3260711) (lf 7674755344256643710998) (lf 3260711) (lf 3260711))) (node (node (lf 88520954929301) (lf 8855446045267516456984) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076626847213796245654) (lf 1053965470992695360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457250336) (lf 828743704692031500) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424599) (lf 8781559994178788212768) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 918828887084204043) (lf 882809992917844030) (lf 4630814725)) (node (lf 123705863954589) (lf 123156845821996) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182341) (lf 139653682069604) (lf 125908377182341) (lf 125908377182341)) (node (lf 140203773485231) (lf 7305604288900155785236) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81605370723245044590002182) (lf 1035940073541779532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879637129) (lf 1144039661758087220) (lf 11879637129) (lf 11879637129)) (node (lf 14027432077) (lf 7305541231908302716936) (lf 14027432077) (lf 14027432077)) (node (lf 3211529) (lf 8781587009179482718228) (lf 3211529) (lf 3211529))) (node (node (lf 86321931657363) (lf 8855247886883911794712) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124835161333678096) (lf 1785942) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 117112149942421) (lf 828753600028393480) (lf 117112149942421) (lf 117112149942421)) (node (lf 3424565) (lf 8781415875692177211418) (lf 3424565) (lf 3424565))) (node (node (lf 6789122479188201341064) (lf 8855211860285916020764) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614280857) (lf 1080980466318344264) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876069) (lf 7674521151578461880332) (lf 1876069) (lf 1876069)) (node (lf 3539301) (lf 999900283352629284) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 1080962874132037643) (lf 999913478834339920) (lf 581639)) (node (lf 8265006124671624773776) (lf 1144026467081486380) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 87970325725196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194289) (lf 6493992585651732906004) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187857) (lf 136348502523990) (lf 1187857) (lf 1187857)) (node (lf 10994466657705893576714) (lf 1026920777310076982) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966989007) (lf 7674512142180183867400) (lf 14966989007) (lf 14966989007)) (node (lf 3178773) (lf 7305649325995941199894) (lf 3178773) (lf 3178773))) (node (node (lf 6641530511650192507012) (lf 7822284261949826400280) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (node (lf 16644833432) (lf 7231916385199915925512) (lf 16644833432) (lf 16644833432)) (node (lf 3547567) (lf 828752502127362080) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 15704752156) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117039) (lf 1080983771027472460) (lf 140200686117039) (lf 140200686117039)) (node (lf 16577847527) (lf 7453223273088327909388) (lf 16577847527) (lf 16577847527)) (node (lf 3408249) (lf 891813892429758502) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548899) (lf 131950455947275) (lf 909828291207708714) (lf 548899)) (node (lf 6375596055) (lf 1144030864054321180) (lf 6375596055) (lf 6375596055)) (node (lf 106115624206496) (lf 1053968770869805140) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040943787) (lf 8191237151226128269324) (lf 16040943787) (lf 16040943787))) (node (node (lf 614411) (lf 1916939) (lf 614411) (lf 614411)) (node (lf 10773132750418740527108) (lf 112162266251316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410282221763) (lf 12349390886) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144050661371723958) (lf 7231916391796985692180) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14027202705) (lf 131957099724811) (lf 14027202705) (lf 14027202705)) (node (lf 11611185293) (lf 13690830920) (lf 11611185293) (lf 11611185293)) (node (lf 101553310987325458780586000) (lf 7010456377123196321800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211553) (lf 999900282413105174) (lf 3211553) (lf 3211553))) (node (node (lf 711652314142883974) (lf 1053958871238475800) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101717107859607) (lf 8412634137495366893632) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202699612319) (lf 7453376393276635529224) (lf 140202699612319) (lf 140202699612319)) (node (lf 3539277) (lf 1071957877122252832) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1597603) (lf 1080947482513244184) (lf 1071957878195994672) (lf 1597603)) (node (lf 53328528777241) (lf 1144046257217339420) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 128658163056740) (lf 15235375299) (lf 15235375299)) (node (lf 1080992568731861164) (lf 7231799298206673846292) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 112711552966797) (lf 125351037042699) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628540203047) (lf 8412670159695316156468) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104516) (lf 114362765934666) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3162371) (lf 7305793440084505690132) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 774702704563159064) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 131955086458956) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 8781370829800298774536) (lf 14295916691) (lf 14295916691)) (node (lf 3195179) (lf 8781587010278994346006) (lf 3195179) (lf 3195179))) (node (node (lf 101715631349911) (lf 1053967667331629080) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107974297) (lf 1053967670015983680) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025113761) (lf 7453151215494289850380) (lf 123710025113761) (lf 123710025113761)) (node (lf 3318163) (lf 7453232293481722200100) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 1116987274648551468) (lf 891820490707484740) (lf 13221568645)) (node (lf 106113677893785) (lf 17047060524) (lf 106113677893785) (lf 106113677893785)) (node (lf 1026937276495052932) (lf 139654621642872) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9372026984762366017710) (lf 6051252713483388846100) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1433745) (lf 116557292945492) (lf 1433745) (lf 1433745)) (node (lf 12416589989) (lf 1144050656874528820) (lf 12416589989) (lf 12416589989)) (node (lf 5436465227) (lf 5534689829625983565832) (lf 5436465227) (lf 5436465227)) (node (lf 3326217) (lf 7453178242589612261398) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670547) (lf 10201137176) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460909) (lf 1917014) (lf 12953460909) (lf 12953460909)) (node (lf 188022797295686) (lf 7453232278088559411208) (lf 188022797295686) (lf 188022797295686)) (node (lf 3359031) (lf 909828290133966874) (lf 3359031) (lf 3359031))) (node (node (lf 1270031589404983306) (lf 810733699665920028) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 16711622809) (lf 139653009899592) (lf 16711622809) (lf 16711622809)) (node (lf 195719848296484) (lf 828747003226963980) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162479) (lf 7674728330355460833316) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1630343) (lf 100064618528822) (lf 7453376422963449479230) (lf 1630343)) (node (lf 2617548835) (lf 1144030865128063020) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 12349243412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974481) (lf 7674584206371291693076) (lf 1974481) (lf 1974481))) (node (node (lf 5435957261) (lf 1026943869403299936) (lf 5435957261) (lf 5435957261)) (node (lf 8633859947400709554314) (lf 1035947773277290550) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 5903633718300100444168) (lf 16040714443) (lf 16040714443)) (node (lf 3293461) (lf 7305658333195195957270) (lf 3293461) (lf 3293461))) (node (node (lf 7822230220957683957892) (lf 8855301930079440338968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 169328347742228) (lf 15705342052) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410684874907) (lf 8191147077034557440008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227975) (lf 7231871362397781671968) (lf 3227975) (lf 3227975))) (node (node (lf 86322065875085) (lf 7822284264148849655836) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144030826654) (lf 1144037464345411660) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15503777959) (lf 7453232280287582666764) (lf 15503777959) (lf 15503777959)) (node (lf 3506553) (lf 7305766428382346068006) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 819738704125280280) (lf 7453340383171314171946) (lf 1204357)) (node (lf 12819112095) (lf 1026940572277702684) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 139653681938516) (lf 4765294659) (lf 4765294659)) (node (lf 131407411765419) (lf 7674755338759085572108) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1663115) (lf 16644104312) (lf 1663115) (lf 1663115)) (node (lf 12148056227) (lf 125356405981236) (lf 12148056227) (lf 12148056227)) (node (lf 129207314800843) (lf 107763951239216) (lf 129207314800843) (lf 129207314800843)) (node (lf 3080313) (lf 8191147083631627206676) (lf 3080313) (lf 3080313))) (node (node (lf 1812111379) (lf 139654620864632) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 15033172040) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353743) (lf 7674539163777948139528) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326241) (lf 8191210135125922136086) (lf 3326241) (lf 3326241))) (node (node (lf 1253401) (lf 1026904284635775000) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 8855392024062220468288) (lf 100617327796375) (lf 100617327796375)) (node (lf 9371954918371161129118) (lf 7674755336560062316552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3342673) (lf 8191237162221244547104) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 10470121500) (lf 7453367408067613327408) (lf 1409359877)) (node (lf 87045020344130017658339344) (lf 8855247897879028072492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 139654621511800) (lf 46734412161093) (lf 46734412161093)) (node (lf 140203907735787) (lf 8191029990041315360788) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7527046286980976582794) (lf 131950455947336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282290339) (lf 1144030865664933940) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082885) (lf 5682227753418909384712) (lf 114912724082885) (lf 114912724082885)) (node (lf 3260675) (lf 7453376399873705295892) (lf 3260675) (lf 3260675))) (node (node (lf 46732801122323) (lf 8486276976612030644248) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 14631469140) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 828752500516749320) (lf 1744981) (lf 1744981)) (node (lf 3440941) (lf 7453205266386399789082) (lf 3440941) (lf 3440941))) (node (node (lf 88520954912905) (lf 1080992563630833688) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184567) (lf 1080992566315188288) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 6051207673089068548108) (lf 15369789635) (lf 15369789635)) (node (lf 3440993) (lf 828759099465662500) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 918833285130780683) (lf 1071964475802632260) (lf 11074183301)) (node (lf 123708011454621) (lf 139649520042028) (lf 123708011454621) (lf 123708011454621)) (node (lf 47833655337027) (lf 90169080578056) (lf 47833655337027) (lf 47833655337027)) (node (lf 9372022478413690945710) (lf 7010483405318030360596) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695883) (lf 1035944471588290644) (lf 1695883) (lf 1695883)) (node (lf 1515685) (lf 123157516910646) (lf 1515685) (lf 1515685)) (node (lf 5302214727) (lf 6124985639985762959368) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 7231844335302459260950) (lf 3293453) (lf 3293453))) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174817457) (lf 15302606948) (lf 16174817457) (lf 16174817457)) (node (lf 16711950549) (lf 6494019600652427411464) (lf 16711950549) (lf 16711950549)) (node (lf 3244351) (lf 8191210137324945391642) (lf 3244351) (lf 3244351))) (node (node (lf 8043492070650799079562) (lf 9150395794262824747036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356211743) (lf 139654620708936) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 6125039685380314759180) (lf 15369543845) (lf 15369543845)) (node (lf 3342703) (lf 8191291207615796346916) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9739988966106397196292) (lf 589831) (lf 7453376426261984362564) (lf 9739988966106397196292)) (node (lf 11476967587) (lf 128657491591212) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 12349259798) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023651) (lf 7010510426915794632724) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 1080987064931844192) (lf 3288604689) (lf 3288604689)) (node (lf 1417261) (lf 8486511180285328752694) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 828744803935240200) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3277079) (lf 828755799991205910) (lf 3277079) (lf 3277079))) (node (node (lf 30238650343447) (lf 954846689523990552) (lf 30238650343447) (lf 30238650343447)) (node (lf 101167217918116) (lf 15705358438) (lf 101167217918116) (lf 101167217918116)) (node (lf 120410617757850) (lf 909828288926007304) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408201) (lf 7453250305681208459296) (lf 3408201) (lf 3408201))) (node (node (lf 87971467575436) (lf 1144019868937879580) (lf 87971467575436) (lf 87971467575436)) (node (lf 1581121) (lf 1144039663368699980) (lf 1581121) (lf 1581121)) (node (lf 16175128805) (lf 828759097855049740) (lf 16175128805) (lf 16175128805)) (node (lf 3416479) (lf 8191237165519779430438) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 9060286475) (lf 8191291208715307974694) (lf 155653)) (node (lf 2214846487) (lf 139648446300188) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 139652204511316) (lf 175926222913568) (lf 175926222913568)) (node (lf 2040039) (lf 891813890684928012) (lf 2040039) (lf 2040039))) (node (node (lf 9731907717) (lf 14228217940) (lf 8191291226307494019142) (lf 9731907717)) (node (lf 15235080355) (lf 9150611975841031946284) (lf 15235080355) (lf 15235080355)) (node (lf 1477224663142154248) (lf 111061009776666) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1728691) (lf 8191102047635353419796) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1080989263955099748) (lf 11879456909) (lf 11879456909)) (node (lf 1351104630041640972) (lf 112163071557696) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192783) (lf 7674521149379438624776) (lf 62128917192783) (lf 62128917192783)) (node (lf 3162395) (lf 7453277321781414592534) (lf 3162395) (lf 3162395))) (node (node (lf 84022336846697872777953286) (lf 139648177864728) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 16644915320) (lf 1499191) (lf 1499191)) (node (lf 12913153249393488019486) (lf 7453340364479616499720) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195211) (lf 7674638256163890004000) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 918817895927611416) (lf 8191264189316566958122) (lf 1335431)) (node (lf 12819095703) (lf 1144037461124186140) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1117015860944044118) (lf 13624713411) (lf 13624713411)) (node (lf 1925293) (lf 5903633724897170210836) (lf 1925293) (lf 1925293))) (node (node (lf 81000834017446539126980612) (lf 1008911878707740736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148056197) (lf 98961818452020) (lf 12148056197) (lf 12148056197)) (node (lf 8634058123378647646346) (lf 13557497930) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140204310257855) (lf 936849887495585812) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14161191059) (lf 8412417942723020161048) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 16643981384) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 828750301493461000) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162407) (lf 7453376400973216923670) (lf 3162407) (lf 3162407))) (node (node (lf 1261025489527685140) (lf 139652607705112) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7010591510958326464662) (lf 139652608032832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818512) (lf 5903624713299868942348) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490133) (lf 8781541979780278698016) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 11543085067) (lf 8191246178216592326704) (lf 4630618117)) (node (lf 87046201075363972785569808) (lf 112161729380396) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125908377182403) (lf 1144039664710877280) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411994831) (lf 6493947549655459119124) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385055) (lf 1008918476045942860) (lf 385055) (lf 385055)) (node (lf 8486322024707295297670) (lf 1026940573888315444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980237) (lf 6493884492663606050824) (lf 13758980237) (lf 13758980237)) (node (lf 3514795) (lf 8191264177221939052564) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672337) (lf 131955623329876) (lf 62125695672337) (lf 62125695672337)) (node (lf 186922681532436) (lf 7674584199774221926408) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244337) (lf 7305658335394219212826) (lf 3244337) (lf 3244337))) (node (node (lf 101715631349897) (lf 7822194192156302082076) (lf 101715631349897) (lf 101715631349897)) (node (lf 136902151184565) (lf 139651667558472) (lf 136902151184565) (lf 136902151184565)) (node (lf 15772442819) (lf 7231799293808627335180) (lf 15772442819) (lf 15772442819)) (node (lf 3424613) (lf 891813892295540772) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 1035926879402246196) (lf 936859785516154954) (lf 73735)) (node (lf 7084274890716363292816) (lf 1053954474534076460) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 56630151012419) (lf 111059801817096) (lf 56630151012419) (lf 56630151012419)) (node (lf 202317723467824) (lf 8191075026037589147668) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695903) (lf 125353386082390) (lf 1695903) (lf 1695903)) (node (lf 828759099600830600) (lf 8486367065097252634678) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449862223) (lf 7231790284410349322248) (lf 7449862223) (lf 7449862223)) (node (lf 3260687) (lf 6493992586751244533782) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670533) (lf 136349643374616) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 125359358771296) (lf 12282388643) (lf 12282388643)) (node (lf 15034122392) (lf 8191120055436793167880) (lf 15034122392) (lf 15034122392)) (node (lf 3440961) (lf 8191246166121964421146) (lf 3440961) (lf 3440961))) (node (node (lf 18143888236565) (lf 116558702215196) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372719) (lf 1080976068271849548) (lf 106115691372719) (lf 106115691372719)) (node (lf 196819964190758) (lf 7674566187574735667212) (lf 196819964190758) (lf 196819964190758)) (node (lf 3506545) (lf 7453277330577507614758) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548875) (lf 125353386082315) (lf 8191147095726255112234) (lf 548875)) (node (lf 4228112411) (lf 1053958871506911260) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 1053967671358160980) (lf 106115288670369) (lf 106115288670369)) (node (lf 2040049) (lf 1071957875780075532) (lf 2040049) (lf 2040049))) (node (node (lf 106507) (lf 15033524320) (lf 106507) (lf 106507)) (node (lf 1351717) (lf 9150404814656219037748) (lf 1351717) (lf 1351717)) (node (lf 1486230763086635018) (lf 111061412429856) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 17114783975) (lf 7453250299084138692628) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940553) (lf 1080990363466727526) (lf 14026940553) (lf 14026940553)) (node (lf 11611234445) (lf 125357211287616) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192777) (lf 6125012661583527231496) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293467) (lf 891813891356016662) (lf 3293467) (lf 3293467))) (node (node (lf 100615582834835) (lf 8855355973274968883224) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091763) (lf 17047683192) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202833862863) (lf 7674728314962298044424) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391821) (lf 909828290536620064) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 1008889888475185176) (lf 909828291610361904) (lf 1597579)) (node (lf 1318945) (lf 1117021360918298652) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 17047568470) (lf 14161600707) (lf 14161600707)) (node (lf 1876173) (lf 6493929535256949604372) (lf 1876173) (lf 1876173))) (node (node (lf 112710479126669) (lf 9060401224) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 8486421107193269551156) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 114362363281476) (lf 44535388921869) (lf 44535388921869)) (node (lf 140204243140798) (lf 7453340371076686266388) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013756563) (lf 1144000077459849240) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 123158993305676) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898653840) (lf 7453205256490795139080) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3309863) (lf 8191264178321450680342) (lf 3309863) (lf 3309863))) (node (node (lf 101715094462613) (lf 9150593950447406153752) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 9150593972437638709312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556703776) (lf 7010429357724455305228) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490135) (lf 8781587015776552484896) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 94567060389932) (lf 891817192172601406) (lf 9463472261)) (node (lf 106113677910169) (lf 125355869110316) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276964839618) (lf 1144046262049177700) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 140203773452495) (lf 7453178241490100633620) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187979) (lf 128656551280651) (lf 1187979) (lf 1187979)) (node (lf 1450151) (lf 8855473082258443518004) (lf 1450151) (lf 1450151)) (node (lf 13758931085) (lf 7453115184498247565320) (lf 13758931085) (lf 13758931085)) (node (lf 3227913) (lf 828747003898052630) (lf 3227913) (lf 3227913))) (node (node (lf 99516071190675) (lf 9150395792063801491480) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 15033172054) (lf 11879702701) (lf 11879702701)) (node (lf 14295802005) (lf 7010510420318724866056) (lf 14295802005) (lf 14295802005)) (node (lf 3473717) (lf 7305703371390492999706) (lf 3473717) (lf 3473717))) (node (node (lf 10404098780955983101962) (lf 9150359765465805717532) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526425) (lf 125358956118088) (lf 12953526425) (lf 12953526425)) (node (lf 23891583044) (lf 8781325796003048243212) (lf 23891583044) (lf 23891583044)) (node (lf 3408231) (lf 1071957877390688292) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122439) (lf 1116991672695062580) (lf 1071971072872398928) (lf 1122439)) (node (lf 8265006124671624741008) (lf 8412670155297269645356) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217821735768159698950) (lf 111060070252556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194321) (lf 828752501322055700) (lf 16175194321) (lf 16175194321))) (node (node (lf 1140957193) (lf 123159932829707) (lf 1140957193) (lf 1140957193)) (node (lf 1342097980676988938) (lf 9150503894947532996662) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 16040730831) (lf 8191020976244990836744) (lf 16040730831) (lf 16040730831)) (node (lf 3195157) (lf 7453223278585886048278) (lf 3195157) (lf 3195157))) (node (node (lf 7822122132367603810436) (lf 8265006119719660945432) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 20669964324) (lf 136354475212896) (lf 20669964324) (lf 20669964324)) (node (lf 136354475966616) (lf 7305703361494888349704) (lf 136354475966616) (lf 136354475966616)) (node (lf 3391811) (lf 7453223284083444187168) (lf 3391811) (lf 3391811))) (node (node (lf 1279039888305586188) (lf 131951865233436) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200686117023) (lf 8412724216084984234060) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040911047) (lf 7674584201973245181964) (lf 16040911047) (lf 16040911047)) (node (lf 3424633) (lf 909828290939273254) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645114081869848) (lf 936849888971980842) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 1026906483659030556) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 8855473099850629562452) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442827) (lf 7453376395475658784780) (lf 15772442827) (lf 15772442827))) (node (node (lf 1155211) (lf 1917067) (lf 1155211) (lf 1155211)) (node (lf 10773348923200854310916) (lf 116560312827956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314784459) (lf 111061815083046) (lf 129207314784459) (lf 129207314784459)) (node (lf 2039929) (lf 7305703368091958116372) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 136355146301451) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 14227767368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901283135817486237712) (lf 7231817306008113594376) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244321) (lf 1071957876451164182) (lf 3244321) (lf 3244321))) (node (node (lf 819738705199775878) (lf 8855392002071987912728) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669463) (lf 9150503900445091135552) (lf 135802102669463) (lf 135802102669463)) (node (lf 1144037465621479630) (lf 7674737322161552801800) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178833) (lf 7453340377673756033056) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 1116976279532273688) (lf 7305766433879904206896) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 1144050655263916060) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 17047568602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1957999) (lf 7305586274501646270484) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 126452897726536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10846928735012479320070) (lf 8486457135990288580660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920104460) (lf 122059750096976) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3187075) (lf 7453367392674450538516) (lf 3187075) (lf 3187075))) (node (node (lf 15944596496403) (lf 981879286967664664) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819226795) (lf 136353133035596) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 6125057697579801018376) (lf 14698569923) (lf 14698569923)) (node (lf 3244331) (lf 828750302701420570) (lf 3244331) (lf 3244331))) (node (node (lf 10805780631) (lf 8855464059666025971736) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297269) (lf 8855464081656258527296) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101206689) (lf 7674512144379207122956) (lf 15101206689) (lf 15101206689)) (node (lf 3342687) (lf 828755800930730020) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000375941) (lf 12080734260) (lf 909834889216999492) (lf 10000375941)) (node (lf 123705863938201) (lf 9150449846254446313516) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412670172895966150788) (lf 81372987424776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8855513644349823500462) (lf 6125039689778361270292) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695889) (lf 1008922873824018516) (lf 1695889) (lf 1695889)) (node (lf 11879620745) (lf 105565330604086) (lf 11879620745) (lf 11879620745)) (node (lf 5436465223) (lf 5682263782215928414216) (lf 5436465223) (lf 5436465223)) (node (lf 3178765) (lf 8191048005539336503318) (lf 3178765) (lf 3178765))) (node (node (lf 117110136283283) (lf 112160387203096) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686289) (lf 16643981398) (lf 11879686289) (lf 11879686289)) (node (lf 188022797295638) (lf 7674593206973476683784) (lf 188022797295638) (lf 188022797295638)) (node (lf 3506487) (lf 936849887898239002) (lf 3506487) (lf 3506487))) (node (node (lf 120407194837147) (lf 8412526031313100505116) (lf 120407194837147) (lf 120407194837147)) (node (lf 9150449853405433594008) (lf 128658162090056) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15369789637) (lf 7010456379322219577356) (lf 15369789637) (lf 15369789637)) (node (lf 3244399) (lf 8191237164420267802660) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1122313) (lf 1008906381149601846) (lf 7674737351848366751806) (lf 1122313)) (node (lf 2885984291) (lf 1080958476085805100) (lf 2885984291) (lf 2885984291)) (node (lf 126457193447558) (lf 108861583835156) (lf 126457193447558) (lf 126457193447558)) (node (lf 1974449) (lf 8191093040436098662420) (lf 1974449) (lf 1974449))) (node (node (lf 2214731785) (lf 1026943867054456843) (lf 2214731785) (lf 2214731785)) (node (lf 1053937981860438154) (lf 128657491673142) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14966972615) (lf 6051207670890045292552) (lf 14966972615) (lf 14966972615)) (node (lf 3162391) (lf 7453232285785140805654) (lf 3162391) (lf 3162391))) (node (node (lf 7822230220957885309060) (lf 9150449835259330035736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 131956697071716) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489244874) (lf 855785093397463048) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260743) (lf 7305658338692754096160) (lf 3260743) (lf 3260743))) (node (node (lf 88521223348365) (lf 8412580074508629049372) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019871287591070) (lf 1053967670821290060) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 127008828350631) (lf 7674593209172499939340) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539321) (lf 7453340380972290916390) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 10201653272) (lf 8781505956480817807402) (lf 1335429)) (node (lf 14966595743) (lf 128657491460124) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 1144046260975435860) (lf 5033730115) (lf 5033730115)) (node (lf 1071985919098699946) (lf 8191264172823892541452) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155085) (lf 16644137080) (lf 1155085) (lf 1155085)) (node (lf 125906229436579) (lf 15704948788) (lf 125906229436579) (lf 125906229436579)) (node (lf 129207314768067) (lf 111062486171696) (lf 129207314768067) (lf 129207314768067)) (node (lf 3080313) (lf 855785094202769428) (lf 3080313) (lf 3080313))) (node (node (lf 1812127763) (lf 6346382606463792283672) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 15301640264) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353741) (lf 8191047997842755108872) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178789) (lf 7305793441184017317910) (lf 3178789) (lf 3178789))) (node (node (lf 18143619768341) (lf 1116976278525362200) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 119859653034048) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144037465621381278) (lf 8191264170624869285896) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375445) (lf 8781532972581023940640) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 85770967253020) (lf 7674728336952530599984) (lf 2483101701)) (node (lf 87046200935750735069642768) (lf 9150395803058917769260) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505183301) (lf 8486529217773582450784) (lf 55530505183301) (lf 55530505183301)) (node (lf 140203907735783) (lf 8781325800401094754324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7527046286980775231620) (lf 136347495497739) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282355879) (lf 1008905279020646452) (lf 12282355879) (lf 12282355879)) (node (lf 14027432139) (lf 5903588682303826657288) (lf 14027432139) (lf 14027432139)) (node (lf 3293443) (lf 7674737328758622568468) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 1053936881005592600) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 123159530176596) (lf 16040583343) (lf 16040583343)) (node (lf 22817710148) (lf 7010501413119470108680) (lf 22817710148) (lf 22817710148)) (node (lf 3506477) (lf 7674566195271317061658) (lf 3506477) (lf 3506477))) (node (node (lf 101715631349909) (lf 139653681446936) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639129) (lf 1117021363334217792) (lf 12416639129) (lf 12416639129)) (node (lf 15369789603) (lf 6124994649384040972300) (lf 15369789603) (lf 15369789603)) (node (lf 3473761) (lf 7453277329477995986980) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221666949) (lf 954862086377865268) (lf 909835988728627270) (lf 13221666949)) (node (lf 106113677861009) (lf 7822338316140471222316) (lf 106113677861009) (lf 106113677861009)) (node (lf 56629748359235) (lf 96766150443016) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974385) (lf 7231844334202947633172) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 128657088217099) (lf 1302663) (lf 1302663)) (node (lf 1351817) (lf 125356540198966) (lf 1351817) (lf 1351817)) (node (lf 6375989323) (lf 6272559592575707807752) (lf 6375989323) (lf 6375989323)) (node (lf 3326221) (lf 7453205264187376533526) (lf 3326221) (lf 3326221))) (node (node (lf 99516071190661) (lf 125354526933016) (lf 99516071190661) (lf 99516071190661)) (node (lf 8855301943827497320592) (lf 1917146) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101239449) (lf 828755799051681800) (lf 15101239449) (lf 15101239449)) (node (lf 3277119) (lf 7305793443383040573466) (lf 3277119) (lf 3277119))) (node (node (lf 981871590655615114) (lf 1144013271868014620) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11732417495893667069982) (lf 981901280690208844) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369543845) (lf 828750301761896460) (lf 15369543845) (lf 15369543845)) (node (lf 3408241) (lf 828755801064947750) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760533807327459983364) (lf 1105992) (lf 8191246189211708604484) (lf 79791760533807327459983364)) (node (lf 12013838499) (lf 139652607868972) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 107762206408726) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 7231871355800711905300) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1117015861950873696) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131685) (lf 8855464076158700388406) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 7010438362724686807048) (lf 1712209) (lf 1712209)) (node (lf 3293463) (lf 7453250300183650320406) (lf 3293463) (lf 3293463))) (node (node (lf 47830836387863) (lf 119856968564760) (lf 47830836387863) (lf 47830836387863)) (node (lf 101167217918100) (lf 131956831289446) (lf 101167217918100) (lf 101167217918100)) (node (lf 999919527894007962) (lf 936849886690279432) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424585) (lf 828759099197227040) (lf 3424585) (lf 3424585))) (node (node (lf 86321998758028) (lf 954848888547246108) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356162593) (lf 139653681872972) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711999717) (lf 7453277316283856453644) (lf 16711999717) (lf 16711999717)) (node (lf 3383707) (lf 7453376409769309945894) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 112159246352395) (lf 828759099868315690) (lf 286725)) (node (lf 4228128799) (lf 8855355975473992138780) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 1026940576035799124) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712081637) (lf 909828289194442764) (lf 16712081637) (lf 16712081637))) (node (node (lf 10268778629) (lf 1138774) (lf 8781587036667273412678) (lf 10268778629)) (node (lf 12013887651) (lf 139653681610796) (lf 12013887651) (lf 12013887651)) (node (lf 1477224663142137864) (lf 12349341728) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 135255098540210) (lf 8781397857995132813332) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940557) (lf 1117018060974129252) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292621) (lf 116561118134336) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 8191029983444245594120) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195163) (lf 7674638250666331865110) (lf 3195163) (lf 3195163))) (node (node (lf 84023517438318590189256710) (lf 7822338305145354944536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 2081002) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 7674701293364533772296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244363) (lf 855785095008075808) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 954846692946640920) (lf 8781559999676346351658) (lf 1597575)) (node (lf 14966579351) (lf 8486529180390187106332) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1080989262411497558) (lf 14161584323) (lf 14161584323)) (node (lf 1974501) (lf 6051207677487115059220) (lf 1974501) (lf 1974501))) (node (node (lf 81000834017453136398098442) (lf 1080969472745799744) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15369412773) (lf 139650056912948) (lf 15369412773) (lf 15369412773)) (node (lf 8634058124478159274122) (lf 13960151120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773386943) (lf 999900282278887444) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403111059) (lf 1053928084912439320) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 2080840) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118928) (lf 7010483398720960593928) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3211559) (lf 7674737329858134196246) (lf 3211559) (lf 3211559))) (node (node (lf 1261025489527685128) (lf 8412724187497681911832) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651925158) (lf 8412724209487914467392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556818464) (lf 6124985642184786214924) (lf 193520556818464) (lf 193520556818464)) (node (lf 3539285) (lf 7674755349754201849888) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483200005) (lf 11543863340) (lf 7674755358550294872112) (lf 2483200005)) (node (lf 88521357631641) (lf 116559775957036) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377247941) (lf 1053968771943546980) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411994799) (lf 828747003763834900) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 647199) (lf 1026932874287022156) (lf 647199) (lf 647199)) (node (lf 11879637157) (lf 8486529193584326639668) (lf 11879637157) (lf 11879637157)) (node (lf 14027432133) (lf 828739306377019400) (lf 14027432133) (lf 14027432133)) (node (lf 3547567) (lf 8781559987581718446100) (lf 3547567) (lf 3547567))) (node (node (lf 83418980732527781374738436) (lf 810731500642664472) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215908654132681342992) (lf 136353669906516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916741) (lf 6272640657369000624136) (lf 14295916741) (lf 14295916741)) (node (lf 3309873) (lf 7453232287984164061210) (lf 3309873) (lf 3309873))) (node (node (lf 10805780617) (lf 981879287236100124) (lf 10805780617) (lf 10805780617)) (node (lf 12416622745) (lf 116554004594760) (lf 12416622745) (lf 12416622745)) (node (lf 15772442787) (lf 7305586270103599759372) (lf 15772442787) (lf 15772442787)) (node (lf 3457381) (lf 909828290805055524) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 128654940471307) (lf 999910180299456586) (lf 188423)) (node (lf 8264866511433774596240) (lf 8855355984270085161004) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 56630687883331) (lf 114358336749576) (lf 56630687883331) (lf 56630687883331)) (node (lf 1974511) (lf 6125057704176870785044) (lf 1974511) (lf 1974511))) (node (node (lf 1695919) (lf 126452897726550) (lf 1695919) (lf 1695919)) (node (lf 25841543503907) (lf 1144019870682710070) (lf 25841543503907) (lf 25841543503907)) (node (lf 14027448523) (lf 7305577260705321746440) (lf 14027448523) (lf 14027448523)) (node (lf 3293455) (lf 828752501456273430) (lf 3293455) (lf 3293455))) (node (node (lf 117110136348821) (lf 17046896664) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 126458870415456) (lf 12282388627) (lf 12282388627)) (node (lf 136354475966616) (lf 828759097586614280) (lf 136354475966616) (lf 136354475966616)) (node (lf 3473729) (lf 7674755346455666966554) (lf 3473729) (lf 3473729))) (node (node (lf 18143888236557) (lf 14631010332) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 1117004865827684428) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911075) (lf 8781370831999322030092) (lf 16040911075) (lf 16040911075)) (node (lf 3252619) (lf 7674638259462424887334) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 126452897726475) (lf 882806693443436586) (lf 286739)) (node (lf 6375596059) (lf 8855392004271011168284) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272048) (lf 8855464092651374805076) (lf 106115624272048) (lf 106115624272048)) (node (lf 136355549855972) (lf 7453340366678639755276) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 221195) (lf 15301640199) (lf 221195) (lf 221195)) (node (lf 55528894275619) (lf 1144014372990271540) (lf 55528894275619) (lf 55528894275619)) (node (lf 1486230763019452426) (lf 114359947362336) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17114783927) (lf 828759098391920660) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879587985) (lf 1117019160485757030) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 15705047104) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 6272586614173472079880) (lf 53331750363153) (lf 53331750363153)) (node (lf 3440925) (lf 909828289865531414) (lf 3440925) (lf 3440925))) (node (node (lf 100615985504407) (lf 9150503878454858579992) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957911) (lf 128655745941568) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202833862815) (lf 8191237149027105013768) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440973) (lf 936849888300892192) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335443) (lf 1026904286984699928) (lf 936849889374634032) (lf 1335443)) (node (lf 53330676293663) (lf 139653681479708) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 139654083772502) (lf 15235342531) (lf 15235342531)) (node (lf 1876141) (lf 828744804740546580) (lf 1876141) (lf 1876141))) (node (node (lf 95118293049477) (lf 123154362794056) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239724199971) (lf 9150503893848021368884) (lf 30239724199971) (lf 30239724199971)) (node (lf 42336231399437) (lf 122058944790596) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203706269886) (lf 7674701299961603538964) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14161240211) (lf 6641602569237720039448) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 125358016593996) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 7674566185375712411656) (lf 14698586323) (lf 14698586323)) (node (lf 3326247) (lf 8781559988681230073878) (lf 3326247) (lf 3326247))) (node (node (lf 10268893333) (lf 1144037460855750680) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719541) (lf 1144037463540105280) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321425) (lf 7231790286609372577804) (lf 15101321425) (lf 15101321425)) (node (lf 3162463) (lf 828753601907441700) (lf 3162463) (lf 3162463)))) (node (node (node (lf 10000343173) (lf 1008900880973791243) (lf 909831590682116158) (lf 10000343173)) (node (lf 123708011454623) (lf 15704883244) (lf 123708011454623) (lf 123708011454623)) (node (lf 954875284410613892) (lf 139653682085990) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140203773452463) (lf 7674539170375017906196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187975) (lf 1080976069815566412) (lf 1187975) (lf 1187975)) (node (lf 1515687) (lf 139653681676340) (lf 1515687) (lf 1515687)) (node (lf 936861435992506508) (lf 7674476113383164837896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260681) (lf 7010456384819777716246) (lf 3260681) (lf 3260681))) (node (node (lf 117108257235091) (lf 1144013271599579160) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 15301640278) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112082825364) (lf 7231871349203642138632) (lf 117112082825364) (lf 117112082825364)) (node (lf 3506485) (lf 7453277323980437848090) (lf 3506485) (lf 3506485))) (node (node (lf 10404098780955983101962) (lf 1144008873821437980) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711688377) (lf 131956025983048) (lf 16711688377) (lf 16711688377)) (node (lf 23891583012) (lf 5903651734897633214476) (lf 23891583012) (lf 23891583012)) (node (lf 3424615) (lf 7305766427282834440228) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 12214951990) (lf 1071978769453793374) (lf 1237127)) (node (lf 8265006124671490523280) (lf 8486457131592242069548) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127007486173379) (lf 82473304375316) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175194289) (lf 7305649324896429572116) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214731789) (lf 123159933182048) (lf 2214731789) (lf 2214731789)) (node (lf 1342097980609806346) (lf 1053958873251741750) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 13893198023) (lf 8781316786604770230280) (lf 13893198023) (lf 13893198023)) (node (lf 3227925) (lf 7674584207470803320854) (lf 3227925) (lf 3227925))) (node (node (lf 7822230220957885309074) (lf 8412580072309605793816) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 20669964308) (lf 17047486560) (lf 20669964308) (lf 20669964308)) (node (lf 122610245066907) (lf 7453277314084833198088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162439) (lf 7674584212968361459744) (lf 3162439) (lf 3162439))) (node (node (lf 88521223397525) (lf 136349911810076) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551833775) (lf 1053965471798001740) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040911015) (lf 828753600296828940) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 936849888703545382) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 774702707851493400) (lf 999900283755282474) (lf 1106053)) (node (lf 10805829787) (lf 1080949679992782876) (lf 10805829787) (lf 10805829787)) (node (lf 106115221553312) (lf 1144040763417215060) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772246187) (lf 7674737324360576057356) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269899) (lf 16107044875) (lf 1269899) (lf 1269899)) (node (lf 10773348927598900822020) (lf 14631206964) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439491) (lf 12349423658) (lf 120410416439491) (lf 120410416439491)) (node (lf 3080313) (lf 7453277320681902964756) (lf 3080313) (lf 3080313))) (node (node (lf 1204243) (lf 136355146457208) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 704584) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298487312) (lf 7305604282303086018568) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3277089) (lf 7305766419586253045782) (lf 3277089) (lf 3277089))) (node (node (lf 819742003801809030) (lf 9150539907251877609496) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015642841255) (lf 8412670166292385923136) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008928926708908190) (lf 8191246156226359771144) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211601) (lf 7305793446681575456800) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 139648178380824) (lf 7453340386469849055280) (lf 1089541)) (node (lf 53330676293657) (lf 7822230229749414133804) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 1117024663613931632) (lf 1613893) (lf 1613893)) (node (lf 13503521126143398363182) (lf 7453160227091591118868) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7526974222789667537028) (lf 15704580168) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10847144907794593103878) (lf 8855392017465150701620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495237412451287052) (lf 5460866824533992112136) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3195139) (lf 7674728321559367811092) (lf 3195139) (lf 3195139))) (node (node (lf 29138736029715) (lf 8264916047727113371672) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 17047322700) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 6272631650169745866760) (lf 14698569875) (lf 14698569875)) (node (lf 3260715) (lf 7010483408616565243930) (lf 3260715) (lf 3260715))) (node (node (lf 101715094462601) (lf 1144039659879039000) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 1144039662563393600) (lf 12953526455) (lf 12953526455)) (node (lf 123709957996704) (lf 8191020978444014092300) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375457) (lf 7305676355290286866468) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 98965106786356) (lf 936856486981271620) (lf 11074117765)) (node (lf 106113677893777) (lf 918828887084433452) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276964839556) (lf 82472499068936) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9372026984762365821102) (lf 6493974571253223391252) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1302667) (lf 1008922871206674443) (lf 1302667) (lf 1302667)) (node (lf 1450149) (lf 12214403126) (lf 1450149) (lf 1450149)) (node (lf 6376005711) (lf 5903624711100845686792) (lf 6376005711) (lf 6376005711)) (node (lf 3195149) (lf 8781343815899115896854) (lf 3195149) (lf 3195149))) (node (node (lf 86321931657349) (lf 10201251864) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766673) (lf 2080854) (lf 106114751766673) (lf 106114751766673)) (node (lf 188022327394326) (lf 8191102041038283653128) (lf 188022327394326) (lf 188022327394326)) (node (lf 3522871) (lf 999900282681540634) (lf 3522871) (lf 3522871))) (node (node (lf 120407060603027) (lf 8486313007608072929308) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 17047568456) (lf 1564735) (lf 1564735)) (node (lf 1876165) (lf 7305604284502109274124) (lf 1876165) (lf 1876165)) (node (lf 3285391) (lf 7674737337554715590692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852209157) (lf 1035927978913873974) (lf 7674755366246876266558) (lf 40133852209157)) (node (lf 2886000675) (lf 1116987273641639980) (lf 2886000675) (lf 2886000675)) (node (lf 126457663250566) (lf 114359142055956) (lf 126457663250566) (lf 126457663250566)) (node (lf 16174948529) (lf 6494001592850987663380) (lf 16174948529) (lf 16174948529))) (node (node (lf 3288473609) (lf 1035951068658057312) (lf 3288473609) (lf 3288473609)) (node (lf 1053936882281627786) (lf 1080983769551077430) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714439) (lf 6124994647185017716744) (lf 16040714439) (lf 16040714439)) (node (lf 3211543) (lf 7674593214670058078230) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 1144019868669444120) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 136354743648356) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489244826) (lf 882806691161735176) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293511) (lf 7453232291282698944544) (lf 3293511) (lf 3293511))) (node (node (lf 720662262378037388) (lf 1053947876390469660) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9371810785588483047582) (lf 8855464088253328293964) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 135805189808295) (lf 828755799320117260) (lf 135805189808295) (lf 135805189808295)) (node (lf 3187075) (lf 7305793449980110340134) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 10201686040) (lf 7453376411968333201450) (lf 1597573)) (node (lf 10671579287) (lf 8412724189696705167388) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 1144050659022012500) (lf 5033746499) (lf 5033746499)) (node (lf 1974507) (lf 8191291194421656813580) (lf 1974507) (lf 1974507))) (node (node (lf 42334217805837) (lf 2080907) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148121765) (lf 131953475846196) (lf 12148121765) (lf 12148121765)) (node (lf 8043708269824413548682) (lf 12752191550) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040055) (lf 882806691967041556) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 7084252369413516525592) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 15435874376) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 6051252706886319079432) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195173) (lf 7453367393773962166294) (lf 3195173) (lf 3195173))) (node (node (lf 13745439023113) (lf 139648177979416) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 1026926274868330560) (lf 135802505322663) (lf 135802505322663)) (node (lf 1144036915530023070) (lf 8781559980984648679432) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391829) (lf 7453376406470775062560) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 954848892238331932) (lf 8191237171017337569328) (lf 4630585349)) (node (lf 87046201075363972919820312) (lf 981884785868062764) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 55531042054213) (lf 1053967672163467360) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203907735759) (lf 6051225691885624573972) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 139275) (lf 17046757448) (lf 139275) (lf 139275)) (node (lf 15503581351) (lf 1080962874132316212) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082829) (lf 6051162634893771505672) (lf 114912724082829) (lf 114912724082829)) (node (lf 3318163) (lf 8191246162823429537812) (lf 3318163) (lf 3318163))) (node (node (lf 46731190542357) (lf 8855211858086892765208) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (node (lf 22817710100) (lf 7231862342004387381256) (lf 22817710100) (lf 22817710100)) (node (lf 3522861) (lf 8781370839695903424538) (lf 3522861) (lf 3522861))) (node (node (lf 10805780629) (lf 1144046256948903960) (lf 10805780629) (lf 10805780629)) (node (lf 16711622839) (lf 139653681774656) (lf 16711622839) (lf 16711622839)) (node (lf 15772475619) (lf 6272568601973985820684) (lf 15772475619) (lf 15772475619)) (node (lf 3490145) (lf 7674638258362913259556) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 98965106901044) (lf 936857586492899398) (lf 13221798021)) (node (lf 123705863905425) (lf 918828887755554860) (lf 123705863905425) (lf 123705863905425)) (node (lf 47834058006599) (lf 12349145096) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856716849) (lf 7305631310497920057364) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433735) (lf 1080980467862077524) (lf 1433735) (lf 1433735)) (node (lf 1515697) (lf 15704965174) (lf 1515697) (lf 1515697)) (node (lf 7449731147) (lf 6493920521460625080328) (lf 7449731147) (lf 7449731147)) (node (lf 3162383) (lf 7674566193072293806102) (lf 3162383) (lf 3162383))) (node (node (lf 117108257235077) (lf 126454038577176) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 16107913328) (lf 12282405043) (lf 12282405043)) (node (lf 16711852185) (lf 7231889363602151653384) (lf 16711852185) (lf 16711852185)) (node (lf 3309887) (lf 7453367395972985421850) (lf 3309887) (lf 3309887))) (node (node (lf 981870491076804746) (lf 819740898920677404) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1432179870104141854) (lf 8412670172889455689804) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1892455) (lf 7010483400919983849484) (lf 1892455) (lf 1892455)) (node (lf 3441009) (lf 7453250308979743342630) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205138888510980100) (lf 589835) (lf 8191291225207982391364) (lf 9740205138888510980100)) (node (lf 15235063971) (lf 8855446056262632734764) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 111060741341206) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023603) (lf 7305658332095684329492) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 139653010219104) (lf 5436219409) (lf 5436219409)) (node (lf 26941055131661) (lf 1080992565644099638) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523156041) (lf 7231799291609604079624) (lf 44535523156041) (lf 44535523156041)) (node (lf 3408153) (lf 828759098526138390) (lf 3408153) (lf 3408153))) (node (node (lf 47832447000599) (lf 1008889885857742872) (lf 47832447000599) (lf 47832447000599)) (node (lf 828761849185206420) (lf 136354877866086) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 999900281473581064) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 7231916398394055458848) (lf 3457353) (lf 3457353))) (node (node (lf 87971467526284) (lf 85767678918684) (lf 87971467526284) (lf 87971467526284)) (node (lf 175926223028272) (lf 1144046260438564940) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 7674638245168773726220) (lf 1892581) (lf 1892581)) (node (lf 83571943604235) (lf 7674737338654227218470) (lf 83571943604235) (lf 83571943604235)))))) (node (node (node (node (node (lf 548869) (lf 9060401163) (lf 7305703380186586021930) (lf 548869)) (node (lf 6375612447) (lf 9150503880653881835548) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 128657491918932) (lf 106115691389089) (lf 106115691389089)) (node (lf 1974501) (lf 936849886958714892) (lf 1974501) (lf 1974501))) (node (node (lf 10268844169) (lf 1785995) (lf 8191291228506517274698) (lf 10268844169)) (node (lf 15235113123) (lf 9150666019036560490540) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 107762877497376) (lf 1663051) (lf 1663051)) (node (lf 17114800375) (lf 6494019607249497178132) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715081) (lf 1117018059967332363) (lf 10805715081) (lf 10805715081)) (node (lf 95119232770189) (lf 12885606464) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 8781325793804024987656) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244315) (lf 855785094336987158) (lf 3244315) (lf 3244315))) (node (node (lf 84023517546408279848181766) (lf 8265060162915189489688) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 170428463505446) (lf 136355548954736) (lf 170428463505446) (lf 170428463505446)) (node (lf 140202833862875) (lf 7305793433487435923464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293515) (lf 882806692772347936) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204363) (lf 954846693215076376) (lf 882806693846089776) (lf 1204363)) (node (lf 14966841503) (lf 8855464061865049227292) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 139653278367830) (lf 15235326147) (lf 15235326147)) (node (lf 1974477) (lf 6124994653782087483412) (lf 1974477) (lf 1974477))) (node (node (lf 86321394720901) (lf 112159246352456) (lf 86321394720901) (lf 86321394720901)) (node (lf 125906229436549) (lf 918833285802065972) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 111063425695806) (lf 1679437) (lf 1679437)) (node (lf 140204243271902) (lf 1071957876316946452) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12013723795) (lf 8855139800492854706200) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 116561923440716) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906966672) (lf 7231844327605877866504) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227943) (lf 8191246163922941165590) (lf 3227943) (lf 3227943))) (node (node (lf 1261025489527668744) (lf 1053965468308340760) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653869361651925142) (lf 8486511185782886891584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457250336) (lf 6493920523659648335884) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359063) (lf 8191264183819008819232) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 94562832187403) (lf 8191291214212866113584) (lf 4630683653)) (node (lf 106113677910173) (lf 14631141420) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289221) (lf 1144040764490956900) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203773485263) (lf 7010456383720266088468) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 647215) (lf 1026932871938015243) (lf 647215) (lf 647215)) (node (lf 1368229) (lf 8855464075059188760628) (lf 1368229) (lf 1368229)) (node (lf 114912724033677) (lf 7231754255613330292744) (lf 114912724033677) (lf 114912724033677)) (node (lf 3178761) (lf 8191291198819703324692) (lf 3178761) (lf 3178761))) (node (node (lf 83418980840614172431630340) (lf 8412526029114077249560) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124826914795126800) (lf 17047388244) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916693) (lf 6494001586253917896712) (lf 14295916693) (lf 14295916693)) (node (lf 3391797) (lf 7453250302382673575962) (lf 3391797) (lf 3391797))) (node (node (lf 12416458905) (lf 8486276978811053899804) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 128657088217160) (lf 16711622837) (lf 16711622837)) (node (lf 8634112179769926238370) (lf 7453160222693544607756) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506533) (lf 936849888569327652) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 1080962875676033076) (lf 1071967774337515594) (lf 319495)) (node (lf 8265006124671624773784) (lf 9150503889449974857772) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98530627489893313900199942) (lf 81373255860236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194321) (lf 6272631656766815633428) (lf 16175194321) (lf 16175194321))) (node (node (lf 7600842271574581133446) (lf 131950455947350) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 10994466657705893576714) (lf 954863182198407222) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448519) (lf 7453151213295266594824) (lf 14027448519) (lf 14027448519)) (node (lf 3326223) (lf 7231862349700968775702) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283269) (lf 7527136356769936703512) (lf 117110136283269) (lf 117110136283269)) (node (lf 819754100241744018) (lf 15705309280) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16644735128) (lf 7010555456314998652936) (lf 16644735128) (lf 16644735128)) (node (lf 3522881) (lf 8191264180520473935898) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 125354795368476) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117047) (lf 128657491853388) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007367) (lf 828752500785184780) (lf 15504007367) (lf 15504007367)) (node (lf 3375481) (lf 882806693175001126) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548883) (lf 15704580107) (lf 891813892698193962) (lf 548883)) (node (lf 4228112407) (lf 9150539909450900865052) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272032) (lf 1144039663905570900) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040943819) (lf 7674701295563557027852) (lf 16040943819) (lf 16040943819))) (node (node (lf 352267) (lf 15301640203) (lf 352267) (lf 352267)) (node (lf 55528894341157) (lf 12080185396) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 111061680865316) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781943) (lf 7010555462912068419604) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027071633) (lf 131957099913328) (lf 14027071633) (lf 14027071633)) (node (lf 11879686285) (lf 17047224384) (lf 11879686285) (lf 11879686285)) (node (lf 62127843385361) (lf 828747002958528520) (lf 62127843385361) (lf 62127843385361)) (node (lf 3178785) (lf 936849887629803542) (lf 3178785) (lf 3178785))) (node (node (lf 6715326495144419672198) (lf 8412670144302153367576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 7822338327135587500096) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202699612367) (lf 8781532959386884407304) (lf 140202699612367) (lf 140202699612367)) (node (lf 3490125) (lf 999900283084193824) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 1035911486239457304) (lf 999900284157935664) (lf 1597587)) (node (lf 35736342732825) (lf 9150666010240467468316) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 1035951074228093024) (lf 14161633475) (lf 14161633475)) (node (lf 1679533) (lf 7010438369321756573716) (lf 1679533) (lf 1679533))) (node (node (lf 112710479093893) (lf 125353386082376) (lf 112710479093893) (lf 112710479093893)) (node (lf 56628540137507) (lf 1144026467618357300) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388872717) (lf 114362497499206) (lf 44535388872717) (lf 44535388872717)) (node (lf 1148553160883421374) (lf 8191210134026410508308) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7748434236364146507923) (lf 7822194189957278826520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 15705145420) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 8191075019440519381000) (lf 14295916739) (lf 14295916739)) (node (lf 3162411) (lf 8191291199919214952470) (lf 3162411) (lf 3162411))) (node (node (lf 88520954929289) (lf 8486529178191163850776) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639157) (lf 8486529200181396406336) (lf 12416639157) (lf 12416639157)) (node (lf 15101321377) (lf 7305577262904345001996) (lf 15101321377) (lf 15101321377)) (node (lf 3277151) (lf 7305658340891777351716) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074084997) (lf 128654403534859) (lf 1071961177267748926) (lf 11074084997)) (node (lf 88521223381137) (lf 136350985551916) (lf 88521223381137) (lf 88521223381137)) (node (lf 1026932878448541828) (lf 139654084771952) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9372026984762366017742) (lf 8191048004439824875540) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302673) (lf 1080976070084001868) (lf 1302673) (lf 1302673)) (node (lf 1368201) (lf 1144046258827952180) (lf 1368201) (lf 1368201)) (node (lf 1695823) (lf 8190984947447971807240) (lf 1695823) (lf 1695823)) (node (lf 3293449) (lf 7305604289999667413014) (lf 3293449) (lf 3293449))) (node (node (lf 99516339626131) (lf 1144014371111223320) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 15435874390) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 7305658325498614562824) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522869) (lf 891813891624452122) (lf 3522869) (lf 3522869))) (node (node (lf 1270031589472165898) (lf 98966515908636) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 136902151184537) (lf 17047437384) (lf 136902151184537) (lf 136902151184537)) (node (lf 195719848296484) (lf 6272586616372495335436) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457383) (lf 7453340379872779288612) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 100064618414134) (lf 7453367415764194721854) (lf 1368199)) (node (lf 1335331) (lf 1053958872580653100) (lf 1335331) (lf 1335331)) (node (lf 113263053914246) (lf 84672327663636) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507191877809) (lf 7453223277486374420500) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473613) (lf 15705260043) (lf 3288473613) (lf 3288473613)) (node (lf 783720904639398026) (lf 1008926175513018422) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 5682272789415183171592) (lf 14966972619) (lf 14966972619)) (node (lf 3277077) (lf 7231871356900223533078) (lf 3277077) (lf 3277077))) (node (node (lf 7822230218758660702340) (lf 1053947876122034200) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 169328347742228) (lf 126459138850916) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 7674638242969750470664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211591) (lf 828753601639006240) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397517) (lf 17046929436) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551833759) (lf 9150593979034708475980) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577781959) (lf 7305658327697637818380) (lf 16577781959) (lf 16577781959)) (node (lf 3473785) (lf 999900283486847014) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 810731505138958360) (lf 1071957877793341482) (lf 1138821)) (node (lf 10805829783) (lf 1116978477548617756) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 1080992567657365588) (lf 1597507) (lf 1597507)) (node (lf 131407411962059) (lf 8191246158425383026700) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1400971) (lf 16107266160) (lf 1400971) (lf 1400971)) (node (lf 11611185315) (lf 123157382692916) (lf 11611185315) (lf 11611185315)) (node (lf 129206509461699) (lf 111062083518506) (lf 129206509461699) (lf 129206509461699)) (node (lf 3080313) (lf 7674638249566820237332) (lf 3080313) (lf 3080313))) (node (node (lf 1543675923) (lf 1117024658043895920) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 1785928) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 7453178234893030866952) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293473) (lf 7453340372176197894166) (lf 3293473) (lf 3293473))) (node (node (lf 819742003734659206) (lf 1144030863785885720) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 1053958873922830400) (lf 105015642841239) (lf 105015642841239)) (node (lf 1144037465621479582) (lf 8781541966586139164680) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244369) (lf 7674728328156437577760) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 810733704162213916) (lf 7305793455477668479024) (lf 872488965)) (node (lf 53330676293649) (lf 8412526040109193527340) (lf 53330676293649) (lf 53330676293649)) (node (lf 42336097181763) (lf 139654084640880) (lf 42336097181763) (lf 42336097181763)) (node (lf 13503521126143398363182) (lf 7674521155976508391444) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7527046280383705464964) (lf 15704064011) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10847144912193109417990) (lf 9150539922645040398388) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920055308) (lf 5534653800828964536328) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3227907) (lf 8191237155624174780436) (lf 3227907) (lf 3227907))) (node (node (lf 29139004465171) (lf 8412490000317058220056) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226791) (lf 14227783764) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 6493992579054663139336) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3309867) (lf 7305631313796454940698) (lf 3309867) (lf 3309867))) (node (node (lf 10268893321) (lf 1144040759390683160) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719513) (lf 8855473088855513284672) (lf 106115288719513) (lf 106115288719513)) (node (lf 15772459235) (lf 5903633720499123699724) (lf 15772459235) (lf 15772459235)) (node (lf 3408225) (lf 7453250307880231714852) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 98960878764043) (lf 999906881764573252) (lf 13221601413)) (node (lf 123705863938193) (lf 128654403764268) (lf 123705863938193) (lf 123705863938193)) (node (lf 43435608825923) (lf 87970057289736) (lf 43435608825923) (lf 43435608825923)) (node (lf 9372026984762097385646) (lf 828750302298767380) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433739) (lf 1026937272333533268) (lf 1433739) (lf 1433739)) (node (lf 12416491657) (lf 14631223350) (lf 12416491657) (lf 12416491657)) (node (lf 7449747535) (lf 6051198663690790535176) (lf 7449747535) (lf 7449747535)) (node (lf 3244301) (lf 828750302432985110) (lf 3244301) (lf 3244301))) (node (node (lf 99516339658901) (lf 14630977560) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460881) (lf 15034171488) (lf 12953460881) (lf 12953460881)) (node (lf 1540282755446259734) (lf 8781397851398063046664) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 3211583) (lf 7453340374375221149722) (lf 3211583) (lf 3211583))) (node (node (lf 711654513434574986) (lf 8855247889082935050268) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356211759) (lf 139654083772488) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876133) (lf 7453178237092054122508) (lf 1876133) (lf 1876133)) (node (lf 3309935) (lf 8191246171619522560036) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40133852274697) (lf 1080963975187660854) (lf 8191264200311683235902) (lf 40133852274697)) (node (lf 11208532131) (lf 139649520156716) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 87970996813846) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16174948529) (lf 828753600833699860) (lf 16174948529) (lf 16174948529))) (node (node (lf 5435957257) (lf 128657893621771) (lf 5435957257) (lf 5435957257)) (node (lf 1053937981793255562) (lf 139652607950902) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040845519) (lf 6493929528659879837704) (lf 16040845519) (lf 16040845519)) (node (lf 3227927) (lf 6494019608349008805910) (lf 3227927) (lf 3227927))) (node (node (lf 47830433718291) (lf 918817891968155672) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973625493) (lf 17047519332) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489179290) (lf 891813890416492552) (lf 122060489179290) (lf 122060489179290)) (node (lf 3342663) (lf 7674593220167616217120) (lf 3342663) (lf 3342663))) (node (node (lf 87971467575444) (lf 9150449837458353291292) (lf 87971467575444) (lf 87971467575444)) (node (lf 1144019320927797406) (lf 9150611993433217990732) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9076870067985174806694) (lf 7453250294686092181516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3219847) (lf 7674728331454972461094) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 864774700399067160) (lf 7674737340853250474026) (lf 1138823)) (node (lf 12819095707) (lf 1053965468576776220) (lf 12819095707) (lf 12819095707)) (node (lf 1450199766641705027) (lf 123159932829782) (lf 1450199766641705027) (lf 1450199766641705027)) (node (lf 1925349) (lf 8781587004781436207116) (lf 1925349) (lf 1925349))) (node (node (lf 80999653353768227677749252) (lf 105562176667712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185285) (lf 136351522422836) (lf 11611185285) (lf 11611185285)) (node (lf 8634004080183119200394) (lf 13154844740) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2039993) (lf 891813891221798932) (lf 2039993) (lf 2039993))) (node (node (lf 10403094675) (lf 702645109585575960) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 1917000) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 6125039683181291503624) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227941) (lf 7674728322658879438870) (lf 3227941) (lf 3227941))) (node (node (lf 18143619768329) (lf 1026940572009267224) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 1080969471202082880) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 8191291192222633558024) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 7674737335355692335136) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409392645) (lf 85770967367708) (lf 7453376415266868084784) (lf 1409392645)) (node (lf 87046201075363972919820304) (lf 8855256905078282829868) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 8855464099248444571744) (lf 55531042086981) (lf 55531042086981)) (node (lf 140203907735727) (lf 6125012668180596998164) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 253969) (lf 112159246434380) (lf 253969) (lf 253969)) (node (lf 15503646887) (lf 1116991671688151092) (lf 15503646887) (lf 15503646887)) (node (lf 13758980293) (lf 6124949611188743929864) (lf 13758980293) (lf 13758980293)) (node (lf 3350935) (lf 8781541973183208931348) (lf 3350935) (lf 3350935))) (node (node (lf 46732801155093) (lf 9150359763266782461976) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688749) (lf 126458065109076) (lf 62125695688749) (lf 62125695688749)) (node (lf 186922681532436) (lf 7305649318299359805448) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178801) (lf 828752501724708890) (lf 3178801) (lf 3178801))) (node (node (lf 10268876937) (lf 6641602571436743295004) (lf 10268876937) (lf 10268876937)) (node (lf 12953526453) (lf 119860458258504) (lf 12953526453) (lf 12953526453)) (node (lf 15504007363) (lf 6493929530858903093260) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 855785095276511268) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 1008905281637974068) (lf 999907981276201030) (lf 7231862348606289805445)) (node (lf 123708011454617) (lf 8265060173910305767468) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630151028807) (lf 107761266884616) (lf 56630151028807) (lf 56630151028807)) (node (lf 202317723713616) (lf 7453205263087864905748) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695879) (lf 14630838358) (lf 1695879) (lf 1695879)) (node (lf 1450121) (lf 136351656640566) (lf 1450121) (lf 1450121)) (node (lf 6375989319) (lf 828743704423596040) (lf 6375989319) (lf 6375989319)) (node (lf 3211535) (lf 8781370837496880168982) (lf 3211535) (lf 3211535))) (node (node (lf 117110136316053) (lf 15704719384) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 16644784248) (lf 12148170915) (lf 12148170915)) (node (lf 16711950489) (lf 7305676339897124077576) (lf 16711950489) (lf 16711950489)) (node (lf 3350935) (lf 7453376403172240179226) (lf 3350935) (lf 3350935))) (node (node (lf 981871590588432522) (lf 10469572636) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11732417495893667069982) (lf 1053958874728136780) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808136231) (lf 7305631306099873546252) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457393) (lf 828759099599880230) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205143286557491204) (lf 1138760) (lf 7674755370644922777670) (lf 9740205143286557491204)) (node (lf 11476983971) (lf 9150593961442522431532) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 114359276273686) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 7453232284685629177876) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 1035953267681312868) (lf 9731940489) (lf 9731940489)) (node (lf 24741897609229) (lf 1144046258962169910) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 7305586267904576503816) (lf 53331750412361) (lf 53331750412361)) (node (lf 3490073) (lf 7231916392896497319958) (lf 3490073) (lf 3490073))) (node (node (lf 47832446984211) (lf 1026904284635660312) (lf 47832446984211) (lf 47832446984211)) (node (lf 99517749035156) (lf 17047535718) (lf 99517749035156) (lf 99517749035156)) (node (lf 12913153249393488019486) (lf 1071957875511640072) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490121) (lf 7305703374689027883040) (lf 3490121) (lf 3490121))) (node (node (lf 1302559) (lf 119857237000220) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 1026937269984608340) (lf 175926223028256) (lf 175926223028256)) (node (lf 16712081639) (lf 855785093665898508) (lf 16712081639) (lf 16712081639)) (node (lf 100064618266635) (lf 8191246172719034187814) (lf 100064618266635) (lf 100064618266635)))))))
set_option maxRecDepth 524288 in
private def p33511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43a417e913f05d528f657b857715e62b848f08af50682188c51e51e18c721ab28eed1dd1e8a0e1476851dd811a082c8ee91df9fc63f747798df10636046c17e81d105d645ee8bd8708a3bb082c0468067064a0e147818d011df6371c07a8275006e0bf417687330e621cdc3f287f70f621b2c36f87410db201e403e80c9068e0d1404f80a3045e133c32d8501094e3b6c794810f0a4946267a8904d23b646247f5475d8f621d723acc32500ce082c1ed875921d146261928067041602348088f0d02361cae87481d123121caa3acc7270fca1d6257bc57715ed476e7f591d9870a3c323c4c75f0f11475e3fa8702a2eb0c6407790e905fa45d28eac08b01de0c04020809e8d77004c35d872aa3a7045c0cd8182a3a300bc00c8450a217442c17651cf89e617da8e6c30101de1cfa8e5c067056947260358088a38f03f426a80c88dc71b8c06451c58222139c07351c3822213a407351a58026469436b47238e46028a8e0c34f01cd1bbe3ea86eea37f067403c476d8eda1b1a8dec1e104c546ee1dd83a4a373129c29251b7883a1232512ca25019146d618f90e88f071fdc3c144a18132128288fc0c9223e06128d9c39b07ed129604c84a4a36311fc28851af870a43ea8d6c2ed001a072a8d5c037014546a68aa8732a34f1e4c28946e78dce03228d2c7e50d6d468e06486dd0fea1b1c03e51a180c6067c0c2519f8dba0322876d0ed056945d604f91750e55466e031919a88df1084237519d80c602028cdc03b00f146660cf80f3063243ea8cbc063222d44ae1fd8348a1f7018c89587b10e560acc006800521f544ae03186cf0df644aa512ca25056d1d6e3ea875aa32b1ec439b4279812e09e28c9c11d231d46460728528a31f01b41128190a31b082c046918ca2bf04748af47778ebe1dda8c6c3db0396462e3ae91898f621c2a391c7230191461e36f80c8a30b45c42015183a2ae08e28c0d1550dad45fe08d8182a2fb0cb41f942e7811e0b9a8bdc7d50e6945e604f91778e6e45d63d886d8a2e7024c081830d228545c63f587628d671acc3cc4a0ba2e204ec09f8a0aa2e326440a189248d771ec435d5101a20208fa361c6c30f4545be29585a48fd71fb43f546e58dca03223cec7f90f3942f639790bd068945b61da840c858b0b141d2516b84b210428b4c2d50819459e20a916582021d52375c6eb0fee1b228b1c4eb01cd458607f86bea2bf01b4111838f031d070e0e18407020e098a885c0c922161cc28aec7f50e5d456e0cf8078a2b31f9439351578e2645563f286caa28f019c8a35153833e08e28a8c0650192447c0c4514f821e45362d9826aa297038c1fb514986d643968728696a24f1cc48938346837301340dc5147807201e236ac7f70da94516082914380aa02ca8a0c08f00ce09d489882e9227f1c9488ec7f70e61289688e872693ab096420a49c780ce44c2391c6dd0fea1b4a35fc093009602ca35ec9c713aa0a3c51246b381921afc37340078e461cac35986bd0d8e1dd4003513d8dc20322003c00700f944ee06484690dc21dc63f28770a273088c89bc06d071e065289ac723226144ce39587b10ee944c613a82b4a25f10742a7846aa25b046c88d512b80f2000c0c15129813e0d1436a91278fee1d02892c09909ca039a891d11f0191446e88d80c8a2431f9437b511f8dee44763f286e0a2371b8c85a81828e8b1af43a24007800e11a23aac09303e61d52379c7f50de54466032803b01e6067c88bc07921cf032487386c6a22b1f5438450f7a1ee1c8a889c209030544463fa8722a21f1fdc382427984f20bda886c4ef0b391db63fa876ca2171fdc36f510988120fca883c70f0475440e07c9102a20b1c8c3fa870ea20708e4880c0c921ce1c3a0edc09503b543fe1fb832d082943f608e818e8df31be43ea8728a1f7060c03c90f98de643de3fa86c6a1eb1c44879c7f70dd543ae04b90eaa1e31af439550ef81f608e2876c72b01921af437250eb86660bca874c27505651cfe1a280c90e7e439e3fa86dc8fbf0b5420a475580a602ca360c6c10fbd077e04a81de8d8b038c1f942838d8a1d52140c28105061a12361c6c30fe143963f487478ff21d1a871c4610aa143861ae837aa1bf089c1f990dd81ca166a86dc27b006543662d287fb8f721e7c29e47518ff61d4286bc24f02b207da86ac17d07111c36386879f8fda1e7a869c6870d511bfe36186fe8f371e6c3d3c7fb0f4d43468668684a19f1c343a4c7ed0e914336016802f0b8d02ae055825703f1432e12a80ab03f143260be8552a18f0ccc17750c58d2a168c295c7eb0fda1ee2290c52101a614aa861c019005e1132860c3bf06f142fe1a38723217b1fd439f50bb81a6038c13250b980e211ba0dcc06b020e06e404450b78ee642d63ea86f884fb036406f803284f709ec13e8684a16701c4276846ea16306ec1bb8168a15f1a7c0e3856aa15b13dc0734537824614da855c4e92153086c2ca50a7820e01ac0e280888f5b1fd43d6426d823a05aa133c26d019e099a852c4e90a51428e0708268a14304341ad509f8d0e1a2c306509b8132108c84d509d89ce165e038842108e1164e2cb80e30b25426e25c84e509394266153829b0065425e13f82eea12b1a5c2e690938fd21f063fc87c0a12304b40ec508f8a5e14c4019508d8682198a845c27f06620b0a844c4610901) (ReplayFast.packedGroup 6 0x3ce436e8e4b03563d421eec275011e0c6c036820b226a0bb439887f70eae42ac0d583dd1f1542ae105831b216141c618d8d511e8a3dd407a820b07f61bdc73f81ab1fd51cbe03690ab217a345c79c86dd20e2392a36ec3fb040a03d413a8067011e0c6c04981a1228e1b1c36587f50fca1b7439787130e8603241748241047244ac17c82fb0a0607847a091451ec942f6036913520e242f289ac31b011e09d417687310fee1b7c39987e50e4e1b2c35b820b00ce046438181e31a5603d401c80c92262004c03e84cf0bba105c22d84711f3942f618d808f04ea0bb439887f70eae082c858ce5f07bb0fec1ee50ab863601b46a88f451eea03d410583fb0dee39fc838c11d03251bde0d081e30dee08e257ac08f063602240408af504ea28f40cc81b1035241bc3f2873305d941be3658d791d42406607a91469bc309d4033808f0e661cc43f287f70d6e1b2c39386df002601f489880c908b6177426784711ebd06d608080930e0607840da4af5810228f4579c1b11fd528f610b819580da0652370c10108ef024c0dac0b50c5e02ca044c0890369073e0468115023a072c0f38e94836b0b84815408981021b8423b831b011e09d404481cf036a375c79c82fd0eb30ba439887f70e821d620dac275063606d47028f8b01de0bf40f28a3c8d7f045408e87030d7e07940f18db08d7f37840f38e5e836b09d40da82fd05f60b5c6f441b5836a0c6c04782ed0e621fdc3a087330fca1c7c3ac8de101de28f40f386bf009a397a51ec08f05da1cdc3d886d90e06000c04f475986361d6235fc1e11bc2079c72f811d02d20da41bb8f6b00820a420e7c1cf05c23d420e7c275011e0c6c10582ed0e6e1ec438581cf01fe078435f82f905c21cc43fb874106363e2c3acc0f907f60d12382c2e90e621cdc3fb87b10e821b641a2809f07f246f2381c08f04161d640e546e19fba02247ba83fb01f20c6c3708fea8def023c38a87110faa1fdc39a870523591b8604782d71f6209cc17d81afa17a0bb2044c06d042e06bc0c78019011111be8bc82ea811301b40d7810701110206040846f05c24132237c46f1e9a3f8c8048f030416046c192827508ad11be0e8846f08ef0b84808446f84ea023c18d82ed0e661f943938067063643a417091da886f082c033838522fd0ad62d890aa83a30b847f54081886e07447f990351eae40646c18f17209a082407a8275011a0c6403387031f26067c37b81e103c63aac15a914105d2177439987310fca1fdc36586df0e8201e404080c9068e00f422f8af4856b067c07a82750632019c04982f905f63f3c02a80b301760334069810506ee41d415a87e50dc2032426990710eaa019c23784770d8e17743fa91348eab00c4384c62b055111be03c803d08de41ba15ac19f00ce1b2c3938081056a11f42ee847520e11c1e8e384d50b421b743fa870f0f2609041a085148def067c08d8209011a019c0e687070e0a1f943fb86cb0dee1c9c36f871100f202048d082b5019208ec01e845d0bba13fc5794703841203d413a808d0632019c08087030332067475581f30eaa1cac17c907705d21cc43fb86df0e82471c1a2907507f216cc13347038236082407a8275011a0c64033870322820ba42ee87330e621cdc3f287f70f621b2c37b86df0e16451c8cd80790102061406481cd1d563f3c01a845d099e07848589071004200bc2384703820203d4046809305f20bec8b28fcf1d5601548a380b30d8e07843fa87030399115e0468a3c83a310dc22b8fe31fba35447a28ef3011e082c08d870903a1450e047809305da0bac13982f922863ec2384c0f500c6023c18d87070e121f943ea86cb0e6a0bb4175800505f246fc8ad8f74a37f018c8b291bf1cfd2b4e08d820b011e0c6c56981d0a3cb1d741f04ad380c6023c38387090fca1f5437b873522fe0bac0cf819d05f23dd48b28e7e88af10dc033832508ae476c1c28ed11e06340477d808d041609d417687330e6e1f943d886cb0e3e1c2c56951e3811a07840f981cb023238d287dc5b30a512b4e07a808d03a2073c08a80030232078403c8e350332014c0b4836906ee3bac17d829088af0c9403384571a2e3d347a38ed101ea023c13a820f233243a487d8f390e4e06743f28e4b0e66459417c82e888af0c94033808d08ae082c19290091df635848cc80f51ef243ec0808199033a3a2c0f98ad30e57086c2d78264886f1cac21b51df8b5e099a8eed03f231301c423b445784ea0bb439987e50e4e43a221bcff3206a3d5c80c8d831e2e38340338319011a09d407a8209023600dc17e82e922821ccc39887370bba1f943fb87b10d6e1b2c36f87410db2004c03e80c9068e028c21b845715eb1404579d06f20e2427483a472ba3ba1cac7a28f4d1bae3d1c033832501162bca395d1dd2312023410591df04160234192872b20123c0c13a811b147b07443acd17b05d91cae192820b0e560fe451e80f50eb22bd48cc90fb1ef2066456985af23171a7c2b4513f8b5e086c2cd4af7a176166a569c57715ad28f6105808d1a020f6c08d918b03a11cae51e8ad3064a019c105808d07f62bd408d872b1ac237dc7bc80f521f600dc10d81990b5e099c13581e1021e073481087070e0a1c0c3f287f70fea1b2c36f86d300fa032427e80a08e570c94033820b011a1caa57ac32500ce023477d8dc715e7)) (q (ReplayFast.packedGroup 6 0x8640808199080e098c0f98275062e107c363911122ba0acc173838305f639bc0ce81951dd5107e10c81010332101c13181f304d616cc0cc80f50b2e046401c819d00fa32c423f841f05f644dc775441f84ea019c18b808f0f560b9c81a87330d6e116c32e85e1083e1f2a2cbc0f504ea39bc76082fb00761eac81a807d0bba197423f847d1d8a3acc75c84f50b2d1bde37b81c719451bde37b8ca29cff03d418b82fb1cfd1bde0808219080e098c0f986f7216543a636390c7a2ba0bb237bc1010ded42ce85982fb191d42ce07a8275062e39fc1738e6f0e66455480c509786761a9a848c311016d422e0f081cca0df132405b5035862e449c1734fb19f62318a815c6a506760fd27f9c4a30df2127a7dbc33b07e13ec61708ca29eeb17642284f45a2aa01e2779c105098e02da384c05302d202ec01687089cff09cc01d8e1385ce46a403c4dfb808209cc6fbc09f22ee0b9a6f8c08f05f609cc0d74de1a1f201e2653c427084a1a1257ac0550622132c05b493b85f202ca37bc05506221bdc05b862112760d044b746f780aa0c4405b86270c4226e20e8c07921f2127a040c08103a21bdc804903504ea0c841754af383ce1f92569c3190fc303bc02083010fc11bde37b8c96944b043c29147f9a1ce40623fbc11d03211fd616c8fb68fdb132429246e180a607cc370475785da44743ab42eb87060baa3f2c1190e050f8619083e08757456415943a3874619f41d54755856e44cc23446f783a20c64040838307c309d4175c4a30e4a447417641d181020e0c7a28ff31fba3f8c190820b03a237c417e82eb0e6a1d6c1f041d19e8a3fcc1058fdd06423f8c0408383012607446a880f515a63bcc03687e51eea0fec1ed86f70eae39fc88e8053023a0bb4175826f001a09cc17c8033231a3ec40f080bb0eaa0ddc7f547e59e8a2b4c7798af31e8a2b4c779821704161fb43f281f31cfd1f967a2820b15a63bcc10b87e50fdb0404190826322860fe439a875b07b51f967a2811904160c840f081cd23ca1c2a383c0fd0e0d1bde10086f6835f0c5c0d74755803a1d523f0c08b22511f6604591748faf022c8e6472381161c8a3eac06721d91f460338a24800f01a400347cf84064462381c3210e051f3607b91b08f8b02448db47c389b644ba3dfc20323a51ef603891c48f67080c8d047b1840646623d7c08b23551eae18f914080fb018c03e407980c601e203fc06300fd01ee031807a8567019c15940a38116028a0e6c08d039911a60348468813f022c04f446780d2119a235c06908d50ade03382b6831301940c4418580ca06120c3c065030d060e032818289130244244448b8122122a050c08b0141029604580a485db023c176448d81221232175c08f05d51ea63f687cc8f471fb43d4477b8fda1dea3ccc7ed0f85107e3fc841e8f171fe43c546b78fca1ada38fc7e50e3d1bb63f286ec8f1f1fd48cf46b18fea1ac23c0c7f50fa11da63fa87808ecf1da43b3474f8ed21d3a39ec7690e791c063b487008eff1efc3de477d8f7e1eaa3b5c7bf0f451d7e3df878e8eb31efc3bf47378fc21f3a398c7e10ef91cbe3f087c48e4f1d7c3ec47218ebe1eca38ec75f0f311c563d887d68dbf1ec439046dd8faa1eba365c7d50e291ad63fb86b48d731fdc38e441f8ed6107a009c6b900251ade35b80128d6b1ad400946b18d62004a0e5c0f300c6072a35fc20b06420f6a251c0672369127e08d806522251276100912a838708640e14475812e431a239c099093902ee04980ba816f024c05b44718132127a237c09909450b0e03782c285ef025c17b42ef812e0bba178c09705e10bce04b82f288c7025c84b42f5812e0bd20c7c06d031d065e0368196816b024c05a40b3812602ca05cc09301710646036819087bb025484841d9812a07620ebc09503ad077604a81dc85d301c423941cf80e211d20d5c1ab22bd064e21490b28267014485340c980de422a044c33b22c50206653808101121b740648f4d1fc640246fd808d04160c9413a82ed0e6e1ec438581cf205644d403682170362063a064c31b019204cc7a28dd71e8e3ce404582fd04ea1d62099c20b0266019c0c98d611bee3de407a803707f6079457a8e8b0396066485541cba30601e20c9c31b00da09d41ee86bf032504ce046831b1fba35447ba8df101ea079401b82fd08dd032639790fd042e0c6c036808f0192392c7a28d171bae00e4033827501ea0bf417487330e621cdc3f287f70f621b2c39387410db240648748345013e066409983d9031e00bc6f040c9811e43f410b831b00da082c0e5827505da1ccc3f280c9031e06640d8906e81930c6c047827505da1cc43fb86df0e661f9439386b700ce082c01781150e06451407a80c92262133c2ee914703ce00e4009846308e2384a8a3c5dd099e36c401b801308c611c475c514599ce079c66541cb811e37c473f82fd0232079c175917b039543f610b806d035243f236ec0810dba3d347f19009011a082c192827505da1cdc3d8870b205642f489acf8122563a540d5912b21563a52895c08d0232078c0e550bd80da085c0d8818f003204540da46dd8112020436e8f471fba3584105872f1ef20fec57a8e8b215606ac80850b18b8600ca855c11d20e301b40c94af581ea06840f19183228d1cbe51e81b120211b76044808115ea1cbc83883dd1a2e) (ReplayFast.packedGroup 6 0x88c0368088994708ec05086d50e21326e6538450837713dc0dd4c97873e0e5c3424c9389e64622645c33b215931ae27981ce8ff31bb436b47f584461fda20fd15704750b5e21081c389e642e2040c081194506ee3528e1a8103020464d41af85fe37ea040c1bb0102324c18c81af01f20b5c7a38dd704ea0bf4173873322aa070c72581ab1da20b8468b8037033e01e20e1c0f903d200fc0e142d7883e325c18c827518d600dc16b47cd89ce42ca20fc41f05c2358220fc7cd083e0b846658d01007e06ac67347cd84ea0c64170811b19960bf40f287cd05cd107e13a831905ae0b8466542d781f207940e1c2fd1bed06be6498319037602040d78f471bae3ce413a82fd01de08641738733232a455436c81c31a2e00dc03c807d0f5e40d40cc85070e0a043c7b241c385ae070c7a081e11bf506be0d78c968377020417081bb1fc63d348048d6d0fea3e043fc841f19164112647c4e72171322e3fc80f30402023418f8275191643a403c4c8b820a0c7c13a8067006a00f481c84c7016e0be417387ab0e6644742ee9155230e42748ce845f207d1fe60d0819f1d2a06ac781441f81e608043fc8f0303563a5401c841e8ff3046c04687f900760b647dd47f9863e09d403380790d8e44443c786b1138e133c26984170ff11fd67a6900919063c0c104811b063e09d43fa47f98bba47723fac407043237a43fa47ed8ce21fb23fac101038e098a3f6c1010fd9107e07b831f21da01e20ddc2e1010206ec7ee8f471ac20c6404680f5083e3a2c0d58efb0412046c3708f790fea067c0338271233600ec3e786c70d921ad426786f32222105c0c291cb08ca17748c4901c883f3d1c3fc841f2042041401c8f47023203d4046831900ce024c10c840719063bec104819d03a240641c186c723ae1e3c645902509c6408c2d8908b04d1322e267833b01ce0fd403886a5203a137c811441f9e8e107c3fccf790342406436391d70939107e07a8f47011a0c6403380930202107c6418efb041206743fc4c83843206c489b441f9cde134c038901c8377320c64781bb01f2324c0408c8b083e06ac73f819f0d3e3fcc17d91069fe709d418b82e70f5640d439985dd0cb61c7c30685c905b23bac01d82929cff06ac0298201020a39fc7f982f901660784883820104ea0c5c759c11b1d653fce07c810504ea019c18b808f05ce1eac81a8733223a177432d9155230e01e48ce84cf007a117c29284c7039e41e220fc41f0332425a0ddc1bb1fe543b676286c6a167108485c4fb18062113a647d0b31916066464741bb8332324c13a831705c206bc68b8f3903763ec472550b399260b840408ff32166345c8768e4b03563b440cf8e7f05b23d02876c275062e06847d850b39fe6324c0408c8b040203e413a8067216606ac647819f1e5243b4883c2d91dd543b618b808f05f600ec17390350e6644748aa91870a0201f2647c2d91cfe323a863c69f0acd42ce20f90978342067c89c8e349fe7324c13a831705c202040d78d171e7208643708e4b226e3b440ce8fb1a1d240627b5c78f220d39be26a8e6f044e408a78ec78f234d39be26784d701ce0cec8124e1b8676195a709c02d055137a60f08eb28f9b08043e64cb1a12e0fc2009c1450dde004a645c2e118c51c2617c80b6835f322c0d78fb101ea324c18b80810e12043c65881991d8a1b1c03c8e6f006e06ec7024cb181ea09d418b8de91962418c70282fd006e0b9c81a8733232a455436c807d0a0e1eba658ce1301ea09d418b840703563b1436986c71c360bf401b87af206a01f42838cb09c3709d40338e191b8e082408d808f05da1cd488e9115230e073426a81e123be386a709c275062e3c7470282fd1c2645741734f1d843209d418b8ec51c2636c40ce91371b8d384e36386d301ea0bf401b87af013e40d403e81e70a0e3b026f4c0f504ea0c5c7098e7f01ea0c5c2038ec50d8e01e473780370356371c6f48ff306ee0e0c8894ec584ea431a737c0f5203201e401b8db08e1306bc7d880f5192609d418b80810e1239bc0cc81bb1c27381417e80371c2539be10c80f504ea0c5c3828e05043209d4033808f080e06ac1358dc7041216cc2d78e191c3613548854709835e3ec46498e6f0332071c3844e6f992609d47d8808104321c140d78e6f1c091c1607a8317011e0bf401b87049cdf086420381fb04c51c2613a83171c0a3a8417e90190def46a4173441f85b242ca0d7cfb101ea324c13a83170102107c78e819921da397c7c581ab1cde3b6c06880cf020a082408d8fa5035e0e0c2518725221e447417382f905f63dac1bb908b0e1106be0d58edb04123b1413a8067062e023c17381af206a44741fc865d230e1bdc1fa4e6f883e02046498fb11e3a43b472f81ab1db644640f08e6f1d8b0bec7624e6f8236082413a83171cdd44660298476a2271a7c1e950ed8332067476d91391f15424611181949e3b107c7d88f8b1cfe3b1616c8f6a9d6707348bd82ec9cdf0b9c3e6c735222a073237bc4d51f521a947d3441f9f62324c04086f7083e328a2cbc27b0551107e0cc8101043203d40338317011e101c135826303e6107c89b87cd00aa165a3e6c101007206742d985af1e523cac10684d515ea3c7489e847f0f97455403e4597820238d42d98ec12122129c2cf82090b5e3b0c26a84cb0f1e3acc3c987cc883f))) (q (q (ReplayFast.packedGroup 6 0x6647ae8e05042e0bac82681b522990bae0498217065a102481c826b0a320c3c1ad41b18332102c1758dd7086e392c0ce81b11da10bae205831f04ea0bb421b838d1b8e0bac87e438d8332046c2d9826b04ce08640f087031c190bb613a8199036206642d9826b04ce08640f08e5f1c6a1f9478b41ff9c32418c0ff8f29033a10dc76041ff9eca0c7c641909720e90306745831f00ce023c03f8199204607fc0608f390342067c7a88e4b1da204740d5918f1eae3d9c10282ed1eca0e347af84df1f250e36838838d191d0bb67a881a11c96067c76881ab1eae08140cc811d231e3d9c18f8067011e3e9a060c1ff204601fc0cc8081072603043fa8af28453088c0c840c1810201fc745902303fe0f841c98199138e0304114811d063e09d4176873322b23f8a060c1990fee3e04088831f04ea019c39a80c105da133c8ca86d91d56067c79584e309be3cb4791832f0cde1ef404985251b8e129c01b81e50141271e0ff8f81010201fc7459023072631f41128eab033e08944e345c58b8a42c235fc4e90b350f861f086bf04462bce6f4819f138f0b7478646bf872606644e387f720421afc0cf8ec520391afe35f901c938f0e4c0cc919307c20c7c13a9021203a0cb44e3819f1e1a2bcc2028e7f8d4a0fca4e3d0211cfd0f861c9831f00ce023c0cc8f8118fa271c08e822507c241d483b8fa789aa3e4e37290f11fc50f860cc8fdd07c13bae77584d509be41fa775d08709a642024e3c39318fa038c7c0831f04ea019c39a80c105da1ccc8ac8eab033e3ca42698f23063e271c2ee81ce98fb06643fb8f811d56067c63e4eab84ea0c7c73fc4571db51cd67c9819f1e2d0e4e16e83928d7f3e9426a8fa687273a840d08f8a83ff020481a8081021a408c745807f03321cd41c986bf215a020403f8e8b20461cd435f82dd1cfe07fc10b831f04ea115c7864e7f821a3eea3adc275063e0bb439991591cfd1afe18f827508121afa1c9c08100fe3a2c8118735063e09d40cc839304321d6c75587f71e193ace2e386849d5704340cc84090432098c0f08eb28eb71cd410c8409063e04340cc826303c207cc0d58ff31d550e4e08681990eb60e4c7dd81ff042e086c775904c9f77066413181e1209a09d43818115023606447864393863e09d4033808f072607fc10b821b1dd641d483b84d50dca465417382f922ca383416882ff1f9d3bae18f827500ce0304176873322b239fc7624393821a0c7c13181e103e60e4c18f82750e060bb408d873322b2422c755cdc7035e0b447754af39e52135c796475b863e09d435fc40b0d7e413239ac10d033242747ae82170e6a0cb42048fba8e6b42747ae8217204a1d6c086831f04ea019c0cc904d0416030417684cf0e6a44540da90091d562bca0dac275036a2bca84ec75b021a0664205909d215b08648a6509d8816427413a819903fe085c8568119033a3c5c38185b303c2099a856c31f04ea115c71a509d821a06648a65009821a0664070914c8eb704340cc82dd0eb60cb420482191f77098c13583f303f63d7419680932072133c2c5900920393d768128f0c8eb70b7413a904d15e60b74826810d033206d43ad80e11eb91d6e0cc82dd209a06d413a810d04c607847dd41b584ea0c7c17687350eb6082c1fc83db070647647508217031e046400c81b4a04b0674750439385a20e4a7aec31f04ea019c0cc820b01820bb426787330e6a456488a8e7f1d56085c10d8ec59e5213547954eab8126098c073806d23c539fe1c284a29cbf046c0ce87031d551d5e196835a88af046c22b46f98d1a1a9a35fc7570d7d0e4e70681af1f9d0e361c68393085b10b421586848363085c8a640c1811e0c84885407f810201fc05ec2dd202101fe73f80bf018203a47458081204603cc07b80eb017a3ce47b28dd700fe392c029906e80ff024c01c81b1065a08643de8ec51ebe1b1c03f847b1eba19dc26385b30a4106c67ab86f91da23d4410b81b121391be61c2811709461be40c140bd9cfe408c0758081017a0b7470240bd817a39fc81180f3010237a421bc30f22c902f673f90231d16020405e80f3086e37a616e8f8a886f03dc16e8ea120c6030408c8275017e37a410c840901d216cc13440bd9cfe408c07b80f31d1609d405e80c100ce10dc72f8fa5023200e4176873322aa456435b841700fe271c22d85dd204a3e7221bce7f204603dc05e80c101d23a2c040843705ba3a8408c803904ea019c176873322aa456435b807f138e105c22d85dd204a416a84ed06f0032064284bc27505d642f2812c4e7231110de13a90751d82046417687030e66078489084371e524094831506f861e41ba845c4a3070643f27e2c2df1af139fe7e28e7f202141e6138919b21ee0aca832c35d06f13f16745808120460c7c8768fc4a07301b411180e69f8b466c16e82d51f8940d616e8f5095e72bcc7025025842e102c0d8826295e72bcc750502381020b7c63150218402082476d501d863e09d404780672215402610690649fe709d4759c2091d653f8e2518fdd870641c27ddc70302323a827c0c20b04023e4a7bcc4a701413d36075803700f13d1e07285229e8316c413446bf87f2102c35f838321fa476a781c22707e13bee10581cc9d173fac73fc2dd010139be19682272385322e1138c8a9bf705ac0b9812106f137de08e81968113) (ReplayFast.packedGroup 6 0x1bac03c520b80e201b40358f0b1aee067c7c4482f905e20842308828a41301bc036835d0751481e30580df019a14a465252058c1211427a0d1c31e811ed63d387b4a36b037c06691b4a40701bc03683e70745480609f853c87b708141ed51ffa1f2061a8fec3190fa9001e00391caa3f719fc3418288a3f309c419391ca8f2f1f2c3cb51f7809603fc8e451f589ea46228f9c5bd0c3546ce19b91b2a3e313048f7c42308e547b608684090b5e09a2399c11903ce0732173c68d0d5109ce020832304e60bfc35b873305cd47ae18e80ef22791e1e2b681de8e2b122431a87150f0d47a603282110dc9479e2188684a3cb0334065842300b600ca0d4c1a903211eae09481968e5b177c04882750faa472c3d5872d06861c9c31a51e384c214742da51df83f207f408f81dea3bb13c430b843108e1274e12485b4928f251c4e98923027e28224e9c13b0286263a4a3c94713a604f455851db9f4e1fa28ecc09d0a81474e31d87a58d161a9a1b7c53f0f4a1d3c1b751cd876243828e3c68d07ce1aaa8e2c43b0b9543de10c90f6a38710f47d351bf83f207dc02980b6a31b172c2588fbb8ebe1f1a386c36102a60dfa2a0c1eb0e1a1502640c0570175225e82c8d7f08f64182449cd491fce11ec7f448858f321f72441c4570c46224a436c5cd108b3eec3e448398e920daa40ec4570126025c1a8875b853a0c4a3a8c29d0701115e40e889b0e9a21b48bc875b07aa1a5c04b80950fce1d4464a8c7919020e1c18f82750412115a3adc89d0e9a45e406b8097005220e41618c95192231e43ad8c9c90731a2c3548641112520763a6881d0c16211444b888b01b2032c43f85290a16024c04b8e0720260bf417f902d05aa3f1a40ec86d013202544138839110a15642af8883103a46342be8577110d46f61ea86a89beb0c046fa51b7813202542bb51b58cd614a28d8c0d901960264049802b002e18ac22884cd235b19c42944f3f9ba20bfc79f51ab84be10528d4c43f0b95469e21f853aa343186c30e86569b53395c72281e51b51467e09f9194a333050c8cad0e506d937763f986948e971cbc3a5485382760db23a6c3cd0e9a226a413c093012a209a3a6c3cb077e20744298ddd107204ec1b6874d0ed614f44419193902e221a6eec8530126025434c87e90e8e0db409881fa90b70a3c84a483d813202542c38576904f09640fc4817813202546ee4813902620f440b8143104d20f609e813b10b5204e4098837027e20f28c6c17d027a154c3cdc79b0a79460e1b6917f8e9e1e9279ac0931cb302540fc4ddd8a5a15e22f2c5e50d09374e39785ca9b57374c6d58e5903ce37726e9cdd31e690e261c4869505061fca8bdc093012a094c0fc5179804e03540cb4dd39c8e07a46e94dab83c607946d5517780ae02da143c285050e1a128bac5af0b3545c603382710d61457e04884db0f1d456e19282132279455e07780f919750a461388290a29b056c1c05147843e075a8a2c10d2287086407351418aea426a89cc10d226f086c07351359d4611fc74e513389ea073a898cf892052412c897c219065a10241f847eb8816101c81947638fd61d8a027c04f239144ae2e89093a1261a5a894c05d1935231689388a7087a2312893c43f087222ba891c661223f1b043f7511d8c3618842394e8586320c747425119806e444e25580a08e070bf4381510b80b205ba883c2090236073287ecf450dad3de68c0809e8b6303ac01b89c70b62148c0f08f78a1ef025c19980e6a1db04ac0ef50e98d6a1b22865c065223d42f602e8032a16316fc3478684a15b0c5c13982fb05cd427632e8348a12f0874092819688ab13b422a508b8406448c0c35087843e0ccc1f85081861e41fe08180b6816302c40fe50778a4a16d283ac32d07ed40d61e4837aa04b08ac2d250238f821732810c351082940761e4900982ae0dea7f9c29d06f13f8e0af83c106f505ce08f81d682db05cc00c816c9fbb13dc32b445588524622225c44b003a11527e7c105016d3eee3a7836a9f4f1f042e54f938a5a15327c0c3c107013d9e1ac84129ecb0a941c04f5d86ba0df2796cf2d0a793d6612c840e9eaf124c2b94f418f6e168a796c76b0fe21a52795c35908293c663f486949e2f10d42e545bb82c615322dcc5bb0b7200ca769c7eb0f1a12ca768c52d0ae53b3633d85729d8b18fc31e80e704923b0628f85b49d5718fc0734e8b8d2a45c41ff424984ae09240734e5f89f608ac2da4e4b82ca0dfa71ac3d507fd3866048808b1bd138361a8840c9bd3142425947eb8fd61a526ebc4f10ca51dc603387750ee243c46e3d13d001300248e54c8f812213743c74c83812604040734c7da196039c04981f895e7015c05a47f595e608243fa4af395e63b341088f5895e7083c10582131da5271e0878f408feb08341058f188fcb11a43b6807c8f7b00fc03280ed0e6a1efc37986d28e6b07a404f43db86360fec1ed470381de12b402187228db30cbc337843789d6194a1f0c0950b16161c073802103b10e4e10e812503ad0e3606980d11c3616f432a42ed8cda0d6a175c12b03ad07fe1fd8205039506d61078385030506c62ec844e817b047c10a81ed03ad02060eb81db025a15ca03fc08100fe02f2060c6bb239501fe03f80811d160304074902301e603dc0758de903fe06c47a881b1036a10dc70241b58362)) (q (ReplayFast.packedGroup 6 0x67401c81170dde1b1c36486cf0de61b548798745036a412c3cd8e030ff23c740e491ed03c2240e0a285390ac11fe603680711e16045c0358d7700720674098806f1fd20334030801520520c641a382f9016e02cc26081e120b6051404885390f1e15ac10481c903de3d3a3cdc06b00e235dc01c80db004602843d781e103d20be47c4847523da403c17e90288ddf01ac0388d77007201b4785819d00f1046e009807100da046c4818f26823701ec286850500261e6c4668f1d0ac2071c0cc84ff01be036c03886ef1d623af472e85450b2a1fe4630800f0006046c724856f1d7212247a2878498c301c472e8c6123360b647364c61840601bc0388e7d01b6018436386cd0de6475c36581b50306073411c8ea9070639241fc902b0ade3afc75c8327191d245e01b90fd01411fe606d8071004207843fc8daf03ca075c72447f981b603340108015016a13040eb85788ddf01ec286850500261e6c78e85610a72071c0cc847f01b603340388021002a00e408b89031f4241ec2a287f91c2e1bbc0f081e3016a3d8c260857303b11bbe03780711ffe00e40a286ef0d9a466c80c8fd705a2410a3fcc1e90ff1240e03d850b0a0a23342b080df01b61654296854d08ca009400a886f089d23fe34d87e70f4e154246ec8dd1e6e079c6ef48dd83d2078c6ea46c38d361b0c29d48cd83823c7243bc19f1f2921be31586251199219e232844e90230e14192908a8f37004c146c06b00e23182009c50b00f611e447f89170d361fa43ce80130a762372009c86f0a0a142c47f88cd0a7201ec48b847908fa01b40358f1d0382071c473828d088a0f2c16e83bb0f3621dc0098cf707120fec678401391fe142c03d83bb10ee0f2c3cd8459122e1a6c3f987670fd21d1c23e806f00d6004c68f838507fd0a3606f80db00d636340bfc54d0a5a1652009c1990a162044030890307960f141dd879b10ce21dc119817f06da0dac022828d00253c7603d85689ba7183416e82d90bba35a469e8cb984e247f262cc07b0ac1243e0e3826a920b45bc34d48ff88f211f403d80df01b601ac4538d751b1a15842ca807b0a5a1534471c1c10ad1235e06f80251075234e20e84889193036c01081de918b44840c3486b90a221ac1478904917301ac62c48b58e8e0daa459c8bf08c22322457c385223522b60358c52915722ac65d81e71a1122ae0f481e3197122a614785d090df11e423e806b1aea21bc453c025002a189c452c5d5089d21be23e847900d635d42a5806d19f2337c285807b122e1a6c3f8877f10de489c0cd85a490df01b403590250391215606d80cd033209ac90947f981421fe40a2483b8c4e1874238482180d6022c0488805198a13046bc4803900e432a336c327063235fc3368d6480f7036c066806b240e01ec34f887b10061574135882108fa11e46ba854b2426489c2ff882e9043157434f920b2069200e038806b004a00544018d77240a48c2401c06b004a005423e847924691f969188d768f37228c28588a48023004400287e488cb189c310890e80f70f3443a920700f6157481a407b8c12180c03d813108ca22bc47f88e30f36235a232c465117201ec09884651006182c46e4465a40e01ec0988465115a234c4788803887a181629f85fb9ba61e82232c50b0a12229c31088b480f701ec9038025002a119475884510bf61814410850b10062372410c07111c223d42308e9e9007242c473879b8f36438a232c07b10ea01b40358821115a22a40e4822b21b10abe23f8f1a80f7180c4628039246648dc035806d03920944115920701ee21d403880611e3a417c788847d022e200c454807b115620ec45986c708ca050c3588855055e48244374f1d81ee037c06d8071004a00542cd92030c12114491888b322d23c743529126a2d322a441d814310aa45a41c05127807201c4036806b00c24184789889720b2045c401807b10de106436382af0d613c76012801508a2480c07b807100da018431984d70bbe0c9c8698f0b20a20f5423f9131100622a4455886f0cba449c0c08f1ca46f01bc648523390ea481c81ac60b244e2082462c87501be036c036806b004a0054919882111520724128883b0286215481a868305d618242288d7d1aea343c2ca88c503ce15e42618cc4a46701ac0128015246648d69028d74a467481c038806b08f235da915c06b1ae93ac6038922b08fa11fc758522b80e201ac911cce508f2338a909c06d00d6488a43ac69f10ea480c90380df01b6166c45e921300d611f46be48758d3e481c915887510f611f423f807100da3c2c828819d0a963a7a45cc60b117121d643a886f246a22aa43ac69f240e01c403592330a1648dc91a88770bfe21d42308d76a46b05f491a52378c16239a91ac69f00da01ac67c523390e62384036806b02fa33e2918c47d08fe4142917c025002a48b62ea8450a45706642b1522988fa417a913c82b0a1620c2158d19b0d8e0ac43c752098d120ecc90452239c5a488c66f806d00d648960cd8cf8a44701b4716806b1a4538b6911819f034238b2911ce57033a3b5a910cd03033633a290fc19d1e1d48760cf8f8ea437033406f91aca43306740cf8e62a42f35f4788819d1d49485682f85df20d9484e038905ea40f1a7c9035211802a008c315862f0551483e3a3836c8f6b1ed4864520d833e068471b46eb828a) (q (ReplayFast.packedGroup 6 0x335a472c06b00de33640388ce5004a005428d866b089e33b42fc85df11c9358e2d0854f11c1351613a87d48e970a3c1b8874b0ba132b606f80cd098a229c292485f81ba036c1f847f981ea01c40378faf1bde00ec18090fd0f5d05ee391881502f6212a38ac0150c523f3a22fc31904e20c0439180a308be1b5c8ac91ca86ef01bc0358319062e3512004c2fd060234d2000c85f0ff201ac00480010b5a16cc6be8d2f00d60ddc16e8d7086ef01b40358d05040603e406f80cd122e01ac43b8d8d094e01ac0378d55063201c46ca80dd00c2008c412862f0c4213246cd82f1199e13646b1804305fa1c8a000c0090ff201ac1bb80011b3e35f423c81c10d3e36342a5856680031fe442f800906ee16bc38a847900d6009400a8cad000239cc6ba4cad80de01ac01280151ce63532000ccad0002134c066806d00d6005443b8cfd1a4e1a7c10180fb061635743968dd30c5618b42eb80b71a7a0104663472d863e01ac3964cad80da01ac43b8cfd1a4e080c07d869f11af134c035806106163574047831f0f1e1b4c6568dd51ba61cb633288d70ce6363c6c4872d1ad1375606f80cd00d6009400a862b0c5a175c05b84711a7a331c6c482ff0956028a656c61d0c3e374a185c0dd00d6008c18582f10c3a187c30a8dd301223622185c62d0c520c2c6e9808b198d21de2a5922e8e2b002438a4377851a002642f87f9001201c4036887708fe11ec1bb855b0ab237548418f250b5e32b47cf4dd580e201b42d685b31e4e3e84656c19f1ba9209606f80cd0ce212ec292437788f611fc21a80df019a01c403683770b5a16cc82f8f271f4207040cf88250ce210f4292862b10590dde038806d004200543cd90831e4a07042d7816f02d63e7c1bb81e101e6067c1018e851fa921de42f87f9001201c465685ad10ee07042ad922f2462415243bc7f910be21dc40d4ebf9f1a11f47c44e119f2a11f47cb4cad804a00546568e1108fa39cc756d07d0b663e62708c071004a0054739907a995b21dc038806d004200540798cad20f6417c793854b0382080c0b7816b06ee07847428fd6995b21dc23e8ead1c22152c6564eb785ba40f2708c0df01ba03340108015004648bc82b81c102de19c41bb8525099218bc3108fd31c22205417882dd06020bfc8054ead81e601b4010801520fa41a4797854b0382080c27f816b1fb20784742c41f233521de012801510ee39ce2a5922c90ef01c40368e7308fa41ec78d85af10ed39ce739907d1e3e16bc0cf8f969ce716b42d98f21033e3e62738d0550b5a415a42fcc590ff2002403d88fb1e3a057c8ca885e9c2f10d42408731115b1fbc34a47f980121fe40388e9f0d3e22b447d88ff11c122b63fc8071115a3aec7588e171cc7156c9174e1780d601c4672806d1c663af42d78e5d033e3a7c34f8dd5906623fc4144db59d62009400a844d089e156c41185070c0e20c2456c0710ff23af42d688ac922f19c429248ad8012037c06685290c0223d403d88fb0d2a1f9c3d390e311c11fe6456847d0012245c90d8ec708fa036c066806f00da38dc7518e810ff220ac0cf8e6104d6101c1da8ead070a21ca3fcc90f07960b743fc8e96922f22b423d847d122e16b463a4c8f804a00542fe8450922f01b47638e391d6e16cc731921901e6323c25384b9122e3b0c72784d9083a23242b984890a8a1e1427f9155233639ca647c0df019a009400a8525089a113c2fc855b105d245e07984a7098e36d40f2891698cb01ac0378cd90632238e16e8cdc90d710d42e985cb11e1002606f80db019a01c4037806d00d601842cf811b001201ec4358ce919ca337c6688ceb0a52148c2538569038e335410185610b2a14b42a684b9098e339c65a809109b2107424480ed0cee46d43c48cdd1d0a1b9a435c59f00f60024038806b10d6238c6bb486b9e3a01ec08d800901be0334037806b038235ec6a48529236a21ac6bf4c618d3620ca486c3010e4521ae2ef860110d5233616e8d6e8e2b01ac63240098012233438a486ba18a243238ac71500e231ca38ac0090236009400a847b24363ad462c8715089e21ac487c2d91ce121ae3e98ec700f61fe431790c5077e21aa3fcc06f1d020c6407a827100da38dc06d87431cc2483410187b1233646bc1c186c71d5a444481591cb0bbe3b223a1c0db019a243a38ac06f1d0201ec06d80cd0b9211142ec8e71007609c438a82f905261c7c35c87430d920b7474b80f506320d1403c83f9046a06641358e608e2b033400a80b71b661c5418087d385ba3a5a38ad0c510a1002608d80df019a01c403780091d463a7c73b85290a4611ec32d84a71d3a12e48da8ea11d4e136420e83270bbe1c52004c11b001206f403d80710ad6152c393d21b0f35002603d806d00120664905847b0ad6152c31bcf09033e3e1a004c07b0ac2152c035807102361e6c8da889701be033429486770cb6148c037806d00c21fe48288fe71e123e1c27085df064e03cc10186370fa61c9c8ac80090dcd1fe6253807100de01b4030847b007a3fa47858f8920520c9c079820300f21b1c36486cf191e1b543a2905b069212f411980a11c051e6e82e86ef88f6415227fc025002a3dd208dc07b00e201ac009811b1aee48c427f8e9f0a96158227fc11b00e2004c0358d772462417c0368f0b00de3fa427f85050a1a142c03d80db0262) (ReplayFast.packedGroup 6 0xb7425384c90ff23f82405c3850f611f4e0cf841f883e01e2382c70108fe01d400080710fa6202c382827504e2203c16c8fd4901f037c06e80cd00e2008c338852505b218bc31082f11f69202e038806d1c663aec41288051d923ae472e809109b60b6476347d38e0200f423f80750016000406f80dd019a01c4036806100461e6c7858671104a2014108852520b6482c7c4862f0c42024426d80f305e2403c18f91168e4f1b1c03c47058d3e0704380803d00ea000406f80dd019a01c4036802305b20b7438287270ce2209429284a70c5e18ac31084c905e218343e985dd10163c047bf9007207e0844079831f09b61f52405c07100da03d418c91cb0e4a444487886d50d8e01e44058ee901463712405d1e9033e136c7ce47278afa16d42b447058e0211fc03a8071100a3f54820870108fe01b403a8071100a3c9401e80010afa037c01280f506321c1439385dd0bfa472c39290f10daa1f4c8f484db09c63bac842860f08e2129c2618e1501470c0405148058b66486a3e9c80b08762014310880e8e0b037406d80cd00e2005401186710c3a189c31487048e4f037c06e80db019a01c400a80230c1a18ac30f862d0a4a1c1617880b7203e1c1470a4701801601d40388ca8852b1cc4456883280eb002c038806d08f611f4380872700ea1e6c3e98f0880eb11f423d800b19561c9c2d982950e0201dc03a847b0016000443b847b00161c9c2d98701033e321a43bc4a700de01b40308eef1db2081c2648dc305b20b74773845f1dfd1c9e380819908fa002c8c580710e4d1c0623d800b193e0004005847b0e0201bc43b81c11cf60b746cd8e9090ef0004005847b0e0221be2a7882890cf0b7481d470180da31ea14ac47d08f6002c00080df019a01b414a8701105220bc2a78f1f0c021492380c00b08f611f406f80cd00da1c0448b8f1e8e030a54380869f0ad211f423d800b033e32ac2d98c868e0311f423d800b01be0334038806d0f363c2438085230fa7067c3b6c5b31f0d0a56000800b08f611f414a819903821c0214ac06d1c62153c14a470188fa11ec005800101be0334038806f00da1e6c7848fe70a4a366c33b9026852b137c06f80cd00de01b40308eb51c6239ec90d8525042216cc33b87151cb63a446d6819f01163652005c025002a002c226854b052a375400080df019a01b403587010332156c0e385230eda334466a8d6319d11db6037806d08fa38dc7408d9b0fa51c060128015001611342a5844f052a037c066870108fa181c2928c748e03375434f8569002a0094005806b089a152c14a80010afa01b4668854f0eda239438085b48edb22fc06f80cd00d61494473850719d1002e6ea800b0a960704863472180da01ac103821119e10ac6037806b1aa603ec68f400b80020a546ea800b0e42219c2a784350d3e0ac424287310fde143e34d88e885633754000829500161c84433854f0422137c16e82b10a1e131c63a450f80de01846d98da51b4e12e42d98db11b4602440cf8d948563137c253886704220b742a7806f00c2022c075850f097216cc16c886f1cea3954734876d033e466c15891fe90df03ac01b808b00de0184437819f1b2a01e473286c906021b54051486f80de0184729845f1ca11db60308e551d2a39a40cf87c30eda466a287c50f1d2d219e253806d1c6e131c2d98da11c46081c43382dd1c55219e036806b19a203ac01b806f1c4e018422f87cf85b23892390c00b243631d2287c0eb006e01bc740806108be243a005c001052a137c6ea806d00d611f4668854f00161114287859f0b4242bc66a450f80d61f3c632806d19a2084425380610a1e1acc07e88e28d671acc28a450f8a1e1c823e7c08b012232d42608ce68e4301ac632806d19a2084403084658b061b9a005c29508fa37540358c650d3e00040368cd10a9e08440378cd9094e137c23287210cb6143c30685dd05b21dc466b846b04e2002c3ea472180d61a7c0368cd104221c0466a80fb0a2a1e4c383c7ad0afd1c0611581c7105223a40d387011bb911962858464852b37540008071004a005465688771d760a54285850510de219a14ac07100d63394764869f00da38cc10884d501ee01bc73e8061004a00543838e85227a1b9c8aa871f22b21c7414a844f094e145432d860d0bba0b648e582711cd90a562e485d91cda00ec138919b052a1f3c159819906d239741c1838507a6101c754470780e201ac6728ec909aa01b47198025002a1c8472e819f0e0e113c6da85d910123b1e3e78e6c8e0f01c40368e3300d633940cf8ec9042203dc2be8061094e1c1c6d784c11d7215cc8af852d0d8e13fc8cd8e6c8e0f01c40368e3300d633940cf8ec90422135407b8061011600dc39187071d8d1c86038806b19ca3b2434f806d1c66084426a80f70afa01840e38f1d227a1b9c8ac87210afe159c2b485450ae612fc038806d1c6601bc73e8025002a36d40d8817d1cda3cbe13882b29e3b03340388015011602440468daf1d7239240f784c101693b2603780711cfa0c64763c2dd1d253a1606f8071011602446d791f11d7139ce2b083d10ac537566568dd49bdf337c74f847d1d4537566ea88771d4537566ea806b08fa31722c1c7210b05375603888771d3d237e2a788de9b37137c03082110a9e201c6cac0f506321e3c86586c7000601e26c7c2d90082))))) (q (q (q (ReplayFast.packedGroup 6 0x334030808b06020d1c0f0813b0e560a44793871f09aa456a1a3c30104e20c643f083d907f21b5c38f915905220acc1b4838307a5082e036807100de3bc418c88051e4a033403080150ee207bc37b8ecf0e164454046820b0e8a1b8c28084d1068e3c8c17c84c1016d1dc60668015099602d237bc06d00e207840f78efb1d9d1786036807100de3bc416c8ee904e20c640e380db019a009400a84070ee2098c1c181e105661c9436a83d91b8a175427ec4cb089d0f66180809e801b0a34000830505ba01c4157869f038e00e403686f701ee01e436386f307b200347808117036a1fac81987430ee216bc1c1904307ff08440c143d980e20b6416e803900de01b47788fe1022e01b4038806f1de203dc0e387fd00c201e436386f307b23fc418d820f0f1e13f426888230ff213047fd43d980da01c40378ef1080e1dc43a183830b5e060c1088ffe801b03dc419822b0632406436386cf0de644443a282d9001a0e0c34a87ef0fe61cdc3b38771103209c48e583d90bc20ffc84e43d9a2220c6413891cb0ffa01842f0909d09ae0f643c7481980e201b47748fcd022e06d23b8c0dd01b6101c1f8400d80e201b440c907905660ed4774800d103e06d474546f7860a0abc34f81c71c2e20ca157c28d00020c1440281c7055e067440d441f8682100a157c07100da0abc792438981ba03340128015114e0d6c317862d089d0c16182807119110c16000828d007201c4037806d01e606843b883050dee107c06180c5040608147858ef11e4a3c0423f872d20323c6c36386c90d9a1b4434f911121e61ae4365871d048632a429c8145001a0acc1c488fb0ab620ca654c06d00e201bc7788025002a13fc22684511dd2129c2e482710a2a0d04149441f851a00040d080f3007201c4037806d083e41747fe8f252082045c80c86c90fa643cc2cf81450a7239ca20fc28d0002068407980390e5a107a643c53902891bde182828d01e6000401c807100da1bdc39682dd190e3c2a396c59f0e591bde3b8807105ba4172182c771051a00040d080f3019a01c4037806d002a07840f481e319523ff47928e151ec2080c05982f9196a45cc1828fd5203e466c138831f0ded32d6010806d00e23c940378ffd196a46bc8a39072995300840f080db00020a3423f81d7195132d6038802106320c948a390329953078c0f081a101e601c4066806f00da018400a88dd1e863d3c7678f5b016a080c2608f5f05ba02442688f4b20320c648734c8784061f4a486d1d7220d238e10180f30fa51dc63b8820300da01c41038f270b5a486a3b8c7712435235e8c090188ee30a3400081a101e600e43b888ad9e8a1c4a3b8c59f051a00040d080f301b601c4010823b03c21c540eb88dc8e5b168408d46e183d21b8213ac08f04ea1ad2382c03f0dc303b40504583807e079c0a2407583d2328a005c1990ad1000606f8001019a46b403a800b00e201ac2c18d771aea11e46bd4583801601d42c146b380e201ac336cd271a5a11e46944583921a0704000918a861711e46a942d19ad211e46b7400180ea002c00080dd00e201b403580610046167c38282d10cda0c2c6c38d2919fe33942d982111b261b8426a8cc90116010c07884af05ba35ac18c86b30e46197417c82fd1b2e357c30882f0861701b403584df0b06338c67e8d27042216cc6c586e10d3e331c04580f111ae0c2c0208d5d1a7a1cb42eb8dd28b0701ac2c185b30ee21f0e16e8d208ee3160c2d9869f0dcf0c64035806d19e21c8426f857d00c21c54456882522ae177469587710f85160e23c84df0b3e01ac030890d18be34b4108854f0dc2333416e8d6f0b06022c18c80ef0dcd19b61688075001601c40358d771aea348c23c85b31af50b46382859f00ea002c000807100d6081c1688d771aea137c23c8d7b11c619b438a8cc48cdb1b6c06f80cd00d60184010808b01da010c373866d064a14946b984a7014207840f28c7ba28e343a471c06b00e235dc0368cf90a9e137c2c142d18e0a01d4005800111c601c40358d8718f6332402180ed040e08ac2be85b50ce20b4263dc22b0afa1c542da42d181be0374066807100d601840118525094e18bc31084bb05e236446af84db063e1c8c17e82ff1ad60b4469f471581be033426487150a49238e000857d0456002c03a85b50e0a081c06f80dd019a01ac011867105b20b74292862f0c421324178880f11c6153c6618cc1197a0bec4254c65845601ac03088e50dce455c0768cc291cb0c64472446b89be08ac2be877708d617744564c5f80da01ac67e890f88f2340a486c06b1d6233a2471c69f001601d40358c5f0002002c03a870505b211e4076808b040e203c2a784df045615f406f80dd019a01ac01182dd11c635bc69b82710ce21494456862f0c42177417887d511cb0c7c6ac48e381da022c26f82070b3e018418c8464915b037c06685b50ce2149443bc62b0c19203e06f80cd00da01ac0308cfd196e11e402180ed1a0619c429282d905ba129c679845f19ed1c1603a800b000201c4037806d00d6353c6a48cf51a9a137c10884791aa616cc68f870180d601bc06f80dd019a018401186710a4a0b6416e84a70c5e18842648d331a8e0bc465f804901f20ddc486407581be0334038806f00da01d4380847f0e0a3fa473e8ef11ffa07048c585b31ee6067c338852505b2) (ReplayFast.packedGroup 6 0x9400a8f8320763f94079820308a213fc2e48fbd233609c43e986c903c207a435c8dfd12760a4a0a3c1990ab6071c16c80f5007201e436391110de6045c037922f08fa11ec7fb8f971fa20c643d9827108c2472a03bc2dd002700040988013242601ac006806d00ee33e423e8805243d01de00081310026484c0cc800d01b60334035819d028e01dc2a78d7d0b5e09ac43a8568828f01ac00081310026484c006922b08f220146bd407780d6004c000819d0262484c03788051af6051c03b838905c501de037806b002600040ce8d490262484c4028d7b028e34e41388077004a00541a3834511490d1e0358013000206740989213100a35ec0a3825902620e0441f813b10b90d160098001033a129c41081170262484c0cc800d01b60334035806104ca078426584bf198a35e407880a1083a46920a3c06b002600040ce8147198a022c03b806f1a9204c4909822b0332003406d80cd00c2009400a84d301e2176427f844f094e0d1442a82630b5e15640f08d7d113e23a405082110d361b4c3f9878f0ece0c641928400868b00540128013000206742ec844f094e01ac0a38cc501e20034269806f1a92037401183f90c5e188425f82f11af20b546ad88e5083a0c146b282fd0e820d120a3c0cd15e901de035801300020674066803f008e01146628d7515ea34e2009c00d000201b4035807719f2045c0a38d7b09a6004c108854f07c23594280806b00ee00040368cf9022e051c6bd800d09a611e46ba80130422153c1f08d6507ea1bd48798347245e01ac0368cf9022e01bc6a480db019a14e40a281e10bc209a420483a31ae60e1443845e18ab620a22d8c025002a22921f0c06b00da33e40378d49063203f44014013868e01dc035800d028e35ec23c8d7500de3524038806d1afa16bc00983e110e60e8c47e86a50d4635fc1d485df0d0217dc47a43e180f623ec0358d7d00da33e40378d4900e20e141f08d7287eb0d1c03b806b001a051c6bd84791aea00040368cf9022e01bc6a48071036a35cc1578d7d0b5e004c03d88fb07c323f435286a31afe177c47a85f7212621aa1a3c07700d6051c6bd800d09a600040368cf9022e01bc6a4813101ba036c06680610392348c3fe820301f61cb44158347224206d43df81851ae60e0c22c854f1afa16c437186cb048208ec1fc81e103c60fd41f08d0e8b631ff4035806d19f2045c0378d4900c20c641568d650d6e140602282d51a710d1e035806d19f2080c0378d4900c20084389913d04760c940f081e318f635ca182c7830911051e0a3921a852300fc045811704061b8407686d70da6448435b878f055a060a0a3c5b300d601b403b8cf9001a000409881c91052153c2d68d7c80ef051c07980f501d6003423e8291205a37e403b8f7a8523051c07980eb001a11ec06f80cd052219dc2928529060a131c3b643058b66376a148c071001a11f43cd814701d6381c000806d1e1e045c0378fed00720b547e3827109960a360668025002a113c05b820b0b920be437886df0525051e000803900f21b241468291028e0004006847d00da3c3c08b90f30daa00e406d8025004200541a3844d041614e470381450b060784182434781b6008425384c11c0e02840f081e7060b075c7a941478002003423e806d1e1e045c0378fed0d9243cc3638039004a00548318091083a45c47e384ff0bb214e4227814706d24842148c28d100a32b40358001026201b40e487fd0d8e1bcc364800d08fa00e403780611f1a3c3c7f687bf0406045c0c2845908ba0a4435a42af8422153c0c24291855a1e3a146c6c70de6003423e847b000201b482a8f09022e0a342d98e711f0e153c3d9428d801a11ec0378fe708fa4154363878101be0334038806b0a5246d432d8677112e409c27085df063a18d2006c0df019a01c41468305001a0a44918905d0b6646b2148c00100da01c40068f0b051a067418280390522417407b8727001a0a34000806d00e23c2c0ce811700720c14148905d01ee0abc2d7905f042213541a383d504561bcc0c18383226201c40378fe900d60184011833d063216c2157c28d001a01c40008039060a01b4785819d0522417407b811700de3fa4035806100460abc82f821109aa0d1c28090290632406436385b18f1e023c045900f1c060b8c18384748a030034146800100da01c4785819d022e00e4182829120ba03dc157905f042213541a380db019a102413481e10a0214e43754501804a005422886090ac10d1e03680711e1601bc7f480610746412c19283850ffe446a157c00d00e20a340008039060a01b4785819d052241740378fe90afa01ec08d88fb055e0d1c1ea8385074621ca1a3c071205208ac825840911461d8c20042af851a00040368071001a3c2c0ce8039060a0a4482e857d023601ec47d80f7022e01bc7f4822b01be036c18c90190d8e1b3c3798745036a412c8ba8e8b0d4a4274830429180da01c478580df01b6033403085b300ee148c29491b51c0612e432d867720c2022c075905b00f240a418e84dd0d8e1b24367878f0daa1d14108834920be0fe42d8420b819a009400a80b5089a0784643407781be1fb2006c2af00020a3418282dd007201c403688050d3e0b64006819d00ee3c947808ee90bc23c541488dc50ee2082c0f781191d9d0a46036807100de067477881c70072)) (q (ReplayFast.packedGroup 6 0x10d40cc811700c2230431588f100ee06d40bf8cb9225506d6035831918b505fe07d820309a6100488d8241070a0ff2063c1c7033201ac0128015018e113c253817f195a366469681b501f22332060c271018106d608b806b119a080c20e84d9012201840da417f80de01ac6568d52818f071c0cc811700de01ac0308025002a05fc045803f052236646a98d2d09b2107410181e901da031c253844d0a72156c2ae81450a021ba437986b1055a1efa148c17f038e06641fa84a7088a0b7401f806f00d60a4468f8d510dc2136420e86d3055f1da42444291813601ac03080c71a4234ac8ab831909b20a441088d2f0b5a3162148c061018e00fc04d808b022e01ac010911b06160e1436a8d25014207848a388aa818f00fc0458117040603b406386e082ff32b40bf41b586320c14185417f838e01ac6968ccd119a080c0358d9909b202440378d530332045c03080f9063218d4200911b0a9e0e0c1c28d8502fe167c12083f910bd05fe066801500f61584222862d016d046e02381470026071c0cc8001022e003409880df019a01bc0358025002a05fc0da844d089e11cc29c855b0236354c696820300ee35bc148831901f2333405a81f70ade367c26f854f1005046e00682af118222fc2a7811a855f141428388e111f211842fc88f4852300fc08b8d2d040607a40a286e90de6475c15781cd1b3e15bc68c41b580ee06d2063c6d70daa44841858185018e116414841b5808e13040bf81470026071c006806b004a00540da808b199a32ec39688090ab6114440384610bfa20320dac0470982129c0bf81470026071c006800100d606d46968d211976134c07e82d1042208246978d090ade2322168c03f00d601bc68f831900c21c8c180846a836b011c26084a702fe051c00981c70332000408b800d01b601bc03580610042080c0da8ccd197e330c26980fb0e5a0c6431a84010a9e08ec66781e1115609d62b781d8836b080c0a381990002045c006806f00d6018401f81e901da1c1403a86d50e5a0c2c6a983191add05fe25c83f4808f0b44412800d028e0b441ed80770026071c0cc8001022e01bc035806104ea0c1c26c841d008e35346938d691b020c6410180f9115d011e08b806f00d60184023817f1a3e34940da86f50d6a09c4235c2d91a3905fe023811700de01ac030817f1ace351c0da86f50d6a09c416c8d3682ff080c02381170262037c06d806f00d6018407c846b1a961a7c1fd831b0c6a10042a782411aaa167c0bf856088d703e4101811700d6018418c913d22361adc1c2827105b234ea183c06f00d601846958d511ada360c10180f906320fec1c284010482446c2cf84e1236a367213ac00d028e0b441ed80770026071c0cc8001022e01bc0358061004611ac6958d511b1235b41018419008e03e418c830b0daa1ad413a82711ac2350423a82f9060e1cd46654635840603e4865446b801a004c0a382d100ee000438a921b07b6071c0cc806b0b5a157c2358203042234ba235c41d09b20374037806b004618d4253862f0c420bc433b846b1a3e34843738d2e88d71364380841d09b201ac030829118ca333c2a7846a8cef01bc03580611a9a349c1488cc68c6b037c066891687b71c54048808b00d62094665430b8dea0c2c8c342d1801a051c105806b00ee0b4418c8013038e1acc07c82030332000408b80610c6a0f6c396824108020f2c40043db84160c640e386b301f2066408b8677036a0e1437d875d07b519de03581c70d6606646c283cb0406045c0308801080219dc11c46cf84ea461a31ac06b028e01dc00682d10026071c35983fb07f2082c18c80f90406066400080210c6a11e43968d810d9e08ec0f081e3228e344a367c203022e01ac030871308024484047808d0f7e35746898383210d18d60e386b307f601ac31a8d848cef01ac01081e103c6451c68c463587f2037406d83bb07e1140608b878f0dd2240a200c7130e1e44843c7830b88ba0612105c06f00d60c2c6a641478026071c0cc800d000211ec0a3820b195a100416e8f7c880301bc6568f71022e037c06690190d8e1bcc1578f990b5a46b21fac0df019a009400a85230ab61132105c147001a11ec00081990026018410583e1243600e40cc81170b5a0d160798cad1bc20abc75b420b828e003423d80010072066408b806f243616b410582af195a3fe2105c0f31bc1051e00680010072004c0e38199028e0a34079834507ea01e423e847b00de3fdc01c81170d8e1b24379876921e61ecc105845908ba129c260848920010fd6079847b08fa00e403083e105b201e4433806107c211f401c81170d8e1b2437990f30f66082c22c84c105ba41147de809122e10f8610180f3022e406418c86c722aa1bcc88887b308c211746e3434585b2045c1a280f308fa037c06d806f1be637ac8cd86c70de6444415787b3036a38742308e0f0b3647e43528e1e868b1a7c0798039022e07a403c86c921e6240a146c47b08fa00e408b807100de01847088f77051a378c04580eb05b23db4138834523361164874428d851a0b647b6428d80de3ddc01c806104e20a3426082dd1f4a3e0c048841d21d240621a2c271011603ac8cd86c70de644448b8818508b6030c8e541478ab6167c23d847d038e06640a382dd06890e26468846111b10d1e42e846110c50d1601c80cd00de) (ReplayFast.packedGroup 6 0x6036806b0012004c00680db019a01bc0128015004600040308cf519e2071c402874304ca00841fc840b03c233dc16c8cf315a6175427e8cb680c3037c0668025002a018429188a50041018606f80cd235a0184265802080c3037c06691ad08fa01b406d80cd00de3bd476e8dc9038e0b643a1826505ba3bb41fc81e115a63c12000c02300da0024009800d000201bc03a803908fa068403084a700ee486c77a8dc905ba1b8446b8f0480ef018406f80cd235a129c0d0847d00da01bc0108ef509820b747948f0509b2107480c82af0d8d01860d080f308fa00e403680df019a01bc01280150a46008477a844f0b92176416e8eed1e0a09c48cd86c90daa1ae403082930e12372203ac06b001201b462a406183d20f62011c009001a0004011806108f600e42d685b30b3e01b406f80cd0e2a32b476c8f211b8603cc0d082070ce246e403a406180460024009800d0b6616b4036806b1a0a1c84678806f19ea32b438a880e804701b4035800900260034000806f004a005401080231a0633d4269869f00c20b7467b80fd00ee1754680844f0122132c31782d9196e33cc180827110a22054425846123fa1a543f387f10f4e1bfc0d282070aa501862cf806d00d6009400a81c70ab633c4228844d09fe17242538cf300c20b7467b406180d601b40378cf504e201140cc84d30632030488880c700c10306035806d00de33d4138804501f6033400a86d30e1e1c6c3c986e10526145465b82f9068202cc0f0824280c3018488891cb0bba11841c488070d620f1409c834680f713644694023801201b4006847d18fd00860368c5f08f611f478f4009801a01c4004807b08f611f40608021004638442d780dd1d59008e009800d00f611ec23e8009018201bc7fb8001033a01841f088668043003403d8001033a008401140c1900a0084000807b033a00340118021000201ec0ce87fd001a11ec01c8009022e004c03780610b5a030406e8ff907c20d1206ec00100f60674006802110dd030603780611f323dc410884df0a9e0b746ca8f7c80f70024010800100260034098807b0336462c34f806b0ace153429680c10d6616bc06e847911be363206ec5af00d6237c6cf40c180d616cc2d688df1a5d01ee010800d00f6008e011856880f70084009807b0d3e20ca03dc0210ffa002400680010262037c038806f00d600943498829105e159c22c854f0a9a1a5433d867f0a5a1fbc2fb86c10c6620d431d86411062129432f866109f611e4283820b1b1a03742d78d268013002400080130d3e00840cd8833086a003441786950fd21f042fe85cb10590026009869f0042000400480c100f610d408d82950909046e000800d00260024060807b195a0a32060c14700261a7c0048021001a000440282d9023606746478179018214ac6304179833a1ff401c811700de16bc2f084590a9e400c7ec91710d8e406416e90468237004c402869f001210d4010800d00d6121439887ef0236201416c806b1a8601bc6a980db019a009400a874304ca0b741fc81e10baa35bc569844f099633320a3c0130d3e229c2ea860c823716bc6cf854f0a1d03062d5882a80f701ac0ce8cad1a59008e437807a801300840068001004a0054004819b0046113c411882f0a0e17e44184023800200240cd872d01f6080c25380c1004503760cd847d06320a42060c03f00e9008e009869f0042008c222856680470004004819b0042004c34f88330e5a20ac3fe80fb04060034269847d022e0184012801508a2178423084590d2a1fcc3b382d91172011401180c122e205fc387832507fa0902060c06f00d60612011c20300de01ac65c84cb197d0026010801323160024006847d0026000401185af0b62134c037806b0d3e0b6445384cb097e175416e860d197e333c65e8cc319961774108827101fa0c6404887d48047009400a88a508fa01ac011804508d5008e035847d19761304695841d094e1a7c26981170c560244035806f1a3e0b74690831901fa167c011865b0a2a011e1828794804701ac0378d1f00c218342ee82d901823472004c00d09a611f40108001022e004c06e806b004600fc07880772316046c69584ab008e18bc31082f105ba348416c8008808f01ac0378d1f00c2009400a844f1046176468e80470f85046e01280150236113c30385fd1166141c47384611215046e2d780f109a611f406e8023094e18bc31082f1011601bc035806105b20b740048d471ae235b46ac88e504221074367400980d601841bb800902f5031e22d91ca80ef009400a84bf1149011e13883190146117c36b81790755008600680010026051c023811b018e134c27d81c700de01ac03b82b11a3e354439680910042061616e8d46804301ac03781c71a3e080c0cc811700420ab40c290cb22420c6c3898d4b047607840f191471a150ab6035806f038e347c0cc80df01b6153c6aa82ad06360c746a58d570d4a398c2cd42ad8406045c037806b00c2100488d824107060fe41fd885f1a9501de0238e6300ed0a4607d820309a6045c035806106161e0c2448c62836b448c34a407780ee004c0e3814700d6315a03bc001001a004c0a380470236031c01280150e5a2384230854f11ea01dc2538507089e17e447c4077801a00040098147008e046c063872d00f623ec34a87f30ece202407d820309a6))) (q (q (ReplayFast.packedGroup 6 0x213232cc33b0cb1232e6b7903b08f64102464cebf1a45230629a81d51182231e3fc8578918315cc2ba847103aa09f245fc1d30ae922ee84c88ab117522f634788a70d0922ee0a7837a9173108445548b7875222ce09486849163034406783f2915f053c01948ab86be0d84019489f8886227a453c363114d22a602b8ef2914f0d9401948a580ce365244fc165113d1ec67f78d7d205e3c443d88f8e914714142d5489f8e1a0dfc1af8032912b05941c0424583a609140fb489182ae0e02447c68307492206283908890eb074c2bc487397ae14145fe48718d1214da090c12102461a12437c0d301c609aa29bc3650749093e127853690db08641f9486b8492039c05491de90d314d42ba48678a161e445df48658a6611c2428c02710a1218e78f8cfd08fa3c6a430d09703ed217e15c83a890bb10841744859877e3caa42bc17d08c2155242ac84306f1214600b816f0f5d213e1e1840e909b034c2ce484b9d8a1a9a28ec51d0a2e039a424c17d18f1211e3e091c480ef16fc03b473b8e7600ca422c4410a99210e14c82a3006520fe1e58f2a907310fc5f3483588760022419c43f087a2f02417c3b3105d201e3e487c10ece1f6c1fe88070cc1208e1b888230b2920c605781fc905f05941bd482d858e0ea2415d08d20461f6a414c50b1e81118e28591c308c520963a386fc9047434c27b83709043006c016816e903f13bc2ca47598f8e1d64242481b994e113a40cc42d231114ae29585d0902b141c25847bb8f761b0484647c38f8615e2407c0e30a45203609490708f6b1ed42d148098d161aa2403c63307aa434a402c3c52011128627784a090071394250480182de1faa3f1c77f0fc51ffe3f5805703f51bc609f86f08ffb034c2cd47fb8ff6168a3fcc4ef08e11fb621c853a8fd707dc0fd8101016d1f660c883a28fab056486b917703f51f4e27784f10dd51f0e277859a8f7f08640fb47b3819603541358f348f5f025404981fa8f3f07dc0fd810104d51e6e07285948f3311143cac42308e11e4e032912c8f2314242828bcc8e170564385478d82860db23c3c09d09651e068cc8a2c8ee30d04330476d91522214846475f8f464322237c42308dd1d2611985a48e87153439ec1590ad11cee34785c10d091ce60f8854c8e6b14142d1472d80b6113a393c4610e4705f47854721886a04c42a6471f8a5a1c6e02e871580b21532385c25103f91c2602e84508e0b04040594701827a253237fc35908191be634783a88def038413146f1a306480228dc51b0b691bae34386a68dcf0a3c43645cf851e21142e746e19f76173a36fc05501751b5e147836a885f10bc8f346cf8cf615d235cc2bf0bed1ad621885c68d67139423846b1887e002233bc43f0c0919462fb860c8c9f08cc11789a48c77142c7c64179813200cc0b4817886ef0ddc4f94635846624922ddc4470b7518961da83a28bf3047c0b445e1800222f22d8c3330b33087c1f94583805e00740b74543a30a1a5229bc24501cd14ae3b587c68a1f1a2c2fb4501a332286a27fd17f0a7913f60878528896b0a2c8a4446b89e21952231c7db0cbd117e34f8d22881744d466f4401a05a3dec2d0902e87eb050c09f892a87c314dc34243db887a476a105c143027e24720f5c20b03d50f6621e853a8757180c5c14389842a039a1bbc23112d90dbe0a1836e866309fc19882f686e31a1c35543478286460c2a14273811609ca0d8c05d03610d1611281968617019c3ec4307902e46c2182c08b23d50c0e033915a85e304642c140a38082028a168c32d2289008e110802284eb088413a42b1807e1b820d4c21703510abe11191b2855b086c4e34295877e3d92149c10520dd0a4607587ae81b7088406d428d82ae47320bdc33108c5051e0a3861d02f622520ffc0550551069625084710a5a05e6211854c800f177c003414782f6051c0bc80910116023c48881ff0c4a240414783030e721cec3a4875f096a23bc21a843f11b614b40d2420ba19e0db20ffc9110c52213a0c2c5090b4505ee0a38179051a38640c281ff0c3e05e4048808b1c3212d40c2817b041622020ffc17902f607fc46d420b887e082a146c7910e7a0a44448861f0116023c447828d10850a463118890851b0a3c18141ff916e024404581fe8417024404588b103ff141c21c84b30f1a1e7c29d417b82f2024404585590416187c0ff8623051a141c21d817a851b22ec42d884683ff024404588b103fe241a105c091011622dc48981ff8a0e3b4a0c2c1790122022c04788f70c46187c42688f3051e0c0c39c873b0e921d7c25a8435087e23540c281a58a9a04c41b841858a5a23aa0bfc2590b6905e60bc861f0c56232a0bcc179118e1884480417982fe05e4311862f119505fe047808b051e0c0c41c873882f32124310884e828f05e442b814710d20614430843b02fd061630f886482ff0244045850702f712cc3c687990b9505e642c862110c9051e30e886482730f9c173412da23e1a6a08dc6830751037e0d0803903fd004627883350c32194a003c011000d037602c817080c300dc03040db825a1e1a066c271064a0aca063c52d0ae90306110817280ef1704019407589521222037c5eb23e901860758f7900f100961f986f907e1008e277856f0b31008632780e50ca10056128840e8027015c059400d80a24722004d1db0d2d) (ReplayFast.packedGroup 6 0x81c37181251c9d01b60768bad04fe026c47d855b00da0c8401b83f90b3e08fc3e58712864316b467587cd13fa33942a78cd1024a031c4ff406d81da2eb42ad809b11f609fc1fc859f00da04942a285ad0dba1b8c11f83210e1e334467587ad09be318a190c6dd006e01a409280ed01160fe411f87110e1e1b5404f82f9064224840cf8e3909be15fc3e7878e864301a409280ed0116117430c878f0f9e153c1908eae8f9f0c8471746dd824a1f346728e33006e238a036c7cd01da2eb42ad827f07f2167c36e8201047e1c3c3d6806d0b5a031c75e909b1d72136c2c0406d8f9e0fe4076827f0b3e2eb42ad86dd040208fc38787ad0e22443c2d6910700da080435d8e388f9f09fc5d6855b0dba16b403483f901da09fc2cf8201047e1c4436a870f175a022c063909b0f9e33ac7578ec3006e136404f878f05f20c823e7c4df07f203b41008707847e1c3c3d6858086430c6c19283210e0e0b7473a817b1d0d1c1e1158413059639da36ec7cd013623ec076808b07f2167c6698e4900c600dc2d68e4f040e137c11f87110e1e1b543c7809f05f21b740368e47064a0c8471f817b1c811b766928e210a9e248213fc27f12f6152c2ad87cf03ca07a41fc859f0a8a16b436e8e4f040e01b43838e2080db01b4111909103220e3c1cd8397073e0f8c0138019005e22dc28e85d3089d1b760f481250dba1b8e10382031c711b7609287cd03c207a430c86dd1c72137c71946dd806e03b41fc880a8c33049401b80ed07f2202c10f806307f2076c2b984b909ca108c3ca8d47036238ac71287d719ea18622bfc21f024a018c076808b07f21c1c71c81db0ae615fc25c84e50f2a1b746a386e31c560c5c30cc31d1c52186471d4707806e03b4405427f92f6152c3e680ed175a156c3e781e503d20fe42cf8ce519a6049466882030b5a33ac26f854f04fe34cc12087070e1d09fe3e68ce50b5a33ac26f80690116167c2028cdd08ca0c5418b8319063a336c66c8ced04fe184417b473f862e1cfa452c5d9198d204614384748f9f08ac2078bad03c225ec6a5854b0f9a35543e78d4701c6139404047cf9a962eb44bd854b0f9a35540f483f90f9d202e0cf8d508f9f156c09287cd0a96022c2cf82cd0f9e3abc7478ce11d5238bc73c820709be153c0cf88a48f9f03b40458d5710221f3c26f8ceb1c72202c74147cf863601a410280ed011635743eb87ce9abb01a4102878f0dc61c3c36e8241033e33ac631c54f0afd20466318e2b1cea3a642a784df1021355e6728e331d26202c73e4d5583ca07a404d822b07f2393c6698dab1c92081c26f80631aaa0b7472187d705b238f26aac31b05ba390a6a8c8ad0481352e2d6897a9a8f131433a81110a49350e20e84d908d1350606780e30a491e5627287949a7f067c9068c6d88fa38ca4bdc22b0ab6152c2da82d703d207945d68c6d12f534260eb8c6f80323422636cc5318de067c0928c6c92f707a4115897a9a7700bc00c86210c3e113a63ace491c9a11f4669497b98ea31cc629847d130624ec4bd4d339a4204947224d2f8442075a695c2250329318e631890b19b93496710819f19a5348611588ea9a3f0ed420a4d1d811e02346e74d13847e07348878710975b0b845d648e9822e23a2684c02f089d33de018802f19ed2eb61158bad02121052474c203033607a401f88e9048133de1b38ca699eb023c18b82fb0e7d2eb62ad800c843b1e7c10b81f6824b049410e4a23809a05ba4fcc10704d526b60ca9071019e00648e4492b92562eb44ba823113f124ae4958a23045e26b2495c235046624aa679c4230ff133c627184d70b45338e249857899ab161c2ba4ccf936a303c2ad8c42999b04fc9074ccb82be0e02664c251107d144e2688512998f01741544cbf824205ba65dc8ab0066052c1bd4cb982ca4382218c67f0aea15e421887f8910b141c21d865f110a172a417c35d105d32de3048630996b126c2b94cad875a4382654c3ad20c9323e07e84d50e7d322602e88d6990f08540eb4c7b84324422632c0632345119e26c841d08cd046608c82010399318e0d0819f1c5531863ce877898bf000443d45a987760e8a11bc7f30ece1fc43bf82370b5203f42014c5b822e154a62ccf11243a35f262bc6810cf20ea262acd490bbe35da35dc4df0b01033613886bb0199028e07780a2835304740d4481180ce2042176c32f05d9001639486cd00f200148e54355915640721a6c355069a039a5fec6870d4e0cec1b84bd7809a47225e6c68b0c9a1aa25e0c6d90d59113602d844c977f443c8834ad384c2269250dc13b232918f631e8eaa938f0cbc89c49a587d60fa4073493b8b0e16d20c5c18b075103fe07f80b6924b429c0fe491384b23caa488c8d70af1242e0d0819b19ed241e3408679074d240e15c8288920303542cd48fd807e0c2a47dc25903f923e611383f2913f112444f48f7842a077a47ac05b02dd23ce1b281de91e308640fa48bb854e22ea473c1fd03f2053c47348ef86ba42c2475ce2d1a46489466f48e9a1ea0512473c095006523868028df51f65235e04c88d691bf055c135486983aa21a246dc59b0aed0cae19582ee901f033c407421d843a064246cc21f03bd235e211803291ab039417748d186660bda13bc54d0cf61a0c298908f0ab609dc114c3a904520e92466d00d1ab611ec807484d819e)) (q (ReplayFast.packedGroup 6 0x40b423f90269aab06fc6694d51878a22426a5c5090cbd351e31c86a89a8b111c2a643b186ba0ec40ad837c875b0a7420242c586ba32a41d682c508192ad6017801d02d12a1e543813d027e275a543ca0d02762ad253fca8714fe14245334d3f813213bc89b4d37865206ba69acf0f1d4606746bd481f8442207a1d3c67b0d060e9a2dbc5bd0b6e1832699c6290c5e149266ec31f19b9218643081c89a4b089c2cd4d218066423c4224d1b8d0219e41d24d198676450a68ac0f91a29033608b8385019923c610f88f09a2f015c46b4777830643e48cd407d807a11fc03e46d18bd644ca233c1b3032106262a7818908ce000c3bb86d11a2d144e01e847f0a25345e23e807c9a2b0c7489e4d138776104a688c10f0cd613ac87d4d0d884201ba682c1111a09342e2748d078b5a16522fac575094917ce2f985f50d0906260c490b708cd11a627085df08d1341619791629a0700748e44d018cde14a2143c28705ed33ee3a2834898cb03dc6324ced8446065a675c41b0911339e34985689167049c4594ce58366463a670cca7217901f607b807c99bb023c6a2479581fa0c9c23e80068bd312e43ca45e58bd21792054c0a903f9336e0ac8172946b0de4870805902d507a60f48da8938703cc8a949bf937e0bfc17d8dbe937f36e417e8ee2925b0fd44cb491b923624b44e1813f137d24b609d813d1469246e497891b028624b23cbc6371ae9144e07b87970a2533660cf818699af04fc55449db842e0642023c4a9008e144e25485128e0325ec34243f587ea1c044ed4cd382162f5a668c01b198700c42284cc182ca1eba65ec1570f5d31d61d88f5c98db14242d548e79d4639ac7468e8901fa37c200fc817003e024c0158027002e00a40b588e702dd236e06c80d50132025446d4c6385fe0bf47344bad8132025c8f94aa3813a12da50ac093012a09440fc4a0f9f0a067c7834a03833a3a6a46ec0d901aa205c2ac859484ff237413f49c7938e280c65e82fb1985280e17e82ff1a6d27fe06b80d508ae0fc24fec0d901ae026404b91a0939f152c228490181b224024e3ccc11a6a0c046ac497b806200bc1b34921853a2242485c69f1dad23a60178533115b15e46978572911f123c2c28572907f040c05a4137826e0db2405c5850b691fe610381ca8fc313c470d4291a3020a423e7c107009d1f3615585e28f9718a422b4733957a142c55146e18dc212da38ec4bd020a1394292471985961032389c2c305c51c4612f883e8e1f283c09f89d88dff0efc37f4707879a3832376c3950d091b8e1f781908dbb048401946bb874a0ea411188b703211ade2bc80c10ae519861a0866107fa18cc8de465580363ec230cc0f5233515fe02980ba8a2b0a2c84a4511820e099225fc4f7138d1176265862d22ed09d6031806500d233fa137c3fb06361f8207fc6eb1cde434a025c04b01fd08fe27b823e83d307a413782748247047c0918574880b0ebc83241e983d209d21c8c67b111d001e2708006867f008432984f70d550cd619a82f68643139c0e742f1934a1aaa172c3cd082509fe6d78e5d03ca392213acddb03c63742137c1e71e6504b6096866280db152c036423f867619520bbc02d02d104d6015844e823300dc04f40a5850e0bba036c06d02ee03b45d6827f0a72167c1fc88e9014a156c04581350b5a0b5c11f81251a56046468a8d0f1a3201a4269838f072234446858205064a440211fc0ed013608ac1fc859f1a0633fc47584d3047e08141008cfb19de101404a8113121609bc68084ab05621b6c38e85110a2a000432e8c8b1a0d09be25f84ef0ade47ba11fc03f01da08fc388910f0daa028425384ab1a0213bc8f7856f0e6633ba09ac06d01da2eb413f85390b3e0fe447480a5045616d43e681351a0a33fc10384df0e0d073610f8080826b08ac2da87cd0a8a01b4076827f0b3e0fe42ad8125228204d408cc201047e1c448878118826b03b45d6855b024a01b40bb80a5007e026c47d827f01160fe42cf8d1b1a2a343c68b820700d2107411f87130e221c3c36a915f013e0c5417c81350d6e09bc17282ef1a1904d608a813520e20eb44e7417781da2eb413f809b11f601b401f85390b3e0fe447480a50456156c12187130e221bb436a814505e2028408a84a702ee16d43e681cd032241c41118d41076a3d9a0e6c3f901da090c38787ad1a0a33fc10386ba82ef16b48c78d0319de12ac13a8d00814b167c1fc80ed00da00fc13f81a1115a090a036cbad0ab609fc0368321014a08ac2da82d702ee08041018c75024a31b471b4177806e08ac2da82d701da0fe42cf823f0e22443c0bb8d3f024a463c63a8115039905de1fc81ca814b03b45d6827f0456156c03683210b6a026c47d83f90b3e33a40bb8cd10406029411f89211a4215fc25384ab0a0e339c30c8a1482ef0b5c07683f9024a463c22e8c74814b03b45d6827f0456156c03683210b6a0b5c6728ce909a601a404583f90b3e080c11f87110e1e1c6436a878f0e3a05dc36e851501420294020833f19ae0b5466e46dd813623ec67485b5094e12ac2838ce7124e1866211861d0ff105de1fc80ed040608fc388910f02ea33a416b81771a4215fc25384ab19ce13bc8f7856f039a31d22bfc7110daa363c0504321813623ec190445d822a080468943218456280c49d89fe80db156c2d6806d0402) (q (ReplayFast.packedGroup 6 0xc641c344b1962e14b458f8ed11eae121c24d8499162212c441d86e09423317c3788b23162e2c942c38b1f10fe25448cf8b130a5a3b447ab848709321a645888ddd232a1fa43b3813114221e2c2a68435096213ec4e985b50c9208ac71a86ac8de3157c2ac89510de22c4a74ac6410f493a4e47b81fc8eef03d43bb48af98be058445748b391660642748c47b1fed3a3e84081fc9d170b546544e8587823a0e12f840e9d0315f431986a69ceb059473a4e7f9ed23f242d08fc68487348c6be85a11af508f609e8676817f090c05f823c9cfb11ec7cf4db3887a36ca73dc1650a9939e632986a69cef05f463b4e759c961a0c2a64d958d261774306489982ca22262a6868306f5143e2de86410a1d220e4d288b490670f2c4194651858e194243dc0e50f2514562ad8fe30d06057c28a854c8dc31b84588850916411b86282850b166114561e0815f0ea2057c7c0805d078243844418fe306c239d428a86e1000300cc000887a8dc3057c7c0805d1fc60d8434188450846110c6ca88ad16b114560af8f8100ba10d444483c121c2220c7f1855d05160d843418e750a2a293c44c8033164621146ca8b3313da141404e86e090f721ec019451582be14547c04d9582be0f0487087eb04a207f484b8d9491130f040af90e111063f8c2ae8f8105160d8473a888916d639dc21a805d0066110c8958b629cef0f04444815f1f023f8c34190e1110639b402e854c9ceb0d7c7f141e59a5642441b841e383c6079c0f28e6083c7319c0f18de284e7106c1394389812a0e22077c0ef1c0e03f46fc40ef81de03c48164e7385f6379a3c9c6a707ed02360468792811f023c0468f489ce303541f94e6da11e1532734c41900d2138489d4e658d0a398e29a853300653966354859c9cab0434204835a9ca715f40c2481588762052728c0cf01a2161c01286ac84ff118413f4e4f9c9e3b7c1008ed49c9f08241018f3c9c9b16b42904c8f8422323a501ca031ae539260bd90eb0749391e10f82ea9c8b034407290768dbb033c071852880d701ac02686dc9c87170c24d861a92932a1c49381431291390633f86130af1318e6318c669c7f16142bb44bf8d5212fc3554e3d807203cc0d080789c7704442944e39881a2b4c20a4e37875e4382717c3bf122538b6341852f0a62210c7254e2b8a7631842404e298d1a161c3554e27810e0b8a712cd870bed388e28486629c4313ac2944135802e04d2508c9df02762542496c21919610fd61fa892d142204ec55c4ab7804e05a20b8c02f003a05c24cac3a7066e046a232c08d09b611924a5c297053e00ca387c94b0e1e04f409d8ab69297265449481431295387e17590d103ad387654d89e902862d0270bc21f1961385616583310625383e637854c9bfb31bc45646358c6a2ea450f822f134d37d64d489710466249a6f9d1dd0ae537c633e8683050d1e463c88ca49bd7049c67641dd825607726c6c0e301ca036445383f082bb05340ae803287bf16f46c6421384260f7a66cc20319b123a624888e89387080c4e148c1805a2302680c1111a01119e10b846692430f14490423f8d4a08fa63dc32d18f520960f9882497d307b45f44d1d8116347245bc365116d230600c88c09bc31084215854c95e70404579481f8ade207a6eac05921b5374e017907107320e84216411985fa04626e8c0570846130422743df86520f7a3aac3270ea9046e33d811a8fcb1f9482e4dcf8cf21a044334dc782c6054403b46358c6a08c411a89f48c6b18d44b747218d361fa43e091950e42172a3ddc735108e1eda2d5c7bb0b55370e3e986529b7f0ed445a4dbd86ae095420a4759a38a10ec3ac45fb8bf614ea6dcc69f1f192bde10d8af69b6b157c0c84db38bf60f626d8c2bb057e194a0dac6330369189615f86249b5f04f47964dad887e17ec8d34dab8b0e1baa488c68306c6075c4884cc399860aa26d4d0171c160bf48184a0f941e35ca680c4eb1a011d5627085df0ea9369e04085769b4b368c073859105e1368e2c786470d4d3636320861b0c4605ea371c68d074a1b8c1d44d8b8a9636324e7c05b139d26fe6c589bf1b793686086826a834705f40d14d9f80b6152c861816e8f9b1f341d14d9da31e0dc26cdc2e31b330cdc1614d97876641926cac04b039122e61f382c4916b22e4355483384b619a232cc28f116917867d68fbf070a3b920ddc33b044e1a940dd83f6871b20cc5e4843b17c106ee2f08d950d4a07e432c81fd023e025406d81bb0d1e0e34342838b0cd30d5c20a45e18d4a178232cc33b044e39fa0ddc6a509ee06ec30e8658871b01dc1c6804d0cce19a40894d959cb2322a4f8c13b027e27c26c9c52d09261adc2a64d918d16162c32586a69173103c20684bf0d5101c603888b89b1f075c0ee82210ae5137626e8cea9b1b016c2c184509b17026c4df8ee106023bda6c4c09b05fa238269ec0370082010c69e4d87885a42e26c2c01b005a05aa6c1c3371e051bde06886f69b03040405c4d718c7204e26b7c3c106f135b634586aa996332c43554d67963208d45804d6389ca11ca6b0c1f900a607da477c21904d203441f8473b86ba23bc39d4d5f823e07625f4c11f042a0762412c10100a602d20d1c13b034620941b64abb87664382433c42d05d11e46433879117d11cce3998aba9abb162445f4d598062188417a4d579aca) (ReplayFast.packedGroup 6 0x317c4a5415d98be05724d2cc5f1b19254662f8dc69223317c48848b598be22d2482cc5f1a7d23be62f89d280ef317c03b473b98be1cea46bcc5f224922f662f8d169177317c67048b998be3222455cc5f1a09229e62f8d18913f317c690487f98be22f22dccc5f0b7121f662f91c085e3317c17840ff98be03fa1a6cc5f069921e662f89a490d7317c569435598be0d52432cc5f197518f662f863c849f317c127485598be235a13bcc5f04ed212e62f88ba9087317c42547e398be22aa3e6cc5f113d147662f851c8f73317c45347a998be21aa3d1cc5f108505e662f81788f1f317c87b42d198be0b423b8cc5f1905092662f82488ecb317c63e476398be3b123b0cc5f19151d7e62f8e6e81cf317c073474998be423a378c233083d10fe21f89768dd31a7c78646e18b0e3d5a33ac58719aa21942bb461798be161c41e817f0cea147c28c89a522d5171676681808aa320f42a845ab892615da2d3cc5f02fe34144ea45a398be038c6a089d289631a34258455398be1a2c6c882f08aa3317c343858717fa0dc48f183eb05e214743e98e3f02fe020229cc28b0a0704c47ae44b385ee0cd419986a88963317c1f38dbe87fb1a3445c43d7851635421e4c6470dd50ee662f888306ae38e21d9c5bd0c82186a1c3c0bb1902014c2a642e5846616aa0e6c493039a15da019cc5f1cc632d401942ad8b0e19fc33c85730c2e060211bcc5f0b8908b612e893a8303161c353417598be21520a0cc5f0532210c2e18e64825b187c306406d964a2c5c58f812d160205d411581811632161c49d84fb045a2c8c34a87e90f160ab435686a707d619ec3108cd50ae62c4424384b3046e050403681730a9908de1168b25162e060458c8587055a1a9c33d8b230d2a1fa43ce823716250ab65928b1703022c640ba822b045a2c8c34a87ef0d8224ec27d8387163d08b662f812d16022c9458b81811632161c0ba822b12762c7c43f868717fa1a7c6d281110829060658f861d163e18840c0418f8796104a0c0cb2116221b840c082ad1646063c59286ad0afa08b2156cb2506e2434c2be8633076606120c0c59f0a421b840968b01164a0f9c56a81810afa08b458a8b11164206143dc87a3219225441e78ca4845b43145914181964a04b458083eb0dc2167c2908b171966060459181411b4e2c542b080c7072631fc0c9854f195d063e3198695223e352a0c0c6e10b3e14840c0855d162618242584181964a04b458083e715aa0fac0ba8b1712a208c44ef8869031e31fc0be8b1482eb2c940968b01163e0604591822d02ea0dc41568b190c42148437082e5080e32921d9c7e31a950b9629086e119190ab662f812d16022c940ba91c715aa21fc58b8b1f03022c8c3438da305e20dc42af826112a22c548488e7682eb317c1168b17164a04b45808b1f03022c8c3438da310fe161c58c81751c760b9425f82ac85cb1024156c749191905d658b8b25162a161c58c857d045a0604591812d16022c7c0ba813915aa188430f84b10dc22c4c2d3855d0f721d7c4a8417598be2c5c5928b150b0e2c642c8857d025a2c0458f818116461a1c6d1887f0c66190432486a5163a039c156825b12a216943dc87a30f5243242a98ad502ea0ee43e642ad83022c8c09682e5160108b60c0860b1645060658f861d164a08b484f822d164a2c7c0c086930d4e1904306422d8c3e2c7a0c0cb17164a15f42c389051631050658f822d02822a3c58f885b0dd105161f3801482831a5458f861f1636188458887e90f82408c2e591a9051610d473a8b12825b2c7c0a08b23025a18743118b2114821d8c20f412d84562c5c0a08b23163e2c9430e86210c462c845208341025a13ec370893b163105060a28a8f164a1a1c1d983c90abe2c642ae8b130b46277c1198c85037a06cc0a0835d105a31d20a0c3b3164a051454783c90abe2c642ae8b130b46277c1198c85037a31c40a081b318f2071462e8b150d0e0fe458f887d15aa23bc0c083711a8e32741568b2107ae32942818c648767051454783f9162e25441fe8d670a722c4c2a88267190a0ecc56a8b1502fa31dc6959097018d154658b8539162614b44a883fd16322c940a28a8f07f22c7c0b2854d105e187456a8551162a188469d86e10a4205f48c78c7e8a730ff458c8b1f0c3e1bc21fecb1f0dd22c5c59285871b562c7c31c8b2106e20f54319834107fa1d94360877089632c6c2cf853909611bc658d859f0a722c7c30e862109632c443708521089612c22d1c539028a2a3c1fc8b1f162e2c9480e828d0d0618742a886210c3e2c4472686e108962c6c258c43f195505160a28b2309621d1c1b585a3051e182458d45a38dd22c7a258c4b116322c940a28b23163e1d843db86f10afa168c3c790d307aa0ff430e84b116322c8437083410c5e29023c7c6390e93188437046f1964a05145918b1f06e21bac1ea863907fa2c841a086e98c4629022a8c687117e32c2258c1450de22c8a0a2c69309620514508856889632c7c34a87e90f3a14ec30f8b1b087e188458843878c6618e432f8b20846f2c7c58b8f571622469c116c61f163505168ca8b17162614b40cc887910fa04c42ad854d162a2c6421a86951bba45243f487e70fe21d9c14180450f161e9c3bf84b10afa168c3a485a50aa2154c62d8237045a134c0a286e90de61e3c0c183d707fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc110910c93e323bc1bd48c78a5a231c063484b91323304221884a8417082c4f889689e0719ec3554ed597be47145e34ea99d5205aa543c50b14bd25264a48a87132531162858bea97a731142308bd290af1a4c42b85669cf72a6c4f98b7096f3369473d429b854a0a6a42bcadd1e2a257c34a87e70f4e01b45bc885716a1395663585b492472204036464f8d2618321bbc9230c9e0ddc5d248ef8d063c0a1edc83d11dd0466075811885370f6c14d4deb8cfa3b5214dccc1053536261968e54918300bc4604845872e37aa297c52f1089033603380cc831311f40c4404789a2011a488c365122128d61ae8a34943b0cf46c4445d82021172003c327000d212e4258ee293e7216c526492393e6248c11a8a1c9e7b0a2c79bc69b0fd21d1c1b58a9a9e03465454d4e2f85aa27524e9c165052a33041df89d31c5e3c026f8c05b1bf51f36855907106c20dea05ac62f01690f6e66087cc836b19ec58b412982520f6c2fe83c5053a332c0da475b970a19f476a8b5a87b704a434983db0c5e0a741df8d8d06a21d6c05a8dfb13aa15aa3adc053009a385417140b586a236341df829d112a059c3ad8e15016a040420a475b9fe60a7417191f723921d6c0688df087b717f403683db02520eb478acb850d161a4c2b48f1516b53cd6736847101c605cc74b4ed58d063b5466a445380b6114a799c43d087626122a4c0e31cdd04a62fe8128889b1a146538549089904a630081289e531a0c298852f0f460df24e9c9d3108a22ba793c43d08762c9a77fc0af00bd04a60948b809ce3035c7384129970a3bfc094855b036b0f6c03641298d1606d477f835d075e0afc1d486e3024a04a466a8b5a9dff01b477f83da9e4714a42664f21a3f6000277fc1b5075e339c0af8f5d051642545b841b58d1606d41df881d1dfe20cc441864b0d4e163c5ad4eff836a20743498eff0ad13c6e151805b070106d678d81b49e3f1a0c4228f029e3701b434a8f1b0fd13c7666088af0882226278dc7c107b6057c5b88b5b1e2e3e4a0dac68b036a339a78ac52d0b0e335470b86aa8cc31fcc3b387ef0d8219820daca4d16b62c341a081b503010f6e5b8869507b62d02782ce0f0f460e02781c35f1c1e35143f14991980205f44c8492d925a1aaa153c3c50fc60a9a6d7c9e9168236bc4af4e93877e1a0c298852f02e939d612c88fb023e07e2430c3cb04a22182432c0cf1d250a9e432802d02e90a6e0b28e750a9a0a9c14d48ef8b0e36443d2864d11dd3c061df89d506a218c2186c11f02dd015602a830d20fd3bfe1df8ef69df706548488217081d3bde3458d9107712f065e084109b870d446e14ef389d23bc627587929ddf08cc6364eeb844a088c3554ee99c8e087c773c17306f522be77182a3053222ba771c379070205843f148af915e1f8c1bd4589849a1622770c7fd1da12c061af8b009dbf00740594df38cf237ca14dc29b0e913b562c38e470d5535461528d509da7110c1af8e0e9d9f08842cd4ec998ea074c2c38cb09d8f07242b34ec587ee1042761c43917e93b0621c8bf89d7f06f40e0840e8f3703843cd4df38cfe161c6f981809a37346c4594ebd81a60d6a75dcfcf03f13ae621987b8992747d464986a69d6f04840b5405580aa01640fe4eb58ab61d0a758ca110ae53abe15284049d5b0d444ea45898b1216d2755c233114509a606980e304d13aa6866812098cb1a341f78c648a8708bc2a14e99803202da74bc0c709de39b2749c24703a646fa73bc247081d39be7c98d09018d39b629686b6871f0e3c1d447fd819e1ff2732c05703f9398e29686849c7f01342a641c7838e06cc1d44e3987da039a1c7c35d071e064408e837a9c1f059c7074e359d82039a716c51f0a32039a2cec59d0b6937562968dd49c4b139c6c343b7a38e13dc09c4145876e051212ec25d114d383e0a980009c1b0ed41ab84128e771a3c15f83bb03160ec439d418b86ca062a447c5850ae6223c0bf849509321aca6eac71f0b2d371e08e83a887630a8c1d8466984c219a26e1c3cb235536fe1b68a9a831f097c0c74da59982274a6c6c3bf0ea1359e321864501cd357e1198c69813a31a26a3c59106e2087c06343dd8b2a32c20ecc3dd03b2357c70741a38462068a69fc3cb1c1934863b883129a330cfc3544d17845e107a097c12f1a8a0002670cd0519c2434a682c2270f360fc2670c6870d4a0cfc070882286a70d2c1a980e6997735042da4cb58b6a35046584cb381a2428a655c6ad0432009264ec0d301c6098a646c0572101322e6e08ee505fe3be2644c409097d12be11b861a895b044c43c44a9895a12bc25584a91c0112be82984af1c0912b67039063095a4152641c3e713fe21e263ec58d18ef194c3564c7591b2077c632c58d0d55317e74981fa98bb077c0fc47018e0211c262dcca715a52c8e3758bfd1b863b42590ccf7089d2c4634386eb17fa2c446584807900e172a58ec3ed179923c665888f10d550876092821c96370b6c4304b178cfe1a0c7124b15826647dc0fe4b1391de0924073810503f9168e06a80e101c6087c10c85a311de13240fc47bf843e1efa40dc81b15a52c460718652960336141bf487d86ae21f256ac0d10a4902e608180b895a7317c736438998be0e22441cc5f11052a3e62f8e649423317c73149df98be37524e9cc5f1c5912fe62f84be9297) (ReplayFast.packedGroup 6 0xb142068bbb077e1bba18fc2a5063e014c1df84638b66105218fc06f00a6071c3918d530c1901be0e38c0a80a70efc0e38bdf027a0d641ab8351069e0b546548b0108c60de41c0861f0cfa1a041b0832b1bf60074029806f18160b0c30685630c4235bc43d884f15fa1cac64387f51a3a1bbc5208bc3130612a43078c8b15ba2f1418f8991070a2ba411e89dc90f721ec641864707d6162c3c94d6f9c9a16cc2928d411de2213a605c6030acd01be0c9806f0c3521ee19589f507ee149470d85892239071e1df81c7195235bc1af8d4d038e32a46b7835f077e21ec73d8c0a892f0af4073840d092e0f7c4fa4e7b8c062e32734c1930bd6186a43dc13d038e187c43d860d1f0232a40de85611d0a188440e83bf1dee41d46a082270b69397e0c986ee90f7071c7c081bd077e32a409e887b0c0618244278bbb1c5737c46b54e1d8dde2f3a0e3c13d0c3a071a257c52509d6235c06c84ae9bdb44cc30d41c7877e0b548d58561027a0b546a982c7038e0efc206860310f60a945dd8ded1be318842254ded877e35ae377806c9ad33fa423e8fec9aa70f0c20a4d4f83720e026a6c3590c022e326a5c05b1d6d32ce02d8450827b32cc09e860b0acd2ef622586ee87830f045de840e996704f4388860b0ac1300607580f31bb526c64d88f8c978b3eb46f682ff1fb52eee57389f5039d28d6814902708f635924c8d04f1bfe412c6b9904901d6177c734431f863e0c9c192901a86d30f0451a413d86d2159c1b4813c8eb72eec5e24369849643043ad824b077e0e042b08609132201b2125c3f906d20a94600824a987b0da41fc824a985300bc00e816a984737ec1c04c1181a203841324c0b878246ac2b0446d88da039a604c51d0c61300634981290c192f7e3e6835d04d92f4e34791ba871f0d7434783a507ca0d74347838e978f17bc216827d1b0d2f166a98d4d08f2353a5dec37b108a07225ddcbbb08fe11f47fa4bbb9d223ff25dcc039006e319a0e3c35d0d12071a5d4cd6908f235aa43dc55f10f52e5e23f847b1e492e366cd840c946b0b6c0df838090f720cc36e8a35214a13ac375887b05aa41941c090751d7d21ee36e869d082a10340de8abb10f52d462a589f1052a18c250fc04f2392059c1c047e58fca16cc2d68415081e0b54386837920ca1a0c340835f1c8e207478280c7086612ec40147e58a961754870863108ae27c2377c7e5143e1bbc6bd49f18a9611044f84afd8786213c1b8840d021a1caa2e0c681086516fe34085bf0b822bb6707837a95cf31ac89986ea95bb25e4573817d17891d6628387589337266c6118231142d28d671d84fd0829287e91884791ae927d6072914a9373089c69280e507ed26c623f8f86934f48a4834424b84962a6a4b7c10f0a4d09b61bc837b00b209b2302c32f0ca5092e302896f1706157403686090abe1a741e0883313222aec1c0828b05aa1054206824b10f632944d38b8090f742942948d1110f526461e0855f026206f420a833d170226446048db31879269e2858c09187a10f429583d89323142c33187db0f3a14f45a0496f8c0a04f45c1482980b6273c017816a827b04f416283c3185226e43e6884915f91c8e85d84fc827b01b409e82c58d120d7465483c3058a0f94163838e8c6b31ac219413d970a04f434e8635016a04f231ac63508ae2d9c1e188b51dd21c8c20a835705aa220c1c08e9716b51c8e28590bb09fa329209ec6350d3a04f2231cdf1070104f63048b41170a01b45b8843d08c604f44d3446388c63a04414413d827a287a31ac3c30ab218d43e6860912de112c3918aed178e26446058bdf08763c224b7c6030786156431a87cd0e462bb45e38c0113223044230862f1e16064c63582e910ba0c848f18ede8e47156431a881d0c12180c1e187cd170a1a1c0368add116a0ee41f483eb0b161e4c8998b511b6626c45e987228c6b0f0c6548cad06ba1a2451a811d105918165dd86350abe27d431a860912de2e345d88559172e10f409ec13d0c0918d631a8609176118d65c68bb9175218d42ae8b971052118c2be86330dd62ef231ac63504ce1a7c6424c9588c238aa58fc44902c63e4a537cc650d1a161c0c08da709e211c433a8a63805e075a463c68d030108b66328d91163a147411680e690ff14b446384230af101de858807710fd295e0ea80008e433d248ed43d786721aa2119cb0d04661c841eb8b850d2e29343f987670fde1b045c08b5b083e423442bc5871cbd100e5318a6f0fda295a119c7210d2e08cc58687ef0d8229345b38607170242342858b1e87af181c119cb7110ae08cc34b91db0ab62d0417dc43d00d908ce6a58b0d0e42215c1eb8b710d2e1fcc3b387e9204629344f48b670466100c1e282fb190a325465982f287af2dc442b8d4b0d2e1fa41eb90229a9739ec390c62f0c5a2cbc34b87e90e42215c78a87c1168246a45b847218e42352c34b87e90e8e2a6c70e836c9a97352c2ad88569a972cbc58686970e421fc43bf89e916ce08cc451806c99e304c47a447218c5e2cbc3908c6d8d2e1fa43ce853b17e710e403647218c5a2d0442b8921153631b45f987210a5a2f9a636c6970fd21f045b891c500d906162848d4b18da06143318cf1063a081c8814ee785d63b9a7a4c4351f253d163458f439bd61a1276fcedf09993d062c387a49e2b057c1e287508adf)) (q (ReplayFast.packedGroup 6 0x1f8c3f287f58fea2d6a44ec47b1f11071e44e81c691ab45e4453c8eb12c921ee11986ef17b1071e0e38b8490c7039475e4859809e47dc08480d108d5071e0e38562900726c469141c790060a6415181c70e922d84425c02f0b4d20be07080cf06b5200e4018562903b0d6c389480386f20e043f2c35f1c1e1f7e3398b608f9b073c46a83fc8f8714843774741900610ca339c49b1cd917b684a8b588b6f126c5b045a7893622b2276c4ed0c35168e1088f548aa30b5420945158b86186a289c7c30ae9125e5bb828b20461fa434a8b8a891b15d45b0404f809e4724026838088d70c4c311828688cb128c15b85df201d0f0e5018f0687833b0c60643bf887610f452d438f8126026406580d91e450da611383f6866f112c6b542fd819e0fda038cf1b00e10a4e23e8f0a80ab17fc02a866d03360bf202ac19d00aa0a4a195c47f08fa40da17ed22319d10a4e72d847b1cb901560d0819f1c6211ec719405380aa0efc029836900de0b7c6a9406f8f9e353a029c3bf00aa014c19589d505a62254448856680ab014c19b83c305fa015478e856304b227547ac8293195a0dec03781f6863f089c2d1429380a60cdc02a82fd07863c742b181611c5e0f0c7ac89d5104e09646548ee306f21a0c340806f03f20a4c26584c30c0618d42da406f843e43b42a8907480ab014c19b83c300de0c7c4ea82590702015447d431f80a60cdc1e1806f13aa3a2c0298161066e01bc1e18e2f07863d644ea882704b20de484081f9043e43b483a8dab0b0e169a037c053066e0bf41e1831f0ac620bc660816511322254425837b18de195434e8681052a0e3c12a8af518be3b446c682d516a210340378da313710e3e1e1816511323c6c7478d52866f014c1df832b04b2209c4ea82fd0ace059444c81fd1e3627c4840432b8ac214542b4431f80a60bf4305861d00a6159c4e9856885fb09440ab83c080a70efc02940bb90f22f0205ac98112ee14244be405380a6145405a8a1f06ae041c3348d530ad102d605a861d01750a5678d80990846071a125c5ed05c502ee02980b5063e02ec2db85150ad2152c3108669070232b46c68295026a34ec14c82d51172183477b832b081902ee18f80530176152c1c040bb863e3c6c3048053016a188463781351d26195442a860310ba14541fc829d058e0b5412580bb1aa610343e682fc865727d403742fd84ea086463785590d3a148460890bb014a363c4568d1d0b2a01b46528795065611f46be8d65198a33e46ad88e505f90cae814905f1e16403c701831905f904f609e89a90a0e261a18fc0b500a60cdc2db831f0c3e18341bc835f0702059c654881d038e19f434185150ad2188c1c782e3065639a4219860f0bed0e3e33482cb092e093420a431f866e014c28a82a5071e18340298299054620740e3802f0a2a15a418f888906ea1f7a19bc0b500a6180c310833719520de4340835f0ab2148473d8623065635ac1fec1931bd90cde02980b50c42180c28a82d51aa6156429090bb058b073c6b5424b8a2a0b1205ac053016a0ff465483790702115c1af8167038e092c2208ed31a9a18c2125c24b07fa0de433e80b51952115c19b82e30cd219cc1a78465091a13c4441846a891b092c05a83fd1952115c029838102ce0de41af81c70cd20cdc171834f091a119428981930ce61564340867d0bee183431584a10d4e1c363778bd48a27162424a80e688cb0ff402983790d061c34232448d866e0ff4171824b00a60de43398683016a1c343f2819308cb22b45ad433784960ff41bc835f0cfa32a41658415081a2e3412685af066e17b43c943fd914e0d6415180b5049619a405980530a2a0ff422b85130ce219943e68299038e123421082750846189c0178859049a0bd4152859f0a9616bc73784f900da321c0738315194a03bc03f87950e8235f46878d7719f226442a784648e831d044d047959ad235223a0c47d0f2a1bfe0ce8f0a8a271bfc14c86011b31123603688a7049621642d98e5f114e0d641fe82990dfe014c05a84570546092c33480b3111221642d982c70c0216bc2ac81c7082e0bd432d83f91da22fa443186911906133c0778d5700fe144c18c83490e821e0c24645139fce3fb42898d4890c7014c125888906ea02d4453885907fa115c14c82a30b66071c21686ee8bff218c5cb887a87fb014c656854b0496014c45386ff016a32b42ff88590b5e3ba406385b307fa2f543138e5f121d2646106821119dd243e2548be6914f014c45380b500ba152c656837b08ae1f8c4f884430c610bf617e8c8e914f014c12582a50ab20c7c444837502a6059c30682990fbf2f1c6b545ffa2e6459a1c7c60d058e0e3a18fc5b30fbd092e05a80530a2a092c6548379070219f41af845702ce071c18f85ff084639b43328673082a103460890bb215208643c945ff84960c7c0298ca90a2a15a42ff86710ce610345dd8d6a90f7243c67f424b80a614541258568909f0174227424b8c16092a3fac8e90c6102d6029851501690c7e02985150ad21a4c61e41c78fc62bb209ec5050a16262a029c053077e04f41c083790d02013433e81bf1d6d04f616d805280df11d430d88a70829014e09e861d00a6071c1df813d00de0c7c6548b011cf604b23cace9f1d1a1e54753472b89522f0a18fc2a5027a37c4036806f063e014c0e383bf0ace) (ReplayFast.packedGroup 6 0xdfc20f8a4486ff425414586951e5a1ac40988a4306fe19f4330441fa11a107c42b8b388dc3188411941cd8b0e1b840e68f028acb0f142b2489d9662469c5a14891960a1ac4581487b96621ac45a145658d261592426c235045e28823a0c61d046501be029804f078e01bc3a04847966a1a6634c87e9108e01b2037c61d00dd20a6760806c903b08dc73141c792e6071c4fb466d8cda384423f8e7c80df013c1e380530e82187c037472b8fd21f045a38b772352188459a46739aba039a037c04f078e01bc30646158a9620a21fecdcf07f90dce07282c280df01bc02783c70e5501be0378b7906e50a264df819d138d01be02783c717160a241b9869b0fd21f045bb8f1700dd0dce02783c7078a159a144c04f059a0b6402983c7078a0dcc2b387410a8e17942de8bad16c219cc7368e0f0c2a0a2240cc5ad097615ca3fac0e5162d1fae2f5805718bd1f561e387b3878a15a22a4c5491bf910fe4bc843f12fd1cae21a884c8ca3266423089ae8b6f3ca42a6410982121532134c26909f909fe4f78b2516aa09fc5bf454988de33cc2a481a48a57065c0e4427d885a09f440c448d891a317a027c053009e1874119860b1715125e4b689690cee259a211cd23113a3e1a210cf9b1f4611ec698404f970a013c210837b02ca0de4152828b02622d1c5bb8b25087a14aa210c04f08421a044fe88af003a0d7c21185b7053a0a9432186210936125c2ac87cd08961f5224bc5b7054a125a2dbc04f08421a044fe88af06be225432886230c1218843e6844b0b6e1f5237bc5b31d75194630f84210c19191643d881d06720b8a321c375053a17ae1b08c5f0c421fac246c0b7019e077a210c04f08420dec0b290091815108602784230c06123421088af1982159a246c1571122094c58d44218c06013c24684211132159a246c6030bfa1a0433e8423009e12341c082db0ca21bdc1b090710056190c3228249114d1236027860302ca1232257c4af0ddd108e0278423115e014c21445c180962492211c7e50845167633d8679086514fe34185c088472e1400e802f005600c4211804f00a616dc28a862305de034407080e5016e14fc2cd80328a7f077c2ce44a18bee19f480485688847013c0298423115e10a665e87b28847013c2118429094218743058053046610ac29f44a18846128427a8603039d12860278423085610a402984a1046614fe29f8c388943187c21185eb0c1910a604c8429115d108e21186270846128431086030041128602984a1084516760fc88df18bd108e2ce860b084514fe2b9857909ee3b3a295cb77168e14ac29f44238b3a1824211804f0e56052c80481570d061a042ae844b08661ebc1aa472b8b3a1824211804f0c0600843958ff3053a1f5444a844a8e57167430188890c12108c02780530e563c6c2258c6f22ee05946d287eb0fea07f2395c72b009d222606880d30cad1fd643788f7227e15ca3eac6830d021fd22cec0530b3a1f523fac43313fa22ba3eac04f0ad2224416d81571242354430687f5089604d43ea90970c6207243218645049d21ee197835a909b2ddc0048b8a8847108c027860b013222bc301884c8847013c04c88af084622642b0484d8b6e00823fac52100da1f7e16d86ee8e5722642b146f780a61d02309c49b08650f6630f8b8482970a8c8a6404f970a1884309804f0c122c945bb87f50f8e1dac1ec8b46809f2e2c02782a5051642545bb404f86f2013c1c0815b02962e2c029868304662d84456809909360a9a309c04f0c2615745c544958a5e212c45684950349184e027815f06f60d843418ccb0532014c1198b610b4f205c4258f04838f08c41178baa82eb0384067881c821319fc4fe874880df3e4c5b0404f82ea013c041806f05b6308a037c175009e47dc068810900de3fcc14e86830cfa11aa037c17500de0b6c1bc406f838e1564029806f0b3b18743a0406f82ea013c341810b00a6032c04187e306c2071c2ac806f0b3a187c3a0459d819e034c2ce85b50c62169c426459d91d21672131c4a90dde2f0a0bac1c700a605d400b80270196035413188d502d615640ba802b01b2005c013805301aa032c13188d502d642e42a5806d0c6a1bbc292862104662452246c13109191286310874082eb17c40ba448d97163cb45a34175838e05d42d784a106f61a0c1b08c87091912860ba84a10fbe18244148d8500a61bdc0e38603058618242d991650c26189c31084cd21421ad417182a30d3a3ada309c1c70c0616cc30580530c1232740e786ef1b0a1bdc1619165214218c417182a30d3a3adc309872a82eb05d41c0837b05320a94151836100021f7c30587e50d062d842d3863082eb12843ef8609105205d43f2c621170905d63ef860b0fbe182459286310fbe180c5b084a11b0a071c3f285ad1a82048c0198ee7003a15d434181748feb3c9c2e547df8ace128625085f18c462e12250c4a107020dec444829905461a0c1b08855115a2d82250c1c70ab2014c2a584a10b6617c43a0c233171517c602986f70c3a187c850849700da0b8c30685f10ddd128625086358c3a2e12250c1c70a96151c0b381530ab2014c3ef82a50c3e18ac2fe85b906f21f8c2508e6d085221ec2d68d411dce031a250c7410b6a128431a474186421d023f2ce550ddd1f7e0a987e50f461fd40a987e50fbe1e8a3f2c16706f2))) (q (q (ReplayFast.packedGroup 6 0x14c40485e30ab2099c035835f06ba19f4304806d0c16148457381dd06c241c43a886af07020a2c15186df05b623ac09e86ef086a0a5422785150c6604a432f82671bea078c49341298fb61f743e0877b0ba21944240406b9012014c7f98129038e187c20f81311b0a30a4229823d0c161a1c573856300da37cc2c3883d113a36ac03585770c66121c29c8c650fee08bc24b86ef09f616cc1c68b9917662e7c5db843d19290e362578b950eb22e745d78b9108721de4440422f8ac6161c2bb848700da08bc1c68993136619dc4c5438d8f0e141c4c48db3130908be2b185870aee121c03686ef09f616cc3c3822f071a1e5a117cbf5181a289c1e0822f15011e1e32f87db0eb21e2c8e18815164d1d663ce878b0a7a29ac5ee8787141114e646f8cb4883f071c094880906fa0a64151823d0d0e158c6f9883d151d08f600881c70c3e08f20e3c12910123fcc00880530c3e14e42bf815302ce107c343861d114e099c0e38a4f11aa27b44268b328a7304a4296884b10120df40d88f92895f12bc6d98b8e895f1d6421d863684fb1bbc2d68cb4825304a447c81310c3e2d645948677167104a647c880902a6059c30f88230d1a04a429c86e30c3a00a404b80cb01aa09f4167806d026a12ba411c8f902ce054c4048ff30bc61a1c2a385590d0a08dc06a89ff104523e6404837a847b258c5998b4516ea08f44f6487b8b0e21a4341867d10f52396906922087af0b0c6cc83d6845f08bc8ec484d909a31a20f1c1e31e75237e2d7892c91ab24fc4c689291abe26aa0e3c267038d202600883c710122e0a45fc3f11a31224630f861d0c19071e0e38a5290f73b2466a48098c3a0f1c09646af85de11d407080e50c921aba39bc29b0c191abe72c86ae8dc3184437041c793ee2e4c0e38c688e57076c10f82210d55178e5af80118022014c1d6862304650dfe2c888be816b04f405a401180223abc1bf45b798c6399a281c61f04650dfe02982330c3e0046008860110121cdc1bf835d0e56178c42b82c70e560dfc39b835d0a063d742f18cb902a616da2f1c73706fe140c395835d02be3d7434682990bc62d6a281c37f0e6e1cac28148578d1a1b8c86686ba903b13c46d348098e562e121f0c5c707c1184e50886128feb166447c85748e6f014c119872b8c3a00422f6c10b05c5173671380e68b2b035473889fd0322241a2a1c2c704510b962ca8e7882531a341f682bb0749042659a8677168d0046172835d06fe0044084868f057e04a42de86bb02be4382084c543051604242f642ab8d0a153421385c682130aac5c280110a5a205c2a182a305320aac172837f1972212c7078621021214b442581b08a870b94008837f1eba057c1558cb900a629444f78b0f12ca2e241a0854285570b94346837f002232e41ae82ab0b9a0a2c14c85ed0a5a398c2f186f18d6a1ada2f1c8171cc63e4c86688ba8b9b0aac1bf82e506ba004465c8f5d02a6057c2dbcb5b0d1a398c73686e305721ad2155c5b7055617322dbc5cd05ca1a341bf8011102e0d74151841f02a616dc65c852d1096188422745cd880a0b9229cc68d046e1a1435d82b90e91107e40b881c8023004439542ab851617b2008c2e506ba0dfc00883791c6e053c14682c70dc5004639586f105ca0d741bf868d00220afc37c8129074a088c2de88b280230b941bf80110a723c62008c7f500a60b9434686f106ba0dfc20f88c700220ab431982a30d763d7415581310d2a1fbc79687370bc62cfa29cc7c10f3a2d642e6853910ad004600887668feb0b941bf85039e321f045b885cd16820a2c2818f2c883f1a5431088090fea2c0c20f8b0a901321ec5b947f58fd21fc43bf835d0fea3cb4098837d0516408c5968b631dde279a3facb3b13c63bbc59346f185ca0d741bf80530de21a3c15f8bd30df204a411185bd0d0a202473888b107e6359c3fa4809857e1a3c32086431b222c5a378c6f10e572e14395869a8de30b94029868d0de21fce34d87b396ba2c243308a468de30b943d986f10ecf38a46328587118e0fb46eb8da68de31a6c3f9876700a62e045268b0d13d21bc45b347b385ca0ec432180118d1a0d746328587118e20f41568da7151e004414c89028c871a4c2b0448d8b0e20f443488af0062007401942e580a601bc11982e50c9e0cce34586410b7a1e94404848d0b1a17dc1f8819306660eca172c69305ca1582246c6410d163a546c186a885cb014c119837f091a0b940b2889516f20dec78d864285cb014c119862105c91e46290879116ad0b96029848d16ba291c59489e516122d5c28482e4891b014c11986210a5a205c02982330d2601bc1bf848d02ca22bc5bc837b1e3600c401787ff0cfa170401990970b1e15a40e4824f0c92390c370c8110d51123602982330d260dfc30683c58a5a01bc34585bd1cc60d7c1b085a686ff014c1d782330c3a1a4c3d9837f075e01bc370805304660f14448816516f2330432a8c6f0ffe3b2433e8e4b054612342c38032912308cc3498891114f0ab42968f450c1922760b980bd1a8224ea370c053075e1b82448cb090d2a1fcc3b38b5d13ca255c68b8a4690af14f459c437f80a60ebc119861d06fd15965ac8b390d622ca21bfc3af00a601bc2b2837f0dc22cb46368b3c86ff1b846ee86950ece1fa43ce889d06fe224220fc6b116090dfe34a87ef0d82) (ReplayFast.packedGroup 6 0x49429a85128023013c00880770bc6158400f852d102e1cea008c0b3009e0d7400f82bf0df21a2c1d28223002202aa027c1290bc601dc059801f0a5a205c027814f02be1d447c9813d1e3a201444a837f0b7e052c2e0865518de01c445c81970ae607242c7824f057a1934250413d802204f45c1414f80ee15a209ec5e301660f1400f412980ee1582055c129116501de059801f00a602ac1ae868f057e0e942f1813d051a0ec40c5814120ca39c414c8a1100ed050641e88c7045a1904537413d803e02ac347835d01660afc00886bb025316f45c140ab8022014c00f80ab00dd02ce00881290faa00440598053003e0ebc0378601066617f431841298c422e0a059c623170502ae1998b82809f17f400fc04f078e02cc00f835d0d120a3471b8d97029e150a00fc01f0166013c1e3805300de182c3438ae700da3c743108b110252055c0b0814f0ac6237c2d68ec9015607e48e484cb0ddd04a6029804f00de182c00f80b30c422c442be8609078e3c7457386870f5e0e041bd88af05160b6c1b081290ac604f41228491032e14fc0e4843504562dc42e887c70ed61dfc29d85a5167504a646f8ec903ed02ce059815b025209b4027868906ba0f1c11e41298166056c0a081290ac50506027868906ba0f1c0a9815f028208a20adc04f157602ca0a0c2c71b2d04a60a08b85009e0f1c30480b30c1615642af835d0282215c3b382c702ea3d72059c141009e007c029806f0c161a1c05981290ac604f4474830702ce07740ad82a682cf013c3048299054628442e387e30d0904f66708b10825305040378053009e182c588858716b502ce027806f0d0e182c0a08609003e014c2ac855d0c5e0a54094815302ce18542a3829b05320dd44ef813d085e0d4c0e380b31c42133214dc14100de013c3438053078e0a540948167003e18bc2ae85590c160de41af88ef11d20d4c0e391c90c890a5634380d511ba32c2094c01f009e0f1c3048f1f1e5204a2117c8cb06562ea20a0c621003d04a61be82990555013e0278627003d013e306862b003f007c4048129009e0d741468e37080a053c1178140825304a400f880900a60a541d6829d1fe6248431486830cfa0d7c42c83d705c60c3c1a58d1907e244bc10f81f8852b04a40a0827d8c12182c31841e397fa194a0b2c0cb239105060088b8302530504094801f02ca24842b14165803e20240f1900906be1a040a58165028204a4029844b0ac21f341af868102ae10a42f5861306a9078e0a081290ac505960a0801f0c1235442b441418252007c404805302ca013c1ae8eaf051a38dc2028161029e0a642ca88af16c200cc0a0849b03c508be344854282cb007c404848d0c4605940a7822f02ae0d74371826d858e1012117c01f101212343118165029e058430f861d0252014c11783790cfa0d7c63a83d704da237c0fc426d80964204171422f9012007c225806d0c1a1a1c57382db18ea1bdc377416586f60e0415185ea8253007c4048053197222540b288991b4a0a6c0378299053a0a8c1bd829518de01b4227861d0b821fac33e887b1da239342be86e11c8618cc117855d1972059444c87ff212e10d444a828b025209b411588eb12c222144a9426da0461de43db85a516962d94595888116d104a65b9826d1a6a04a432f426d8a0e3112117c737003d078e2258c6b0b3904f635b86b50d09007e404801f009e09f43448609027a0d740f1826d045e0e4414c82a31d52157c46d8a110de22a3a1c8c809003e0f72136c04f0d120d740298f5d05320a8c163826d07521a141c9843083c7202400f804f04fa04f41c883c103c60f76202804e8783013c29688171096054c3d190648723202400f90e1009d09f600f8011171509b65088e71072105d6344860906ba36140ba41e383c60b1c344835d047b06b41d441e38d120d74136882c827b2d8400fc01f027a20240f181bf15ce1824036815f0896157c30587c283c7078c11e860900da2024305801f0abe1484573813d02be112c0df86ee827b04f402988090ea209f47b283c107ba182c036844b03ba0a2c16a8b711e4e17443e3876b161a100c5c0834119310f7609e81e2878314b42a48f92871b13c435343538dd63414869427d827a2d6a0b5c613000104f6404823d0c3e01b409e844b0c1605ac2908ae70fbe077211ec16b027a15820b5c01f0abe224209ec61d003e1574096406b8cfe170c227854c803f01ac09e801f06ba1a34537816b0ac608be79a842f1cd905ae035801f06ba20240b5401f827a01ac404805304fa08bc304860b0d0e08f41338563003e14b479a8e6d00621f4c21783d706ea18c442c82e306a618142c886a6854b087c33586ac84fb04f40358053045e18243058687047a158c7c98d471a1221fa11ec5870a7108be03581e380222e0a0b5cf5d054a05aa0bacc2907c105ae1638856827b2d6c035c62300d604f4117806b03c62024029835d06ea0d7c1b0813d02d6013430e81750d0219f46a5801116be2b9c03685631962162c68386ee83c704f403581e3045f37ac2b141e3827a158c03588090c3a04f41ae867d00a6077415285e315ce0b6c225806d11be09f20eec809070104f6035836106be1a0c40485a700d60d741af867d1012014c2f1860b0ab20f5c09e837502ce188c0e391c90c8a0b8c3ab90d2838f033c06983dc827b)) (q (ReplayFast.packedGroup 6 0x8be0288f928167015412280b316ee0154654862902eb0de478c40b3a38e161c6b88b5a80ab08bc2ad824502ea0154117801115321a5c3f48747051a02cc4cf88531431076687281d882eb08bc02a8241062e188c8ca813102ea1a5c3908c32862f216c18b80b3138a286c4994317939a286c4a0424180aa08bc008824101662a52120c0110d2e476c1998aae845f091418b8b71048a0154120822f1b8601b442d869b077e476a18bc24500aa090418b837a845f00441178a9a86f7370c117837b181e4664514437b90b64654538814313990c5e1e5868b1b2219045d683b8845f00441178ab118da2aa2117c22f15721ac455742ab8f1e3482120cdaf002209141208947232a3cb4558424180aa0914117801107ea0422117c68b0c8206042b241d99366289c4298ac680df09143274055848a1a4c30686010c521994388837b048a0ebc1d9806f00da0d64008865b0b3e0fe430e81d918d634ac2c585ad0b5e1f2c2088f2b10f20b840748113190215fc33680550bfe08bc1018241063a0c5a0ecc6a70d5a19ec4ff86710b6a21ac20382ab0a9a06e455a808f85d21bba037c06d06b2196c2cf83f90c3a023c2c68c6b1a56162c2d685af03b2393c3e584111e5621e416682e101d201bc640857f084208bc02a875b04820c6418bccfb0e2d023e1fc86ad07d6424487581d9011e19c42da8d81080e40c480b8f131b5241b4835831707210ece34a87e90f3a1d1c00883b3128e14f41b68ab087671f04036861d23863b521d7c62906b20914349837b107a0ebc12f818f12760fa41f58e2c875f00441d786390763071c2b343af8b0e1ab41ae83eb03ae05cc6378f930acd0eb6296884a8727025471a412f8a5e04ba1c8c065191d03360088596808b0114066418984220622023c41b008d0e062ae8eb4806746dc019408d841202321bec2c71c290de63e083790cb20df21bdc6950fd21f041228b7706fa1a543f487c10cb20dea1beca59238a29a21bdc01106f32abc8e28aa4851b26d41468a2902762b221baca630d650d860fe811f11b10cfe329833f09e213dc766435f8dc20eca1aec6cf0d4d0d564f3919916790a56413888f0ce5071e29681c70a920a5217ec0d105fa10421a5ca29159246646074333887601b215ecd3908f63f0a146c36d159109162fe801e826f2154758401f8c5a04dc199861f057a181c1468693003e0f64346869b069609143d9434b8d1a2d6c2218449102e1ee446085b91cc50cce32182bd8696007c1ec868d026e18b414682bd0c3e0ccc3f943538d4e10dc2da4333902e14b44638e290b0e0ccc2b983ed09e2092215ec61f026e0f6400f8c650d1a0af45ad434b826e0f6400f861f0d26181c2b3825316b60cce4638e2912760fb421b42bd907a161c4214137851a181c09b869b0fe21dfc30f8b2f161a2e045b38eef13d104de30f8137057a007a09bc61f17f6004400f861f0c0e0e0c34d87e70f4e1fbc36087310fd21d1c54d8c2b145a31345ea8c4f08c204dc50d85070906155447f91490cc608443bb415d9f2605742b4432b81ca1b12183c25108290bae2968f93017a144a15eca6f16b50aae42e846f09f1058629681611cc50a9e00c816318bd0a8e74c8290853709648df428d8bfa0a3430f801f05360f6214ec21707450a6e1f3868d02720cbc1ac833e852b071c7c9428d803e187c14a828d08190a6629b918f07450a561da801e8523096473a8c5c851b0f9c5c2426d84be344a112c225018d093e5798414847b0f9c34688b4845b35040eb401f8c5a007c0eec61f16b5007e00f81dd0c3e08b4008823c848b1cf47c9423d963e2a6c1198693232a04c42e088610ad10776008822d0c3e08cc1fc8a9b0d2e46543f487ef0fe21d1c3c587310efe0dac022806d149a2d045b38b2f08720772116c62d0c3e2d6c1ec801f0c3e08cc34a87e900221a4c11681310e8e36fa116c259127623ec1168b1f1f9d08b647d804b10c2159a0eec50511461cd42428aa3040e06840e541c7956a3cd200fc6070c3e007c2818011038e148411e8a9b03ba08b434d87e90f3a09143f68a0c848b1d1c3c68c16847b2a6c122806d047a142c5f6424580da141c11ed195194a0f2c505422d97c2466450241dd9792466450041c78c3e007c00881c7159a1e0460c41c78a06007c30f80110d26071c2c385670796097c49d8e451a82369c33488d6838f2a6c2808c06803f181c00f861f1701007e00f861f165d007e281801f0d26148403685070ad20f2c652401f838e007c30f8c4e838f17f400f861f18662fec0e384351f2604c40088f00838f1a543f78731189a01b44408c2a803f187c00f817581662d6a00fc61f0a062d6c027852d0ab6161c66a81d71da2007c0168019005e069435984f101a624ec35691c9080e10245c641678a162f442838bf082c30bac289415f85223d320adca5d08c2295209ecca70279055e34680e107de34620a9c3ef1c71053e2d6851d07da1aaa0a5c4eb09d21ab209ec27b1d6504a6324864701cd03061f48bcc816714b46f98f44815729d404e8be4803f05cc060801e80ef0444291407187d6075a037c4ad0821013e07080e307d631f200fc0e101c60fac63b4011803e180c00f8053016601dc2f1801100de0d7434782bf0df20e941118e7107e6039419d804f162e1cea027c35d0df21a3c1d282230322) (q (ReplayFast.packedGroup 6 0x11d417183fd00650586056821707ca158c1da8689080a2d82097d1c9001a38fa056c21707ca0f8c2b183b50d120d8c3058603072a0abc16782c70596219c0978dbd082a039c0b083a505d618bc18981f3015a206a175c3a5099e1054433827507f210a4318859308421a142e390cd0a5e329c46c916504122f3c61b8a3514f60d0c50e88e119ea379a0b0c3b5082a36f430586210c4614840b08b7707ca0f8c1da8dbd01ce158c1f282ea82c310e470e412f859604bc1da90bb082904be3448603042e0e5416582c7059e0abc1f283e30ac60ed41b18161074a0f842428771062604ba242c485003a2ad462d44858b8e1a144d1854711d50f8629683e0825f182c10b86890c0605841da836307ca158c0ed812f0c6105861f286890ac618840b08b60842f0ed410b441f89e616d20f1c1e30dd50e9e4ca83a68837252c18941df98d61154174842b0ae502be0ef8567083e02ba0efc5590836077a160c2c11421072e3158244836b0afc320850f0f4a13cc0da403d807a072a241c68906c60e441548cc70e2907fe3448dd506c60aa40ff82a6885308f4214863088df319c63183011d0d0a7614e829088a716f46b380e709da17da223cab51bc110de4e5813b127d02be21b80ae883f09648108621083d042611e8b850ab208f43108108888722cc866819087c3387c1f0412f802210fc1f283e3217613f43b884a5099a110c22385451b161ee4097444388ce433445942178886103c85d8453042e11b638c83a288a721f4206416182c20f840b981d7003201aa224c8eb134510162028160887331bc8bb8d9f18bd0bae11582eb093210d4768857d0b961f1c3bf85a516d900ce2588363081210e41658125075223cc019816b02c63992221c3c50e320a4221fcab50a5d10e61a88357081246fa148c8710fb102be344860313aa3d646de83c506a20b2c43e829102ea145c057817f09de13cc1c884cb0872315c75c83a8887336d48668c96886f27547ac83c506a20d3c60484318812202c43e44058cfe315c0928512847f0afc34786250a6e0644126840e83bf244c4ea8f591b7a0f141a8834f03be0a4443e84050a3a05fc11f84f30c1a1a3c15f85f70cfe2544265854c884314c42a28547084110a629683c50b760d7c289844114ad108656980af18bd08be0b1822e883f27546de83c5069e0b2c0ba83910529106e311862108090f161f28e76806700cc4328c6b0b3613dc0b580e5078a113a202c9d51eb236f41a783e503be05d2201c9831b66265a1c8c6890cfe1a0c35d4225824a08941f0435f9f2614b42dd815100021244768857910ea0e4435f84cc82d73e4c0b18151046e05aa0dac2bf0d1a143c3208623032606d41af435584a20d521f8c28f10550f86296851287bb111c77f43c7824a338a1e2c2ef1c850f0602c82a8829f3194346814e874b234419883a4877323441dc43bf88da252a1dcc2bf0d1e104c312853713b50e9e1f983a683e707cc1be4363805a0d8c15c822887670b7c6b94041808203b4651426d802209b2019c86900650ebe33d888e86f343fc207426d84da18bc1bc427b84f6277c1b3842e808f3a747468ea31d423a9c07a865d008d0e36482838c8723132c39c437984da18841bc420d89e613d435642098412168c76542098412083478840f581fa03d46bd437b8b1e192c3d2437993e62a6a1aac15510610d2e24981d30aed09b613686990c462cba183c3cb060d09b634d87e904da1a6432c8a4285bb141c03642a38caa31bc45e41858fe21dfc3f786c10fd21e2c70c818485373d6416e916a83bf14b414a417585360a8c0ef4009802205d4317835506960de442d9195026200247a48a7886f3216c0ba8a4721260de21a5c355153605d434b87e90f820d2c1bccf171b250d561aa885b232a27040a18a4486ab2a6c31081748697408c54a8317851e291a173c5891b4d0aae02c8e1302d1076632a8cc680ab0154122817516590156008824500aa05d40ec8b0b05ce1a5c3f8877f00da3aac5b141d9848a05d40ec859f13ce2a648ca91990276333c5ac868d02ea091412082aa83b309140ba8b59048a05d402a86970fde1cc42cf823305ce0c5c1a5919906aa286c66791950262161c74a83791f26156c21a81d9124626ba1bcc24502ea0aaa1aac0550e810d2e1228175232a04ec0a189990ab62ffa18bc24502ea2a62173c175048a279a155c35515310a361f682bb05ce0cbc171417580221a640ba8a91165200246789194848314b46f98f4282eb1a640ba9195164e050c4f0417580222a4202ac245051a090402a82ab07962d8c5b9817516590aae12282410c3a2dc2146c2450482004454c895b1436279a120c31706a209041a5837901820a341e588331a7e105403683eb0556192c3d2857d0b1e1eec3118be6851b0a3434c89e11436254a1bcc693048a183431483168697015434c8b2a862f0a340368835212a0a3c521428d802209b634a91db00da10ec5484241908e09145bb41758a12148465240b39312263c21c897e80df3ccc21f405580aa01bc12f80b307ce471c6328587076e09b4706834f110e039a059c05500de32a412281750ab60d2a037c055048a01bc05991c70b0e2d62059c06f00aa32a41228ac91452286c4da406f816601540ba83e70d1a471c03783b5057e189429b918e82eb17c402a8ca902e9) (ReplayFast.packedGroup 6 0x1a3414c8370835f099c8fb81ae8363017c08a82670ad22b9c1c8860b0ac61a341b1806d0a9a076c21a8d4703be148463788c9092a22b40eb8191036223ac171833d03e60a8c0f441f386ee249c403891c83bf10fc6a280010f7205841e383a883b715a402f83910ac615340ed8057099620fc1c3831105c5076e08a8267035f1a3439581e913c9067e55a81690f72371a0b3c5690c06017c2b48391022a059c2b18569025e033c458829082cf045402f856902ce1a241b1860b0ac6067c0d78d8b03b6077c1af816b0a421c320d7c68906c60e442a6821d0746315c1d487bf116e1e7c86f917d11e63b4445c82e2833f045402f85690722059c3058563035e067c6c581db03bf18bc0f941db8d120d8c30583c105c620bc8be8290835f1a2411283a30752391c86f8574833f045402f85690722059c34483630c16158c0ed843f1a8a00043dc88710752088c45883f301ca14a40d74167839e039407183f30521055e63591330d4d017e02f80ad8c1615a202fc2bf05760454306868900be059c0368ae70ac60b3c16582c70c5e14843778c6f1b161514056819f10de188c23581570ee105e6691815f1bb5059e2b1811505760afc306862f059e0b2c163817902ce148434482b902c61d2410481df08d6188c0f8887f0e19082615c811505760afc306862f059e0b2c163817902ce05440b180010a421a244d182091b162f3c37788031aae10b46e98395141e0fec5d142098572058c3a482bb104a11aa0b3c5630d1208740b3852d1f2611ac31181df10fe07bc0cf8bd482cf14844d18d35179e059c61b4179858e0b2c16782bf02f22ad41748ab50e5a14846b541f38a4238720bcc56304ce05e422a8c6b05d2374c768844882f3099c0ed8225033e05e20edc521035f2f3c133892b119106a64d38d7c82f323ac4c1405f8ac60afc15d82b9022a0b3c16582c70c1a05e40368ae700be14843778c6f1b1637bc056819f10de099c0f082ef0352351c3b881af1a6a0a240e3c1c70a0a141c53e41c7950e29920d7c521016a35ec8168e07143a01820d4c8f70ffd067e2908def0706232447580b51af640b47e38f0f022e080c3bb40ad8736367202fcae700da1a24253805f03c2071c3a482ef035215343778a3502a21b743108001015a453c68c8423072a03e421781db164615e435281f1112e0c740ff81f3035e18dc0cf847b1e1507fe15e8fc083e70c740f98619035f33140d78d5a83e71b1c36487690daa475470284dd1c01076e68582e509d61baa0d4c1c70e921a2422080011a7606a202fc1db0e92151c2a286ef0992017a0edc43f0d1218840d4cd190b8e1bb20bcc2bf0c1a1a2416382cf057205e4341874910ce06a40e3852d0a42151470e41c782c60f720d4c11504ce24ac642418989d6195a0bcc7e5022a06245c282bb05720bbc15f82c705960b3c1fe81a9044a05ac3fa8c6f1b161ffc0bc81fd22ee22f4770417983c221bc1c481ef0cae03a40bc83c3038e076c1448a5883b73a9c7358c671a6e3a220e3c5211bde0a2452841a985760ae417782bf07fa148416781a91b1638720d4c2bb05720bbc15f854d18de317c8bb88bd00ae2224035861a831318c408a82670a420aec15c82ef057e0b1c16582cf07fa1e44112838702f223ac30a8d6a82f3148405a8941205a2874703416186ca434208ac033022a007e2fe85d7003d045601983b50c1208f430f8c50803f18ac00f410987ea31c2057c4a9166900ce1da823d0065022627b91ce80670ed4084803320420afc05783e507c61a3c1b184751a3e0d5c2298b848067042415f80af07ca022401983b504c205841da80af081204243478363057e0f9404482610066177417181150c460ee414f82f907c6039c267825907f20e0c2b385af0b6618bc3a4831101de071c0ed8d1d03521be41048365077e05e413a81f3202a404c8078d5b2022062477c41f399ba1cfc7ef41a98352119c6378276822b0ed41f282a9114a006402c811482c306e48e48051003204560c8811b0a9a159a084c0330c6a183205cc02d00320aa2057c089076a00cc05c823f076a02bc20940b981120ed412680b90d1e0afc68d8624817300cc8b680af86b21832056c3a108850226019856880ff0c643eb40478816011a019cb850c160ed401980af015a0f8c1f2807f05be10540ff8b6080ff180c01980ad076a1a241b1862308ea0ff41f2860b015e07cc1c881611a3e21f403f8585093215ca03fc3b50c46182c0578621015a0f94344836308ea07cc30183fd02c2347c05c82d510fa0d5c2ac844b02da076c0f481090dde01fc45584e518ae186a03fc89300ce1bbc0b68db5005e04540448d63112e01fc1fa8e9d1d12319c1398e6a82130ed42ac8bcb042e27ec4e8813f021105861da85590c42112c1f283e30b6607fc377816083e7180c05683b50d120d8c311847507fa0abc16580ad07ca0f8c1da860b015e15640b681f303fe23ac5bb85590805085e1da8559123e25144bf8979028604220ffc2610b5e16cc073849905cd07ce1da85590c1602bc310844b03e6118c37741f3876a15640b0cbcb07ea0422056c3b50c1602bc31080ad0d120a4414e8299197502b638383b50ab205b41fc82c7059605ec20985b307ea239a019c3b50ac6085c056839102c236f40978b8507ca158c1da868906c6180c310862303fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe2a588f480d73f3c18681fc80b71514228401588de16da003c01b02ed001612883cb06ae0d3c1ac8007002a001416a82cb05be200c4648f691a46016c7b7400585be030c1e58359069e0d5c1288007002a1bbc1a8800522ee1c2c0624005800a05143f24005800e0f2c1ac834f06ae094400a82cb0f2a017c3778267044e06640f0801107f2285413a887d0ec20724267806b0292056419380c50c56273c265803101fe022c0768367194e427c34e86910ac217742cf80bf1ed61b2c101800519f103162ea844a80d741ac6bf847d20c1001e12883cb06ae0d3c1ac8007002b00547ac90a4802b089c3af882700d5001e00a800704a20f2c16f8d22802b001c1e5801505be35dc061ca1501a900560628007079606640f0835707f200540dd8d4301861dcc3ba86cb21e205a48778205076506ee16f8d7f0bbe0b2c6a440c3844e0d5c1e580c5002a1074003819903c20fe46a187730eea1b2c87880c302d243bc10182df04ea33e20b4cd7b20d60b241698fed23f23f1a061c1990706030c8778d7b20d60b243aa8fec81870e0c0618203056e0b7c67c839b1a91005612880150ec2024c0dd40d584a20f2c2798224818b001c11f83cb1f89001e11f8251079606640f08357069e0fe4039816901aa092c8ce86cd0d9609cc11c8205040203147a8904d012a40e43b084f320ce416c003827507363faa062c199079609440b4824b233a1b3436583f903c209cc05f8239018a080410286c70ed2444406a83510f8a167c03983cb04ea0e0c0a2859b09e6412c7a7839b073e036c4088fe90946403a139c3cb04a208fc7c58199079609440b4824b233a1b2436a81e104e6446413b828909ee21f40498dda851309441e58f9084ef07840cc83cb04a205a4125919d0d921b54139911904ee3e246ed84f3012621f213bc2510796001c1658f6e84eb37dc4304273879609447c640d582d201cc11f8251079607840e4827301e603ac07b80d51f4a378c04981f110fa3cec27984f71f3e3eac20e8275177e1dba13ac46905963dda139c251079601cc0e48169047e06640f08357233a1b2436a826704ee09d404a81f110fa1d8413984f31f160a2488c8f8c8513377c00382cb1bb109d613b8199233a1b2436a86c7047e09440f0828905220a64486827485333cec88c8dcc852309441e58f8a851309dc0cc919d0d8e475c1288169047e0784049887d099e13cc1448f39220e3b6a144c351079601cc12881c902aa0d5c05b8199233a1b1c3b48f89094e234a13bc199233a1b3436583cb03c20fe411c89c304023b2c0cc919d0d9a1b2c0f083f91386099c36486d504a20f2c03981c902d208fc1ab809503e221f43b084f31e1a09dc6e58dc5000e0b2c6dd4277806e02842558f0e84eb3b7488c8db684e73ea46f2803722263eaa133c3cb002905a612883cb02d1092e07980f71f1908fe12883cb013213bc112c87d02d3089c20740d581e603dc76e406b812a03643b28526808f21f42e6400180021ee442f40278022089408a80110052005c413861f0c460aa4013860b047d009e06a88270c3e005c0088225004e05a4133802907c60f9c1da82a90c42092c04c80970c36005c01381690c3e0364065802b02ca113c292806b1026011a125c0d9076a195c0b2824a84cf024c04a83e7076a31ec0f48840844b03541f380110abe370c1128029002e209c30f82a90c42015448c423f8c4e015444d422584be0ed420a855f01aa0f941ac887d044a22ac273861f0c1a1a3c2de86b8844b03541f283e708622d8206ac3b51d060ed40088115004e03540c8846c844736446328b1d01cd059600b8164843b0e2c1e94217822e0ffa104cbb900f10246034809109b244f20f9c3191e5d01f60fe81f9023e288a02dcf8d01ee09c40088d0d1f220c9c42e85dd0bce17bc8e591110d8e466c0cc805b1166038c859405b81ee01cc03e919b1f0e06644758d8b0a96016c2e98cbe83bf086410d837083b710b464941c78b5e321c2ba41b19b0e389420f41af885e1aca0cfc86f09f905ae0688f4682cf0cb486941639cc234b40ce8edc82c3073c17480d31a0505467018cc508f6380209bc44705d103fe7018cc508fa381a02fc06300d235da02cc4e309c2417a028ce9f19be11ec74e404399ce010a026c983136e11844ce404382ce010c0da83aa8087059c036805f00a201342b481e10d1a0d8c036805f0706182c1c88ae703b6158c6c583ef07da058c0a887f70002315c21987d300b247dc66981b905be0b6c07f813702d612cc59183130086207c0e38bc5191623842518f3f177e1c9209bc8d903f1010e1c18fed205a4154703901300860c2a07fc0010c421244172405980da1bbc2908e3b0c5e0f04171404d8d1a15a40cf8ae700b2013402d82e30dde018668080fe80a3059c02f81150ad2076c1f7805100c247dc4fc81fc80c3017c2b483910ac601442a681db07da0fbc573868d06c601b408a816118de06443cf88d900c2015c0f781370b1e420407382e30152120a030c60b0a4237bc3ca81e1070606bc24182d505f20c240308cc51aca23f46ad40618a4237bc030819d052634d2030c521016a018470341af85c636840fe416187221a341b18d45113e18840b0405180be15a40ed83ef0722158c3468363036206bc7c981df00a231bc48886e2835f06c408a81ae83b7) (ReplayFast.packedGroup 6 0x354355867b0ae61c740fe40d5804a161c41e806b00e224ec04f833b162500960358071004a07f42c381810cf615cc49d809f097a03ba012c0710b0e1ab402781810cf6335410f802503ae00bc2c3867b0ae624ec04f881910763912055c0ab142d027e2c384e509d61712035c58700e224ec091806b013e18740e6817502b2157c06a4175845a031a06ac891013f01ac038893b0b0e027c28d8517025a19ec66a80d50d5a087c0b940d580e224ec04f85870a36145c096867b0ae617a40f18011107a053c0358d550246013c36c816f067203542b383d305320b8a06ac55b03820352096c2270ca6060204fc06b00e224ec04f818109d604b433a409f9276161c33d85730022027c359412d80e2161c35582270302087c1c98652813f2ad42ad817080d701c449d858700d619ec2b984e51032027c07780711276161c33d857309ca357441e86a10ec62b5419f40ef809e394448b409f92761394027861d0c1e3944292406b80e224ec2c38227030213ac035857319aa35741c9812c80d701c449d818109d6089c2c386ab03c23554091804f107a19fc341852d0a66076c0ba821f03e20e4c28e88ab01ce32c41a9844d01d21844311806d01de159c008806b221600d41de8a3502a207fc50e809f0da6457485688cc82eb01c449d818109d6089c2c38577010204b6307835281df07040aa81ad000102062c3861d0a3619d2038c83d0b0e01c4040825703da33542bb867b044e0e3411c40818b0e01c4091804f010224b433d81c681ab037417140818b0e01c463280d502e6031c0ac4071907a01c4346808101aa03bc11c8deb0ace14b41208e63038e073431590cc81df01c406a8081118e0a742b340d59c52231c2c38c65107a094c40e825c810301c434688c70b0e319441e80810c8e08e4062c60f1b4d0206038855f0d1a089c2d98e29118e161c30587670ca621a427885770ae607bc34180811b120ef41be82288103161c463868d044e194c27885730d0631942af876710d206442678ae70d3e08a40778331058e0c4c65b85870ae61a0c0f0855f0ab2167c253862b099a01b458a8c9b035203fc01a80a10da61da43d6858104221ba403d8f0a80e3013c2c380710d0e077c6584071809e01c430e80c480e302042c3837100e102ee3878009128d020610c804f1f6e161c37580718c1a013c2c380710aee15cc10a867b196101c6027858700e2060433d8cd50c3e0204655825301ca321c017862b08e102062c38071009e187c05d80810f323e4a05dc0e5195502062c380710dd6159a038c60709e205fc27882270cf633542c38bfd0c9218ac23881a5005e321c1298566809f20f42c380bb009e0964126886b04e609846d380e706e21aac356863f0c9219ec66a8c87005e21dc238404f817601c42c3893b025a013c3758f4103020d74356867b07d6320c2b981d702e6478c28f80810c3e05d406a8566809f04b449d80bb0b0e013c06791e3031e3a540408674831f24ec0278587025a033c6d3851f01a202ec0bfc60f0ca505d62af860c809f013c096893b017601c42c3883d19060bc41b8867b0ae633540ba80e10c9205cc2f4854d031e159a0bac587017620f42a9812d02de20f405d80e700e2320c2c3812d127635048f0829482df161c0e6851b0ca5013e096893b0176161c41e866f022222ac2a9804f039a1492096c93b0b0e04b48b586ab0d5a0cbc0888266825b185c49d80bb00e2161c8e3883d07d6320c1f48b13022204144ea81ab038205bc3758f41025a0bcc60482d90396293c4df8b5312c605f456f416f82ea20f41f480bb0b0e0fac589893b00e2320c08889d50382014c8f18df3238e1a840b785671cc6183c164416f927601c405d8c83020a07e40ba857100a6161c8f18df3022221a48e3855902de1a1400d836682eb24ec03880bb190620f41f4858707d62c4c08889d503823b440a5c3cd0acd02ee0388587238e039406980e3017624ec2728517029613ac0ba8da681770dec07180d301ca01c42c391c704b2369c278838d0d5a004433d81c7080e10240168019214e2e3400c802d0bae0aa2038c5870c5a0abc0bf80710c5e15cc05d84e509321f4c49d801104be0ec205dc17f107a18bc31180ba82ff18b430b909f0b0e0af42b9883d02fe0abc0e982a507d2471c15c80530a3a37cc3118700859325ec23842bd907a161c0bf82af03a60a941f491c705722c4c1a689d5038214b486342b9875e3bca05dc587055e01c42b98471005e075c64380cf0b12154c05d40718cf614d403886aa855f161c66a857706ba14cc31784f10c4611c2152d16b02960d32151c507238a10ec7dd84b6853b163c2788ed0853314b42ba8f930e3e17e214ac5870a3219d4152808186ea0202148ce0320b6017c7c4905f201e40a482884db040e1c0a144c6ab108a1a1213bc1c1077623c213ac51f0c7904760d6811c84e7098412680c11b22039a135c011151108960fc8d61020a08920bac79302ea099e33d8294849747dc03e424980620074154423f98aa35fa11dc2190a2108e612482278b0e060419d86aa82df10540fe83cf02dd08962648d331f9d08160db85628403180c63541bb802204540ca417788fe01b20b4c4a70895047608e80be82b300440b641498476441415b414583be09aa06ac02f18de3e4c23940c584662e0a061c3b52041)) (q (ReplayFast.packedGroup 6 0x440e581bb0bb23e4c0e081bd029a1adc2a883eb07ce336c06386a304f506ee29685db070106be1de8559008505761e680148077205c0ae4031806200ea0d5c0311a2901160188044835300c48cb419180620c0a0c7c031230d0606018913c82ff00c4372417580621f420b7c03122a1059e27b86a51a49058e47581c901510556054813b03c2266c0f541458d3e1bba044c60b0111042e3c6814309fd02260448b39013f36cc0364089811215744ab408996c206640368b5d0d3e156404f8145011207943018ae702aa042c5cd8ae10e4e2e820aacc1f15de1c9c617410b96ba01b45b0869f0ab2027c0a28089033207943018ae70a1608d4085816302aa2d220b1d05d033e3e22044c1990b9202220a2cb61033201b406580d9114223b40a28529046a18ea04fcb610ab206642e48163238e237404f41638d3e2d245b0819903ca31e40be8ad682ab05f42308af0828f30148cc8a18826f034406987a8823f004454a410991c2287417f8fb881ff452454c40bb85de1b8400d802d01b6200204ecaad13b2027451d40ad8996023e0fc81fd023e02fa045c5a1007d00c60088146805305b408440158c3a182c00a891300150056305800b0062066430080151e5600a430385b30b5e045409b91c7002e00ac04980990c4e113c13140318c1606642b340298062182c303806d0f96066400a8f2b005218041ac83f90cb602b4130824d0376023c2d985af01ea18a469a921709aa02ec09b86ef002603fc0458155062a0d243a291e9052633e20aac3590c4e19540ec8712817702ec2058627089502b60cc80ac811f3a3477e819d1ac900c60cc860b02a900a6014860700da18041ac86710c4e18a40b18b8d00621954047416384920764047402986b200a42064149802e2ada014c607029218a41e08029022905261ac82e3072a0e743038671029205b4489856a8293152c2a38685029235aa00ac0151e5505660128568802b189c16d819923ee18a408391c900360bd400681b90c16181c036835902aa015451580151476299c541843708763a7200ac01502762a7a0aac9130ad105464728162829f04cc69a4149885a0a042f985c6828303448c8412d898a1482095c2e9039e00c41b9412385a212fa08cc32f02cd043628487b482173c3c0cf890a81df3bd42ef8f2481ab3b64693819d1cb502a64b2808181520204305895500da258428580d512ba1184040868702ae257c2cf80e98c42148465740d58c0602060408964818b12d41224081810215a2054c957004a00fa04fc3bd011300440214081804a255a02dc42500b501c60958366807700ec8cb406b920a0f7c044404f8d3e3a8a01fc04f16d6004454b803f00a312d40e5404f8c1200fe01f8b6b04da2d8a01fcb1916c6004401f83bd1116013c2ae8042809f36cc59d403f809e1a7c01f404f8c122d8c58c8011152e013c028843d0aba2cea028c5cb0f921d3c36b862f1491013e58c83d10b922cac21d860b16d2148428390550aba112a01fc95900a22d2c56c819902fa00fc6958b6d009e434a028c95915b22d2c0be83d5212243543a9877d00a22db45a586eb009f2c64368804f1e1501465a5857d0aae2c64027c4610c062d9201fc37116d900960128f41007e37ac0408025009e161c74a8051046600fc0a080c480a301ac2c380251d2a2e0a01fc07100d600947a0864d0b0e3a546b68d910d16013c41e886907b608e401f86830ae633546ae85e91d92039c7c9838b072e042c763403f80e20094345883d07b6013c2c3803f00a2053c25e88f080a300fc01283db0b0e3a5434581ae807f01c4012868b107a364411c83db0b0e21a40f0806b1e82193474a8d6d009e3b442bb821f1d92039c455851d070602a4082810b0ace06c4875809f089601b415f8277192228d40a88051063200fc148830b201a11ec6ad409f8bfa0092038c0250bfa01c2040c52d0bc901c604f807100d602042968566813f01c42c380251ada1a2c027809f1c2e15da04fc025037a24ec2c38e9500e21a2c0408683097606ba040c0250b0e35b4345804f1c2e3352038c0251e8219342c38e951b22474c2ee883d0b3e0e0c632822301d201c404085b30a3a042c537806d03c2027c22580c5033207040d6815501aa15cc0c98423146a36c464887b10632081c0a440d58582046a062c06b0acd027e2c380251d2a3d043268c65107a020428e8a6f03c201b46f98223020a042c2d9807101d20e0c03580111ada1a2c2ee804f0a5a156c768854b1cc60a241438193043a0e542118c91146a05443d883190116081c15b87d10e4a137c36a8d770232403a040c0110b0e00946b68d911e8220f449d83db04ba02f4063816c80e30434088893a80d7180c012c0711276009433380810d3e02042ac80710b0e2ff449d883d06e2027c0f180c50a3a013c27d806b01de039c0858609089601b42af868711662b9c475801112862c4c31180d500a2250c4a38949123601bc3b640d58416125a062c21f0b563502040c02500e224ec04f8587018a03840408d410ca60d2c0b74081818a01c449d809f0b0e187428d808103a60a52062c02500e224ec41e8275004a01c449d809f0b0e031433d85730c1a187c32984bb1c890316038893b013e04b42c380d5018a0092077c0711276027c33c82ad025903560128587107a1d8c03580711276) (q (ReplayFast.packedGroup 6 0x18bc02a815505160044060c0250181055e040862f00aa0a840ac403b875a113c01d4155810218bc02a82a102a903be0088a98810303bc31780ef0c4e055c1368b730102055c1368a4a8103055c040826d01de005434b81a70d1a18843308bb0834f055c0aa41858d1a2b220abc62b01df055c30f81850272055c31181570c3a0614028801502ae06d413686970fde1cc4036869301de14b43a1843501ae2fac61f8c3b1102308206bc6970fde1b04040826d01ad0616136818502af05640e580111e790206040826d02ae061630f8b7682af02045c240ef802203ba028c05107b201440aac26d16ed03160628aa0829b14b404441458926022207fc48f0111031e2b980888187031c044409b80da189c2ac8259104e157c09b8f5913aa0c7c1258145065a1472004c62d06a245ac75683cd04b2030c317806d00122dd40a680250c5203fc599809b05462e1a0a6cead079a09640618009171505162da82010289051e3018ae6823f01b400e81c3028902ae7c98088813b23ac0544015802a02745c240158c3e0026136811f16162b6c0558147023e01b434a87f10efe00240a681e10466292c5b9803f111a18bc59688a3046a00520a6c629149502ae08f82330c3a047c0a3823305f2188405540cd8e3603320a3cb7702730094044413784b202b208fc26d01022dda086c6d5021902260ee811f01122d6209ac6091679047e5ad811f16be04d442d8623148d04d630f8b588107471c46e81ae8013002458580830c4e365409a838304664524145862100a904d61c18697002200245648ac50d1608cc3118601146e198454e4129834e333437e411583e205c2089c47b00d9043625382b0820f004408a4101813e2d02055c6950fde00fc59686c10155014634980510ac1035e59680ab96e6388c5258b7306822c2a028c101015601440088107004a319409b822301ae0144316864e820f45ec428410180a2188c04e40518022009454a80510022009407740d78d2e1fa406b8607004a189c30e86c3107230c206bc607004a189c3e08c0500da47145ed40ab81ae18ac05540ef81822a5418b8b5881af00440128055051603068a48a94815700240088025158600240128146813b0204119406b8a1601b200ac5090fde1b040c2908d0c46292a005c60300d616bc1e6860b0c121484635806d013a01ac2d78563079a03041a8806b0016180c2d7860b015631ac29081df020e0052060c00b04f902ae1db8139047a035c329409d8aba07145de406b8dd60dc42038d11238e44bc301800b0c16078c27a801500d60714054406b8dd60dc42038d11238e44bc30186870016066430581e301b2034c27a801523ee0b6c8e4801b00320074259841b006702ec52640158d0e182403680110dde195467b884f1719002e00a8603002a00cc12d800b015100ce34586410d52101c5d68e950b7a03040358882801700543208bad04e6002a00ac081002a0f345a98015079a0ed40408adf002a0f341da8081079602a404e8259080e00cc3a6824702521ab42be861d015603bc30f862317ee1b9c53340ef802a0f3404083cb015205f41da809d04b2101c019874d048e04a4356857d0c3a02ac51e801101de163c30f862312de040416c8eed029a293a080ca7f02022e1a077c015079a02041e580a902fa0ed45be809d04b2101c019874d048e04a435486ad0afa18740558679147a42a43cd82b5041a187c3118113019203bc53f8c35020314243738c4081df03bc79840ab8102004455f8a8b155a004401f810d153902760198015080e1d3404e824d025216bc356409d806600541e583b5147a0f3404080a9080e004413290bb043647844b78a9f007e02ac5a94033802a0f2c1da8a3d079a0204054801104c20954080810f0c3a00cc55f8a9d007e2a2c556850902fa3724311809c80670054087861d04aa09841e583b5147a0f340408623006502ae0558134806702a40198135007e02ae0558ade826b2bac5f781a3140d02ae0be81a3145e142463f4033942e02ac0aa4015837600cc30f801101520054306403380661a1c13080270c4616bc22b83c905e100ce34381570c3e01b40ef860b037600442908563020e1bbc32a81350066322431183d703b20b8a083d1f7020e4724288822f054d06ee30f825f1122182c2ae8521038a01b45738bbc82130424171414d96ea0a3c54f41138d5a241430d410982f602ee47081091ce637e2040c0bb0c3e02045ad40ff86c207e205dc081014f09b45ac408384da015414580fe81030534040862102b102060088081029a0702040c0810375001600283068103188c04080250b1e020c2c8857d1906029c11586950fe21dfc2d2803e814f1044207874d10f9020e04086210c3a15f40a680250022032c068825506ae1044352826d0d46188c41986950fd21d1c3c581c7017615b40ea80a50c3608dc0538083022613ec862803e8177188c00885791c8214b405d861a838f121c40f81f903ee026c098836d007e2aa46f48a9c8103071c0dd81d304aa46dc0e680cf10fa10441ea8833238e09b40a68ddd05062b6c04090d51699074e0e691b710f20bc4356867b06fe04a20e6c4991d9a368a0e3c1bb0c420154145814d04da03fe00880fe83830154145826d01fd06ee0a6815984da2dc20a6c14d004a190a0a6c14d0d2605620a6c8170a5a) (ReplayFast.packedGroup 6 0x35a027c015000e152c2ae8559007e0054035804f015628f469589ad1b7206841214083802a026c006855d010603c44a080d50276273204dc015001a014c2ae80d10c16020c07880a913d6026c4de40f1802a001c301885d0a9615747518e9f020e07540b28cde8107005430480530aba020a06ac015000e152c00680530aba156401f806b0156041c09280d5106d034600a8609002a01dc0ae8053000e180c42e8435001a15742ac80a9007e03444eb826b15962af411881d302fa3e2451e8f0a81a3173c57d8a270346309205ec06b007d02ae00a804f029e077a054c0150ab200fc0358ca4813704ec5674077802a157405440458c120052003c0150aba001c16f869f001a156420a823b0819001e055801501360114301855d00a6003455a82e90292001c34f85590c12408408382ab00ee35ac030c0610029026e00a81590c061574029800d156a0ba434f8559013502b60c282e2808b0054301855d00a6003455a82e90d3e1564022860b01371c8c6b54045802a014c006855d0292041c00a869f081e005434f855d00a6003455a860305d227d40228d6a80ef366c2094045802a00342ae8559008a189c29487231c760bf2022c0150ab205ac4078a2500ee3b12006c0150d3e15746de800d029a04ba006c0150d3e36f43058603001a156403880150d3e36f42ae814d008a026c0834071a14a31ac6b54045802a053404d869d0d3e01140a887d305e1011600a8559001a02ac0aa840f017a030a006c0150baa180c34e869f0a961ebc2a280530aba36f4083800d1df601144a1807101a20d4416580ad0812322407889b5051e2502078c5e1129d02b60fe80ad191901c600a855d0a961ebc08385d50d3a151402980cd053e18bc5904045802a157434f854b0f5e041c77d8dbd001a156409685d50c06217434e854500a6066c475816d1a6a04c40ce8cc519be35dc07884d3008a052c06682970c4601c409e4045802a045c34e869f0516034420482cb14063244022820f064a0e140ed816e81a303445c6419d8a9615140fd845d0261066e00a8cf903363c2408981771e163c3c3018320833733e40b6c0150a96180c42e81371a6a04b6338812c827f0ba46b54129827e04a205ec21f017a0de20b1ccd11ad5058636e82690a5503f630180148137025404d40d7807601b200ac01501ad024618d80fd012100ee7d38778802b0054310803a82ab05340f6825501860734060890482a3053406340c181c24372053c139007d020629d8c6100ab074c036401580aa029c00881550076187c373801480ab18b400a80c10272056401f808102a236b402a41518a12053419985cb231a1f1c243877f1ca6031a0a5cd391dca0674735413783aa1bfc74f41319ba207bc0e6405d8bb20174008862f0aba330a088c521094e38ec08880e506b60be40af411f823e35d40ea9050823f07640bb8d76803f007c74e40d59c0e3d4c0f38ea281a30a0417140c59c920a1417a40b382a60e8a04dc099039901fe09f874a80df002409c80d680d335fc028d05902264182013c06f01650026304860b02720f34004882713aa3d64083831f20e900960898f8911c63c2a00fccdf02263a7a004c5590c060f34008800907f205b400f8e9d004a013c2d685b306423a948108e571d3e137c10380690226337c8b082df05b60b3c6338e8d1cd601fc648402583b205dc74f816119bd007e2ac801102da0f34004860310ba3a7c00f804f03aa337c16f81330829007e2ac84c508950026008800901a2007c09c855f07e9007e09c80250012004400f814300a1009606881390189002604d88270012471c01381070abe0092004c13111f6096404d85b50012132402581f701a2218414d821f029627541a7813907ed026e0988005013603442b3409b800a004400488fb079a36f404d85ad23ee02dc8bb811e81a3056409881390ab6156405480d101aa00440f140d591f609642ad91f703ee04940b140d1827203442ac825f002209640f180a881a304c405580d1079604e42ac803b0262156405485b50022188c45488fb03c503461e580d1076a34aa068c131079602a42d680d10a9a19ec34181b105c2054409b80d502ee076469441378342066c67e81d919fd034609883cb002207ac47d805700120b5c2ac81370baa420405b860d059a18c48b580d1076a143c1b441eb8ab20f2c05480110272078e00f813b00a1077e787819b1f1905160a2808880db120403641dd88b601b20edc45900d9076623c806c83af143403641d588fa01b20e9c46100d902262bb8088839b15e404441cb8af602220e3c58f0111070e29980888383056468c41bb82b2078a0aec01102b901be2e4806e836b1a7c7c441a7802233dc228418585020f5a0acc60b0c3a00ea0abc50500d9005600a8b7482ab005454f40d7802a2e2a062c0151839030600a8b32814f00545274081802a2e1a02ac0151689014600a8a32807700545c14025802a314200fcad1002b020400a80550c4e009200ac015003e1a5c3f48747051600ec028801104da02241b581851ba90096012862b04da00943108b70804b09b406b80c1014e00945bb40c181ae020402a828b0022030406240d781020154145803b002200fc06b861f1e6d00ee028862f0d26020402a82a1053e0a5c0ab8155007609b4317808100aa0a845ac41558102)))) (q (q (ReplayFast.packedGroup 6 0x1360ac801b009a02fc07880f300d601bc652403b80760152037c01b02b2050436e812101fa013e023816c809b0564083809f01fe04040358ca5021a011e0ac8046809302fc04f8106807b03f442480d701a20574014c1d31941009652f806b14c9007605f8521016a329200dc011016e006c09781390051006e05b8139002203f400e804519a2112c3178cc70996006c16580c900dd006e0088139025e00942d98ca5008a006c07e801d10ba026c05b8cd1089618bc663825705c604ec4b28b7f026e08fa012c01b003a0044097809b0139007607e801d004a0c8472a4025808a007407e801b016e04bc01288eb007a18bc013804c807b04bc09c801d003600944758045136a007400d802511d603f409780110272253405b804d0dce00f2012c0fd003600740228d6b0b5a078405b812f0272167c0088821009a02bc62c807d0c460f040278049004a35dc67c854f184e0bec601407d816e04e4055404d825e04e43cb804d20a100762d9801b01fa35ac174842b0349006e00d812f23ee0044099808e80370b7c09791f7016e004400d85b300f9006e09791f7016e004400d81b900f9006e09c812f23ee007431781fd214e1f3c310801b05ea01ba00ec12f23ee02bc08b87cf003902be09c812f12c9007609791f702ca04e408b822b214e006c00c801d0252106c31182f701ca11c405741298022329409c812f23ee01cc05b8b4714a22cd405d82dd05ea04a430e8ace822f04e42da81f50ade02ba074c0e900d6045a0d8c0c11fb906be5f981571675069e01f806b159505460a883a2834b064c63580c6801306940ea800882c314a471d85ec80bb2d1c17d8b76800b00140b0401580ba0052088c0050221069622f8014828f051c00a4119823200520d1c1af002906861e48014833f0014195419d800a16c20cdc00504d10616002819e82e706ec00a416f800a0e9a0b6c005117d05ae002882e82bb2b9c00a415583ca00520a8c00510d9053e00289a4829b367400a414b91ba00520a4c0050b310516002886e82871f4c00a413f8dd6005209ec371002904ee00282ec826b001486f4131a1a60052097c55f002904b634e8014824b1a2400a41218d0e005208bc005174d04360028bb0821700145834107800a2c12080c005176503fe0028ba481e700144b840f1800a25aa077c00512e903a60028bb681af001457140d58d3e0052068c00515c903360028bb4817f157400a40b78ab20052056c00510c502ae62482fb183102a600a80f30072182403c844b021a1b2204dc0bf1b16005434e85d3024101b63fb80cf17ad01061678c90802701ac439400d802a1a7c0da845f02263e1a004c1b50029001e09c8b46800b00541e6800d000e00240208045000a01b404d80a90025026e020809f184d004e29d80130f4101b607e8041013e311a009c7310e5e172c02a806b18850016022806d037a07141158159033201040028013013628c462582fb1b5a0dbc2a0828f02be314a036c06d000e02a617d8041008a2dda003c041000e2d1a036c159000e01040368c1b000e01b40208c03002a02a4035806d000e010407e8c1500aa00ec09a406d80da004c1b780150c120104002809f145101b600a80a92042056407e8041000a004405586090d7a14ec3d0872f0e6202b40e9806d00d628c2056c5cb142502ae1a380128153005430480410012001c59d809f1885029e7e084351a72013c0bb83211f8d026e02080050026001c60d81431461020e7518ea518d6002a037c0bb14a1013e7e18fc1022634e2020c007009e01040ac8b428083004c0858040809f0054053806b0c12180c0098041000e04e40ac800515ce013c59e8b71169a2dbc0a1808103a61fec5f98caf18e615f459686dd02e60512027c0150c062b9c053806b000e04e40ac809f02022cfc59b81d301d1011e3108520808300140228041013e279a020c00713c60016002825904a2001c2b1403d85f624ba002c41505aa10541a8841505be00543048015001a00140cc804f008e00242908603082a01bc0f0800707f2112c6b584550952010401e8e011f0e415c69e87f8807b05dc01e40419afa34e46918243198a081c020403d9af641a401e8f8c80df005408180b722ee007430180090a4204fa023c00d000a103c023821f03f2130c0444047802a157c317804708ae1824301841506aa001c1bc868700c22b9c0d382df1ad500f6103803c808f0054002840f082a0cb4317862105e60d5434482d50596062c02380d901fe031c0e18f20808f105416582d5078a103c1968765012a011a027ccc90019004e00a80130c1203ba004c00900290036003800c8013157c0044013813e00440038a92801b01bc2b1400b99be075474f4007802a0f3400a8007001a1564005804f1902004c26080830ffa0542041c015000e1514005800d009e004c02b87050206104c64084450aba47dc34e80cd01fa0f9c056404f8016001c006862f061e093a005c015000e152c006855d0ab2013c311862f204242ec0058af7034a0542027c015000e013c2ac812c80a701ec702404f802a0034029855d0136013c041860b01e224f451c813b1391020e00a855d0106182c49e4083802a0034029855902ba28fc5398a7d1472068c4e4404f802a026c30180830c12005400384350aba15640278939126e24c449a81d300d6) (ReplayFast.packedGroup 6 0x1e12004c521098e129c36e8141033204440af801505f200a405d4003803200040398159017e06640d681b300060c8429084a70012131c25c8c0104121b1c3b4801b004204440af801505f20422010c521094e014a00dce9f1f1202a47014009800600140ac80190282062429084a7031a1afc19081b3035a0004039800d003e38f436386c90ed21b54158800900364144701871d19d6416a00dc4a70226380438e807b20a5002626780590a5204147054003803206cc0d6800100e600140928ca502ee03dc0018d6b1d3a3e1c0e7886718d638f42678399108a415c8aa8c9103224122001c001003232940ea81b3035a01cc02280bf0332217422580090016129c71e80a90d8e380c3b480570982114482d841709a21222000c159003202fc00080c10ffa31ac0d890a5194a006c27780211aee01c46bc80450896129c03d87850f12448436d8003035a06cc66f8d230562132c6624003800a011405f844b094e000c0a884cb058e0b2c6628d3901463592001c0050706066467c849f1a1e02fc22584a70022348c0e480fb040632cc0b8818303c207c400180a1198900860008135003206dc00e8004803700140ac87fd214a329448080c10332039c89f8d25031a08842d482cf000a0e0c6bf8d231ae633e468784d701f60ca4046400182b2006405f800111120084899801b1afa011401281b3005a14a4715402d89d6090c01f4025a26600146bb84df008a056405f8199070633e4108854f030e2d3c37a912103ba1e0c0128e1b0fc213ac6bc8d6b02d21222012c00502b235cc2d482bb0596062432b8d65194a13c40488d78803700140ac8019036e0b3c1d1819f1c35000600082db0002056400c80bf033235f46bf8045058e0b546b2802d19f2009400d80e502820b12016c00519220c640338d7f1afa138c1c181b31a4603e4103818f02ea1e0c11f819310ba0ba41908d791aea105c03a8ca4800300140ac801903320e0c00082df1a7235f46bf82cb09c632440338271064e0acc3949159216a00b40d98d23040e060407d80ed194a33142648520805b00141c18cf90746127c19681491a1d0006002801903320e0c0008d7f206241b47e581b7037e3c4c75382170df643c40f980408003011400c8005024a0e0c0008d7d05c6359427182bb063a00940d983990736348c4338d7301f2081c02f83fb02fe1d74109402582b2006405f819919f2006c6ba80ab004a073c1fe80e30c4600a2012c0051aea084403284e3070635ac6bb85210832153c25381870dea44843c183050912331438e8d7880370844032831d09c600141c1885d089635dc2a7818722420c140c08cc5098e03d2000c00100360be400c8087038a06dc002815907060b3c64883a3064e067c01f85291cfe32942008f2f03ae01ac85f401b8fca012a009c005024a046c40883a2800300640ac801b05f202ec0098097010a06dc00281250001006e02280250032006c0ac862f0025006e04b81c5037e02140db8005024a056405f801b000305ec6ac818b000100a6002812502de0292012c019038a06fc0db804502b202fc18987e50035007616785a88037112c290801b194a06bc012401b800a0e0c7848e9d1c021ef47c34019803a172400c801a803b011400280111212010a00dc563000a004406180950085006600280111202010a002c159025a006c00c80fd003a04bc0d981ad008a00bc01e80b100521b7400287ab024e1a1402390cc8053006c00c804501fa00a400e812f017e00446528d6b23a20d14676813d005a069c0748055188d00b600d8045003202fc07e8029003a32946b591d1032e038c07081b3068a33b409e8657001200b4648812f0116485201ec01b003203f4014812f017e00742908336805f011401e80450036006407e8029005a04bc05f801d002200bc171819704921b743848d6a807b006c00c80fd0052007409780bf02d602b40cb8e3b23a235aa016c0fd00360064095812f017e0074022802d032e038436e8163058500b60228019025604bc05f801d005a474416181411ad500be008804501720b8a00cc01b147a42ac84b81f7003641c4017819501c6049c406812d0d0a34ac84b80190b7a17d40e54019803641c4017819501c642e400c8155147a42ac84b827e8033006c83881950032033c23b401d803a006a014c2e9039e00bc0718196803b06dc4d6401b808a0074090815901fa006c0148ca50dba05040274029803600fc014801b02ae01ac0ac80110e6630945f186e70c5e29ca014c01d01fa05740148048803b012401e80fd003600fc00e8199046a01340e9806f02b200fc57f806b194a0c840c28f88809b309c00d8159009a01da009c03f0a42004c652404d807e30b4373806b009a29da00ec01d184e267405f809f1805007603b801b00ba02fc4da86e712820564317801c80bb2d1c00d8049007e05645c4806b00ba020203bc049007a03f400d801115922a3403b8943017e027c55c4077807e004411a8ac100df06640e9817d1e163b5c0a281ce809300f407e801b009201bc0088ac5128602fc04f8ab280df01dc0ac8b6f00ab01bc17d8b3b1826015403583f080df173c2fd80559676304c536806b009b32943178520809300f407e8b4f003601244248af88093056400d823516f606640358ca5030a321201ec10b007a0134066804901dd)) (q (ReplayFast.packedGroup 5 0x2c6b58003020a000409c806102b2148409280470c5e03140194007801635ac000813902b214843178005000200241f682c71922002c6b58003020a04e4003800f02ce01a4069804704f2005402281250316043c0088249001a34bc06d89df03f900360068d6b000e02fc00882250026037400f4015864e00141c1846480271c94888910f0d8e127471e8d0e801f002c6b5800301fa00040698139008e05ca001c0fd000a002c6b58009000204e40ac815300e2000a005c009000e06dc0008005024a021404382cf02a6315c08d83a9028610cc0a74009800e000400281310da203f40048d6b036e0072004c0010272056400281250282011c0e040078012464c0034009800204e40028011008a010a003c0010272158a001c4eb027d000600080b7025e004407e8045000e0024007844b0026002c2c182e9002a006417d90510006056c5304003808a02dc22580fd0022000c3a5811f154e00ec5554019802a01140078bf8802b0004022800f016e112c0038bf3193d004e0008045001e02dc2258007025e004464f802705f62fcc66b400b8002011405b800f0896002c003400f800e003c17d8621008a3122007c6210012001c0228c49000204bc0088a9b150a01fc4dd40098c5e188c0038045001231242e587c70ed6469c5fd400b9d3a002617d8828800f000405b8006800704bc8fb82df05b60b3c05d801300da31c2000c0fd000a0e0c00c8199017e056400080450006002465281d501ee005442e844b1e16129c00d90610362417c00584d5042201e40d486c7062a1bcc3b48657030613c4007848920b5006e00c800100e6011405f8003001200548e88cd110ba32940ea8011003615f40108035007200dc228805b10aa020c70181150399008600c8001000a01140018009002a217400d8ca509ae02fc22584a703aa3c2c07b8199070601e40e886c71e9e1da4011848b20b5006e65284d7000a075478580f7017e06641c1905f0422006c00581d103523d3c191819d201d002e8e88cd1194a07540398011006a00e401b845100b621540058e03022a072a00dcca509ae03dc0ea8199000a16a482582c7065200c47e14015994a03dc0bb800500e606646b58f09039e1b4463584cf20b2415c0cf82110b52412416383290062029a004c003003200040ac8199064214840a086dd0d7e062400480510036132400a401b80b21484253806300e6044401b80eb1e9a1b1c36491550de61b5405081e10336003400d8f0b20be40a410881aa803700141c1811320ae3c242a78cd8802b38040898e02801314840cc84c7097200246e08e03000a1b7435f8e0904220e0c010854f118a) (q (ReplayFast.packedGroup 4 0x376c0bc83011ef5001e0028125001a000c00491d119a2001c45d88b90d06073200ac00b0012000409c820480270004002812500163bac0018011023a004c006800702720564091811900c2039c652810303ea07a405e89ea8017001400b811b0002003400481390ac6073400380130016005c0008005002a054c001800923a2334409288b923ca0b8c09181c8802f0004002801507da000c0048cd1089604941658395058e326c02b862f0c420bbc01940158002001400980030012112c0ac8131074618846d840138002071c000814301120036001800919a2112c0008159000a04940068143038e031c09f81a10d06016c19a912900ae18bc0568032801b000400680030012112c07e862102e5003606d800d01fa002400184270896334431085c6801f000c00780131ae602a46ff4013802a037c0098d38802b000c6b280a91bf1004e06f826f1989003e74d8e6b18ce395c1378e8c801b002400081390ac6000c2258cd1000e0564002812500221a143178cc70c4203f4005828d03820e5401f816102b232940358b808017000400281b7059e021c0594009800e001400880bf0345001e0018095002e00ac04c804500b611440a581ca8007000409c81590006024c04c80cb01b20e3c2948ca50952230c03588ce800700040a38007000a) (ReplayFast.packedGroup 1 0x1aa0114003801500060044005811d001a002422584a723a20004002812500260b8c1cc839b193604f40a6805719ca06640f4800f1ed2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33511 : (runProg 6 (evenMask 217) (s33511,get4 s33511 0) p33511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h93 h100 h107 h108 h110 h116 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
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
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s33511 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3923,Z7618,(R u1 Z4 1)⟩,⟨(R u7 Z707 7),(R Z4999 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5757 u53 53) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6993 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4383 u29 29) u93 93),Z7820,(R Z166 u20 20)⟩,⟨(R u65 Z851 65),Z5300,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1839 u44 44) u52 52),(R u61 (R Z6255 u28 28) 61),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2962 121),Z7102,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4679 u53 53),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,(R (R (R Z5509 u29 29) u93 93) u100 100),Z1088,Z1088⟩,⟨Z2036,Z6758,Z2036,Z2036⟩,⟨Z3439,Z7241,Z3439,Z3439⟩⟩,⟨⟨Z512,(R Z4846 u100 100),Z512,Z512⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R (R Z5581 u29 29) u53 53) u93 93),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2425 u45 45) u63 63),Z6848,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3661,Z7438,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4002 u100 100),Z7673,(R u65 Z25 65)⟩,⟨(R u71 Z746 71),Z5040,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5796 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u118 Z2806 118) 126),Z7037,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩⟩,⟨⟨Z269,(R Z4440 u45 45),Z269,Z269⟩,⟨(R u84 Z903 84),(R (R (R Z5339 u29 29) u63 63) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1921,(R u61 (R Z6543 u28 28) 61),Z1921,Z1921⟩,⟨Z3255,(R Z7131 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z421 65),(R Z4742 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5529 u29 29) u93 93) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u100 100),Z6782,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3495,Z7269,Z3495,Z3495⟩⟩,⟨⟨Z557,(R (R Z4879 u45 45) u53 53),Z557,Z557⟩,⟨Z1387,(R Z5627 u45 45),Z1387,Z1387⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,⟨Z3712,Z7471,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4120 u63 63),Z7713,(R u1 Z41 1)⟩,⟨Z783,(R (R (R Z5223 u29 29) u93 93) u100 100),Z783,Z783⟩,⟨Z1743,Z5841,Z1743,Z1743⟩,⟨Z2862,Z7056,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z305 7),Z4526,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z958,(R (R Z5389 u63 63) u107 107),Z958,Z958⟩,⟨Z1957,Z6719,Z1957,Z1957⟩,⟨Z3335,Z7158,Z3335,Z3335⟩⟩,⟨⟨Z458,(R Z4783 u63 63),Z458,Z458⟩,⟨Z1197,(R (R (R Z5547 u29 29) u53 53) u93 93),Z1197,Z1197⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6800,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3546,Z7314,Z3546,Z3546⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4923 u29 29) u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1432,(R Z5660 u100 100),Z1432,Z1432⟩,⟨(R u121 Z2548 121),(R Z6907 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3776,(R Z7523 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,Z4291,(R Z7753 u28 28),Z88⟩,⟨Z804,Z5263,Z804,Z804⟩,⟨Z1773,(R u61 Z6003 61),Z1773,Z1773⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7077,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4594 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5435 u45 45),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1996 7),Z6739,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,Z7203,Z3385,Z3385⟩⟩,⟨⟨Z483,(R (R Z4823 u29 29) u93 93),Z483,Z483⟩,⟨(R u121 Z1271 121),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z6823,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3615,Z7378,Z3615,Z3615⟩⟩,⟨⟨Z652,(R (R Z4968 u29 29) u93 93),Z652,Z652⟩,⟨(R (R Z1579 u29 29) u63 63),Z5714,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6940,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨Z3830,Z7581,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3947,Z7637,(R u1 Z13 1)⟩,⟨(R u7 Z716 7),Z5015,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,(R Z5770 u53 53),Z1640,Z1640⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6998 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4394 u29 29) u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z859,Z5324,Z859,Z859⟩,⟨(R Z1893 u45 45),(R u61 Z6323 61),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z3048 121),(R Z7108 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4692 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u118 Z1109 118),(R (R (R Z5513 u29 29) u45 45) u93 93),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2044,Z6764,Z2044,Z2044⟩,⟨Z3446,(R Z7249 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z519,Z4853,Z519,Z519⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z5585 u29 29) u63 63) u93 93),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2431,Z6857,Z2431,Z2431⟩,⟨Z3670,(R Z7446 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4014 u107 107),(R Z7690 u28 28),(R u65 Z29 65)⟩,⟨Z754,(R Z5046 u63 63),Z754,Z754⟩,⟨(R u65 Z1698 65),(R (R Z5811 u53 53) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u118 Z2813 118) 126),Z7041,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩⟩,⟨⟨Z287,(R Z4474 u100 100),Z287,Z287⟩,⟨Z915,Z5367,Z915,Z915⟩,⟨Z1925,(R u61 Z6603 61),Z1925,Z1925⟩,⟨(R (R Z3259 u125 125) u128 128),Z7138,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4749,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5534 u29 29) u45 45) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u100 100),Z6786,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3503,Z7278,Z3503,Z3503⟩⟩,⟨⟨Z573,Z4886,Z573,Z573⟩,⟨Z1391,(R Z5634 u53 53),Z1391,Z1391⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6891 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3719,Z7478,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4211,(R Z7733 u28 28),(R u1 Z45 1)⟩,⟨Z788,(R (R Z5228 u29 29) u93 93),Z788,Z788⟩,⟨Z1758,(R (R Z5859 u53 53) u63 63),Z1758,Z1758⟩,⟨Z2866,Z7061,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z317 7),Z4534,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1002 84),(R Z5407 u63 63),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u118 Z1966 118),Z6724,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3352,Z7166,Z3352,Z3352⟩⟩,⟨⟨Z467,Z4796,Z467,Z467⟩,⟨(R Z1207 u20 20),(R (R (R (R Z5551 u29 29) u45 45) u93 93) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2171,(R Z6808 u28 28),Z2171,Z2171⟩,⟨Z3566,Z7342,Z3566,Z3566⟩⟩,⟨⟨Z593,Z4934,Z593,Z593⟩,⟨Z1436,(R Z5669 u100 100),Z1436,Z1436⟩,⟨Z2560,Z6912,Z2560,Z2560⟩,⟨Z3783,(R Z7528 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4303,(R Z7760 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z808,(R Z5267 u63 63),Z808,Z808⟩,⟨Z1788,(R u61 Z6043 61),Z1788,Z1788⟩,⟨(R u118 Z2908 118),Z7084,(R u118 Z2908 118),(R u118 Z2908 118)⟩⟩,⟨⟨Z334,(R Z4614 u107 107),Z334,Z334⟩,⟨(R Z1046 u53 53),(R Z5448 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2012 71),Z6743,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3412,Z7208,Z3412,Z3412⟩⟩,⟨⟨Z487,Z4828,Z487,Z487⟩,⟨Z1288,(R (R Z5569 u29 29) u93 93),Z1288,Z1288⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),Z6831,(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,⟨Z3620,(R Z7401 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z663,(R (R (R Z4975 u29 29) u53 53) u93 93),Z663,Z663⟩,⟨Z1588,(R Z5729 u45 45),Z1588,Z1588⟩,⟨(R u116 Z2644 116),Z6953,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3859,(R Z7590 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3963,(R Z7646 u28 28),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),(R Z5020 u63 63),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5779 u53 53),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u118 Z2749 118),Z7013,(R u118 Z2749 118),(R u118 Z2749 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4407 u29 29) u53 53) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z885 u20 20),(R (R Z5329 u29 29) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1902,(R u61 (R Z6411 u28 28) 61),Z1902,Z1902⟩,⟨(R Z3069 u107 107),Z7120,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4711 u53 53),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u118 Z1121 118),(R (R (R Z5521 u29 29) u93 93) u100 100),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2052,Z6770,Z2052,Z2052⟩,⟨Z3470,(R Z7254 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z541 u107 107),(R Z4864 u53 53),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1375,Z5602,Z1375,Z1375⟩,⟨Z2443,Z6863,Z2443,Z2443⟩,⟨Z3679,(R Z7452 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4038,(R Z7696 u28 28),(R u65 Z33 65)⟩,⟨Z771,(R Z5055 u63 63),Z771,Z771⟩,⟨(R u65 Z1704 65),(R (R Z5824 u45 45) u53 53),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u118 Z2821 118),Z7045,(R u118 Z2821 118),(R u118 Z2821 118)⟩⟩,⟨⟨Z293,(R Z4491 u100 100),Z293,Z293⟩,⟨Z935,Z5376,Z935,Z935⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 Z6655 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3317,Z7145,Z3317,Z3317⟩⟩,⟨⟨Z440,(R Z4775 u107 107),Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R Z5539 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z6792,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3519,Z7286,Z3519,Z3519⟩⟩,⟨⟨Z578,(R Z4890 u53 53),Z578,Z578⟩,⟨Z1423,(R Z5639 u53 53),Z1423,Z1423⟩,⟨Z2489,Z6895,Z2489,Z2489⟩,⟨Z3756,Z7495,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4246,(R Z7741 u28 28),(R u65 Z65 65)⟩,⟨Z796,(R (R (R Z5234 u29 29) u63 63) u93 93),Z796,Z796⟩,⟨(R Z1762 u100 100),(R (R Z5871 u53 53) u63 63),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2873,Z7068,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z321 71),(R Z4554 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1007 84),(R Z5417 u63 63),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1981 7),Z6731,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3359,Z7182,Z3359,Z3359⟩⟩,⟨⟨Z473,(R (R (R Z4814 u29 29) u93 93) u100 100),Z473,Z473⟩,⟨(R u84 Z1219 84),(R (R (R (R Z5555 u29 29) u53 53) u93 93) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),Z6812,(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,⟨Z3572,(R Z7356 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4940 u100 100),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1440 84),(R (R Z5692 u63 63) u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6922 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3818,Z7541,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4334 u107 107),Z7776,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z814 1),(R Z5276 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),(R u61 (R Z6131 u28 28) 61),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u116 Z2916 116) 118),Z7090,(R u118 (R u116 Z2916 116) 118),(R u118 (R u116 Z2916 116) 118)⟩⟩,⟨⟨(R u7 Z338 7),Z4650,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1072,(R Z5483 u45 45),Z1072,Z1072⟩,⟨(R u71 Z2019 71),Z6749,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3418,Z7220,Z3418,Z3418⟩⟩,⟨⟨Z491,Z4835,Z491,Z491⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5573 u29 29) u53 53) u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z6836,Z2339,Z2339⟩,⟨Z3645,Z7415,Z3645,Z3645⟩⟩,⟨⟨Z683,Z4981,Z683,Z683⟩,⟨(R Z1600 u93 93),(R Z5737 u63 63),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2649 116),Z6965,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3863,Z7598,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3990,Z7654,(R u65 Z21 65)⟩,⟨(R u71 Z739 71),(R Z5030 u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R (R Z5785 u53 53) u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2761,Z7022,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4414 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z5334 u29 29) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1911,(R u61 Z6503 61),Z1911,Z1911⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z7125,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4732 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5525 u29 29) u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2064,Z6774,Z2064,Z2064⟩,⟨Z3475,Z7262,Z3475,Z3475⟩⟩,⟨⟨Z546,(R Z4870 u107 107),Z546,Z546⟩,⟨Z1381,Z5614,Z1381,Z1381⟩,⟨Z2451,Z6869,Z2451,Z2451⟩,⟨Z3696,Z7465,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4068 u29 29) u93 93),Z7706,(R u1 Z37 1)⟩,⟨Z779,Z5205,Z779,Z779⟩,⟨Z1723,(R (R Z5837 u45 45) u63 63),Z1723,Z1723⟩,⟨Z2853,Z7050,Z2853,Z2853⟩⟩,⟨⟨Z297,(R Z4502 u100 100),Z297,Z297⟩,⟨(R u84 Z945 84),(R Z5381 u63 63),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1951,Z6715,Z1951,Z1951⟩,⟨Z3323,Z7152,Z3323,Z3323⟩⟩,⟨⟨Z450,Z4779,Z450,Z450⟩,⟨(R u71 Z1174 71),(R (R (R Z5543 u29 29) u45 45) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z6796 u28 28),Z2136,Z2136⟩,⟨Z3530,Z7301,Z3530,Z3530⟩⟩,⟨⟨Z583,(R Z4898 u53 53),Z583,Z583⟩,⟨Z1427,(R Z5647 u53 53),Z1427,Z1427⟩,⟨(R u121 Z2541 121),Z6903,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3760,(R Z7512 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4271,(R Z7747 u28 28),(R u65 Z69 65)⟩,⟨Z800,(R (R Z5257 u63 63) u100 100),Z800,Z800⟩,⟨Z1767,(R u61 Z5975 61),Z1767,Z1767⟩,⟨Z2877,Z7073,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z326 71),Z4570,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5424 u29 29) u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1990 7),Z6735,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,Z7194,Z3378,Z3378⟩⟩,⟨⟨Z479,(R (R Z4819 u29 29) u93 93),Z479,Z479⟩,⟨(R u84 Z1226 84),(R (R (R Z5560 u29 29) u45 45) u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2280 108),Z6818,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3609,Z7367,Z3609,Z3609⟩⟩,⟨⟨Z647,Z4950,Z647,Z647⟩,⟨Z1559,(R (R Z5707 u63 63) u100 100),Z1559,Z1559⟩,⟨(R u116 Z2602 116),Z6933,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3825,Z7558,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4373 u29 29) u93 93) u100 100),Z7797,(R Z162 u20 20)⟩,⟨(R u65 Z843 65),(R (R Z5288 u45 45) u53 53),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,(R u61 (R Z6195 u28 28) 61),Z1819,Z1819⟩,⟨(R u121 Z2955 121),Z7098,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4662,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1076,Z5489,Z1076,Z1076⟩,⟨Z2024,(R Z6754 u28 28),Z2024,Z2024⟩,⟨Z3427,(R Z7228 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z499,(R Z4839 u100 100),Z499,Z499⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R Z5577 u29 29) u53 53) u93 93),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6842 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3653,Z7428,Z3653,Z3653⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4990 u63 63),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1606,(R Z5742 u63 63),Z1606,Z1606⟩,⟨(R u116 Z2693 116),(R Z6982 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3875,Z7609,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3927 u100 100),Z7624,(R u1 Z5 1)⟩,⟨(R u7 Z710 7),(R (R Z5001 u63 63) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5760 u63 63) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6994 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4384 u29 29) u93 93),Z7824,(R u84 Z179 84)⟩,⟨(R u65 Z853 65),Z5301,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1843 u44 44) u52 52),(R u61 Z6271 61),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2963 121),Z7104,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4682,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5510 u29 29) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2038,Z6759,Z2038,Z2038⟩,⟨Z3441,Z7242,Z3441,Z3441⟩⟩,⟨⟨Z514,(R (R Z4848 u63 63) u100 100),Z514,Z514⟩,⟨Z1341,(R (R (R Z5582 u29 29) u53 53) u93 93),Z1341,Z1341⟩,⟨(R Z2426 u63 63),Z6850,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3663,Z7439,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4006,Z7675,(R u65 Z26 65)⟩,⟨(R u71 Z748 71),(R Z5041 u63 63),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5800 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u118 Z2807 118) 126),Z7038,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩⟩,⟨⟨Z270,Z4442,Z270,Z270⟩,⟨(R u84 Z904 84),(R (R Z5354 u100 100) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1922,(R u61 (R Z6547 u28 28) 61),Z1922,Z1922⟩,⟨Z3256,(R Z7132 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z422 65),Z4745,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5530 u29 29) u93 93) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u100 100),(R Z6783 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3498,Z7272,Z3498,Z3498⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4882 u45 45) u63 63),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1388,(R (R Z5631 u45 45) u63 63),Z1388,Z1388⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6886,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3713,Z7473,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4199 u29 29) u93 93),Z7715,(R u1 Z42 1)⟩,⟨Z784,(R (R Z5224 u29 29) u93 93),Z784,Z784⟩,⟨Z1746,(R Z5842 u63 63),Z1746,Z1746⟩,⟨Z2863,Z7057,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z314 7),Z4528,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z969,(R Z5391 u45 45),Z969,Z969⟩,⟨(R u118 Z1960 118),Z6720,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3337,Z7160,Z3337,Z3337⟩⟩,⟨⟨Z459,(R (R Z4785 u29 29) u93 93),Z459,Z459⟩,⟨Z1198,(R (R Z5548 u29 29) u93 93),Z1198,Z1198⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6801,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3547,Z7325,Z3547,Z3547⟩⟩,⟨⟨Z589,Z4927,Z589,Z589⟩,⟨Z1433,(R (R Z5662 u63 63) u100 100),Z1433,Z1433⟩,⟨(R u121 Z2550 121),Z6909,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3778,(R Z7524 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4294,(R Z7754 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z805,(R Z5264 u53 53),Z805,Z805⟩,⟨Z1777,(R u61 Z6007 61),Z1777,Z1777⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7079,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4598 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1017 84),Z5438,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1997 7),Z6740,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3386,Z7204,Z3386,Z3386⟩⟩,⟨⟨Z484,(R (R Z4824 u29 29) u93 93),Z484,Z484⟩,⟨(R u121 Z1276 121),(R (R Z5566 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),Z6826,(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,⟨Z3616,Z7380,Z3616,Z3616⟩⟩,⟨⟨Z653,(R (R Z4969 u29 29) u93 93),Z653,Z653⟩,⟨Z1584,(R Z5722 u107 107),Z1584,Z1584⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6941,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,⟨Z3831,Z7582,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3951,Z7640,(R u1 Z14 1)⟩,⟨(R u7 Z719 7),(R Z5017 u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,(R Z5775 u53 53),Z1649,Z1649⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7000 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4396 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z864,Z5325,Z864,Z864⟩,⟨(R (R Z1895 u45 45) u53 53),(R u61 Z6327 61),(R (R Z1895 u45 45) u53 53),(R (R Z1895 u45 45) u53 53)⟩,⟨(R u121 Z3055 121),Z7112,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4698,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u118 Z1112 118),(R (R Z5515 u29 29) u93 93),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2047,Z6766,Z2047,Z2047⟩,⟨Z3447,(R Z7250 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z522,Z4856,Z522,Z522⟩,⟨Z1368,(R (R (R Z5586 u29 29) u63 63) u93 93),Z1368,Z1368⟩,⟨Z2435,Z6858,Z2435,Z2435⟩,⟨Z3672,(R Z7447 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4022,(R Z7691 u28 28),(R u65 Z30 65)⟩,⟨Z758,(R Z5052 u53 53),Z758,Z758⟩,⟨(R u65 Z1700 65),(R (R (R Z5813 u53 53) u63 63) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u118 Z2815 118) 126),Z7042,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩⟩,⟨⟨Z288,(R (R Z4478 u100 100) u107 107),Z288,Z288⟩,⟨Z917,Z5368,Z917,Z917⟩,⟨Z1928,(R u61 Z6611 61),Z1928,Z1928⟩,⟨(R (R Z3260 u125 125) u128 128),Z7139,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4750 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R (R Z5535 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u100 100),Z6787,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3505,Z7280,Z3505,Z3505⟩⟩,⟨⟨Z575,Z4887,Z575,Z575⟩,⟨Z1392,Z5636,Z1392,Z1392⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6892,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3722,Z7482,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4218 u107 107),(R Z7734 u28 28),(R u65 Z62 65)⟩,⟨Z790,(R (R Z5229 u29 29) u93 93),Z790,Z790⟩,⟨(R Z1759 u100 100),(R Z5861 u63 63),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2868,Z7062,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z318 71),(R Z4539 u53 53),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5409,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u118 Z1969 118),Z6725,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3353,(R Z7178 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z469,Z4797,Z469,Z469⟩,⟨(R u84 Z1209 84),(R (R (R Z5552 u29 29) u93 93) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2177 108),Z6809,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3568,Z7346,Z3568,Z3568⟩⟩,⟨⟨(R Z620 u29 29),Z4935,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1437 84),(R (R Z5681 u45 45) u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6916,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3786,(R Z7530 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4306,(R Z7762 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z809,Z5271,Z809,Z809⟩,⟨Z1791,(R u61 Z6079 61),Z1791,Z1791⟩,⟨(R u116 Z2910 116),(R Z7085 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4623 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1047 u29 29) u53 53),Z5462,(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R u71 Z2013 71),Z6745,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3413,Z7209,Z3413,Z3413⟩⟩,⟨⟨Z488,Z4831,Z488,Z488⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5570 u29 29) u93 93),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6832,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3623,Z7405,Z3623,Z3623⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4976 u29 29) u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1589,Z5732,Z1589,Z1589⟩,⟨(R u116 Z2645 116),Z6954,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3860,(R Z7591 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3976,(R Z7647 u28 28),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),(R Z5023 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1657 u128 128),Z5780,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u118 Z2751 118),Z7016,(R u118 Z2751 118),(R u118 Z2751 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4408 u29 29) u53 53) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z887 u20 20),(R (R Z5330 u29 29) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1905,(R u61 Z6427 61),Z1905,Z1905⟩,⟨Z3071,Z7121,Z3071,Z3071⟩⟩,⟨⟨Z386,(R Z4715 u53 53),Z386,Z386⟩,⟨(R Z1123 u94 94),(R (R (R Z5522 u29 29) u93 93) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2053,Z6771,Z2053,Z2053⟩,⟨Z3471,(R Z7256 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z543 u107 107),Z4865,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1377,Z5606,Z1377,Z1377⟩,⟨(R Z2448 u107 107),Z6864,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3689,Z7455,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4042,Z7698,(R u65 Z34 65)⟩,⟨Z774,(R Z5056 u63 63),Z774,Z774⟩,⟨Z1706,(R (R (R Z5834 u45 45) u53 53) u63 63),Z1706,Z1706⟩,⟨Z2825,Z7046,Z2825,Z2825⟩⟩,⟨⟨Z294,(R Z4494 u100 100),Z294,Z294⟩,⟨(R Z938 u20 20),Z5377,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 Z6679 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩,⟨⟨Z441,(R Z4776 u45 45),Z441,Z441⟩,⟨(R u71 Z1169 71),(R (R Z5540 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z6793,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3521,(R Z7297 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u108 Z579 108),Z4891,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1424,Z5640,Z1424,Z1424⟩,⟨(R u108 Z2498 108),Z6896,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3757,(R Z7502 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4260 u29 29) u93 93),(R Z7742 u28 28),(R u65 Z66 65)⟩,⟨Z797,Z5245,Z797,Z797⟩,⟨Z1763,(R u61 Z5959 61),Z1763,Z1763⟩,⟨Z2874,Z7069,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z322 71),Z4562,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1008 84),(R (R Z5418 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1984 7),Z6732,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3372,Z7185,Z3372,Z3372⟩⟩,⟨⟨Z476,(R (R Z4815 u29 29) u93 93),Z476,Z476⟩,⟨(R u84 Z1220 84),(R (R (R Z5557 u29 29) u93 93) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2212 u41 41) u44 44) u59 59),Z6813,(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R (R Z2212 u41 41) u44 44) u59 59)⟩,⟨Z3578,(R Z7357 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z629,Z4946,Z629,Z629⟩,⟨Z1443,(R (R Z5694 u53 53) u100 100),Z1443,Z1443⟩,⟨(R u116 Z2589 116),Z6923,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3821,Z7543,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z141,Z4342,Z7777,Z141⟩,⟨(R u1 Z817 1),(R Z5282 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R u61 Z6143 61),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u118 (R u116 Z2917 116) 118),Z7092,(R u118 (R u116 Z2917 116) 118),(R u118 (R u116 Z2917 116) 118)⟩⟩,⟨⟨(R u7 Z339 7),Z4651,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1073 u93 93),(R (R Z5484 u45 45) u53 53),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2021 71),Z6750,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3422,Z7221,Z3422,Z3422⟩⟩,⟨⟨Z492,Z4836,Z492,Z492⟩,⟨Z1317,(R (R Z5574 u29 29) u93 93),Z1317,Z1317⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6839 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3647,Z7416,Z3647,Z3647⟩⟩,⟨⟨Z689,Z4985,Z689,Z689⟩,⟨(R Z1603 u93 93),(R Z5739 u53 53),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2655,Z6966,Z2655,Z2655⟩,⟨Z3864,Z7599,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3994 u29 29) u93 93),Z7659,(R u65 Z22 65)⟩,⟨(R u71 Z740 71),(R (R Z5032 u45 45) u53 53),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z5787 u63 63),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2771 u125 125),Z7024,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z247,(R (R Z4416 u29 29) u93 93),Z247,Z247⟩,⟨Z899,(R (R (R Z5336 u29 29) u53 53) u93 93),Z899,Z899⟩,⟨Z1914,(R u61 Z6511 61),Z1914,Z1914⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7128 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4734,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5526 u29 29) u93 93) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2070,Z6776,Z2070,Z2070⟩,⟨Z3488,Z7265,Z3488,Z3488⟩⟩,⟨⟨Z547,(R Z4874 u107 107),Z547,Z547⟩,⟨Z1384,(R (R Z5617 u45 45) u107 107),Z1384,Z1384⟩,⟨(R Z2452 u107 107),Z6871,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3707,Z7467,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4074 u100 100),Z7707,(R u1 Z38 1)⟩,⟨Z780,Z5206,Z780,Z780⟩,⟨Z1724,Z5838,Z1724,Z1724⟩,⟨Z2856,Z7052,Z2856,Z2856⟩⟩,⟨⟨Z298,(R Z4507 u100 100),Z298,Z298⟩,⟨(R u84 Z948 84),(R Z5383 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u118 Z1953 118),Z6716,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z3325,Z7153,Z3325,Z3325⟩⟩,⟨⟨Z452,(R Z4780 u53 53),Z452,Z452⟩,⟨(R u71 Z1175 71),(R (R Z5544 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z6797,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3533,Z7302,Z3533,Z3533⟩⟩,⟨⟨Z584,(R (R Z4900 u53 53) u63 63),Z584,Z584⟩,⟨(R u84 Z1428 84),(R Z5648 u53 53),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2542 121),Z6904,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3761,Z7516,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4276,(R Z7748 u28 28),(R u65 Z70 65)⟩,⟨Z801,Z5258,Z801,Z801⟩,⟨Z1768,(R u61 Z5987 61),Z1768,Z1768⟩,⟨Z2878,Z7074,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),(R Z4575 u53 53),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5425 u29 29) u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1992 7),Z6736,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3380,Z7196,Z3380,Z3380⟩⟩,⟨⟨Z480,(R (R Z4820 u29 29) u93 93),Z480,Z480⟩,⟨Z1232,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u93 93),Z1232,Z1232⟩,⟨(R u108 Z2281 108),(R Z6819 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3610,Z7370,Z3610,Z3610⟩⟩,⟨⟨(R Z649 u93 93),(R Z4951 u63 63),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1574 u29 29),(R Z5709 u45 45),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u118 Z2605 118),(R Z6936 u28 28),(R u118 Z2605 118),(R u118 Z2605 118)⟩,⟨Z3827,(R Z7568 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4374 u29 29) u93 93) u100 100),Z7800,Z163⟩,⟨(R u65 Z845 65),(R (R Z5291 u45 45) u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R u61 Z6203 61),Z1822,Z1822⟩,⟨(R u121 Z2956 121),Z7099,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4666,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1077,Z5496,Z1077,Z1077⟩,⟨Z2030,Z6755,Z2030,Z2030⟩,⟨Z3428,Z7232,Z3428,Z3428⟩⟩,⟨⟨Z500,(R (R Z4841 u45 45) u100 100),Z500,Z500⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5578 u29 29) u93 93),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2347 u125 125),(R Z6843 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3654,(R Z7434 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4992 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1614,(R (R Z5749 u53 53) u63 63),Z1614,Z1614⟩,⟨(R u116 Z2694 116),Z6986,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3881,Z7612,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3931,(R Z7633 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z5009,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,(R Z5762 u45 45),Z1637,Z1637⟩,⟨(R u116 Z2703 116),(R Z6995 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R Z4388 u29 29) u93 93) u107 107),Z7826,(R u84 Z181 84)⟩,⟨(R u65 Z854 65),(R (R Z5309 u53 53) u63 63),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1844 u44 44) u52 52),(R u61 (R Z6311 u28 28) 61),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7106,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4686,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1105,(R (R Z5511 u29 29) u93 93),Z1105,Z1105⟩,⟨Z2041,Z6761,Z2041,Z2041⟩,⟨Z3443,Z7243,Z3443,Z3443⟩⟩,⟨⟨Z515,Z4849,Z515,Z515⟩,⟨Z1358,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u93 93),Z1358,Z1358⟩,⟨Z2429,Z6851,Z2429,Z2429⟩,⟨Z3665,(R Z7444 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4010,Z7677,(R u65 Z27 65)⟩,⟨(R u71 Z749 71),Z5042,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5804 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u118 Z2809 118) 126),Z7039,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩⟩,⟨⟨Z271,Z4458,Z271,Z271⟩,⟨(R u84 Z905 84),(R (R Z5362 u63 63) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1923,(R u61 (R Z6551 u28 28) 61),Z1923,Z1923⟩,⟨Z3257,(R Z7134 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z424 65),(R Z4747 u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5531 u29 29) u63 63) u93 93) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u100 100),Z6784,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3500,Z7273,Z3500,Z3500⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4883,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1389,Z5632,Z1389,Z1389⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6888,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3715,Z7474,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4200 u29 29) u93 93),Z7718,(R u1 Z43 1)⟩,⟨Z785,(R (R Z5225 u29 29) u93 93),Z785,Z785⟩,⟨Z1755,(R Z5853 u53 53),Z1755,Z1755⟩,⟨Z2864,(R Z7058 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z315 7),Z4530,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z997 84),Z5403,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u118 Z1962 118),(R Z6721 u28 28),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z3339,Z7162,Z3339,Z3339⟩⟩,⟨⟨Z462,(R Z4787 u100 100),Z462,Z462⟩,⟨(R Z1203 u20 20),(R (R Z5549 u29 29) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2164 108),Z6806,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3550,Z7326,Z3550,Z3550⟩⟩,⟨⟨(R u108 Z590 108),(R Z4929 u45 45),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1434 84),(R (R Z5663 u100 100) u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2551 121),Z6910,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3780,(R Z7525 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4299 u53 53),(R Z7756 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z806,Z5265,Z806,Z806⟩,⟨Z1779,(R u61 Z6011 61),Z1779,Z1779⟩,⟨(R u118 (R u116 Z2905 116) 118),Z7082,(R u118 (R u116 Z2905 116) 118),(R u118 (R u116 Z2905 116) 118)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4602 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1024,(R Z5442 u63 63),Z1024,Z1024⟩,⟨(R u71 Z2007 71),Z6741,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3388,(R Z7205 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z485,(R (R (R Z4825 u29 29) u63 63) u93 93),Z485,Z485⟩,⟨(R u121 Z1277 121),(R (R Z5567 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R Z2291 u107 107) 108),(R Z6829 u28 28),(R u108 (R Z2291 u107 107) 108),(R u108 (R Z2291 u107 107) 108)⟩,⟨Z3617,Z7383,Z3617,Z3617⟩⟩,⟨⟨Z654,(R (R (R Z4971 u29 29) u45 45) u93 93),Z654,Z654⟩,⟨Z1585,(R Z5723 u107 107),Z1585,Z1585⟩,⟨(R u116 Z2640 116),Z6945,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3854,Z7583,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R Z7644 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),Z5018,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5776,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7003,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4397 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z873,(R Z5326 u63 63),Z873,Z873⟩,⟨(R (R Z1897 u45 45) u53 53),(R u61 Z6331 61),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u121 Z3057 121),(R Z7118 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4702,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R (R (R Z5517 u29 29) u53 53) u93 93),Z1114,Z1114⟩,⟨Z2048,Z6767,Z2048,Z2048⟩,⟨Z3454,(R Z7251 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z525,Z4857,Z525,Z525⟩,⟨Z1370,(R (R Z5594 u53 53) u100 100),Z1370,Z1370⟩,⟨Z2437,Z6860,Z2437,Z2437⟩,⟨Z3674,(R Z7448 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4026,(R Z7692 u28 28),(R u65 Z31 65)⟩,⟨Z768,(R (R Z5053 u53 53) u63 63),Z768,Z768⟩,⟨(R u65 Z1701 65),(R (R Z5815 u63 63) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z7043 u28 28),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩⟩,⟨⟨Z290,(R Z4486 u100 100),Z290,Z290⟩,⟨Z928,Z5371,Z928,Z928⟩,⟨Z1931,(R u61 Z6619 61),Z1931,Z1931⟩,⟨(R (R Z3261 u125 125) u128 128),Z7140,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4768,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),(R (R Z5536 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z6788,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3506,Z7282,Z3506,Z3506⟩⟩,⟨⟨(R u108 Z576 108),(R Z4888 u63 63),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1421,(R Z5637 u63 63),Z1421,Z1421⟩,⟨(R u108 Z2485 108),Z6893,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3750,(R Z7491 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4227,(R Z7735 u28 28),(R u65 Z63 65)⟩,⟨Z794,(R (R (R Z5231 u29 29) u53 53) u93 93),Z794,Z794⟩,⟨(R Z1760 u100 100),(R (R Z5865 u53 53) u63 63),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2869,Z7063,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z319 71),Z4542,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5414 u53 53) u63 63),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1972 u110 110),Z6726,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3355,Z7179,Z3355,Z3355⟩⟩,⟨⟨Z470,(R Z4798 u63 63),Z470,Z470⟩,⟨Z1210,(R (R (R Z5553 u29 29) u93 93) u107 107),Z1210,Z1210⟩,⟨(R (R Z2187 u110 110) u122 122),Z6810,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3569,Z7347,Z3569,Z3569⟩⟩,⟨⟨(R Z621 u45 45),(R Z4936 u63 63),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1438 84),(R (R Z5684 u45 45) u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6917,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3787,Z7532,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4316 u29 29) u93 93),(R Z7767 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z810,Z5272,Z810,Z810⟩,⟨Z1803,(R u61 Z6103 61),Z1803,Z1803⟩,⟨(R u116 Z2911 116),Z7088,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4624 u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5469 u53 53),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u71 Z2016 71),Z6747,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3415,Z7210,Z3415,Z3415⟩⟩,⟨⟨Z489,Z4832,Z489,Z489⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R Z5571 u29 29) u63 63) u93 93),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6833,Z2334,Z2334⟩,⟨Z3642,Z7406,Z3642,Z3642⟩⟩,⟨⟨Z679,(R (R Z4977 u29 29) u93 93),Z679,Z679⟩,⟨Z1597,(R Z5734 u53 53),Z1597,Z1597⟩,⟨(R u116 Z2646 116),(R Z6961 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3861,(R Z7592 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3982,(R Z7649 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z733 71),(R Z5026 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5782 u63 63),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u118 Z2755 118),Z7017,(R u118 Z2755 118),(R u118 Z2755 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4411 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z888 u20 20),(R (R (R Z5332 u29 29) u45 45) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1908,(R u61 (R Z6455 u28 28) 61),Z1908,Z1908⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z7122,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z387,(R Z4716 u53 53),Z387,Z387⟩,⟨Z1129,(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),Z1129,Z1129⟩,⟨Z2054,Z6772,Z2054,Z2054⟩,⟨Z3472,Z7258,Z3472,Z3472⟩⟩,⟨⟨(R Z544 u107 107),Z4866,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1378,Z5611,Z1378,Z1378⟩,⟨(R Z2449 u107 107),Z6866,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3690,Z7461,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,(R Z4046 u63 63),Z7699,Z35⟩,⟨Z777,Z5198,Z777,Z777⟩,⟨Z1712,(R Z5835 u45 45),Z1712,Z1712⟩,⟨(R Z2848 u53 53),Z7047,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z295,(R (R Z4498 u53 53) u100 100),Z295,Z295⟩,⟨(R Z940 u20 20),Z5379,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6713,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3319,Z7147,Z3319,Z3319⟩⟩,⟨⟨Z443,Z4777,Z443,Z443⟩,⟨(R u71 Z1171 71),(R (R (R Z5541 u29 29) u63 63) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z6794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3522,Z7298,Z3522,Z3522⟩⟩,⟨⟨Z580,(R Z4893 u63 63),Z580,Z580⟩,⟨(R u84 Z1425 84),(R Z5642 u63 63),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6898,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3758,Z7505,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4266 u100 100),(R Z7743 u28 28),(R u65 Z67 65)⟩,⟨Z798,(R Z5247 u100 100),Z798,Z798⟩,⟨(R Z1764 u100 100),(R u61 Z5963 61),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2875,Z7071,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z324 71),Z4563,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1986 7),Z6733,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3373,Z7187,Z3373,Z3373⟩⟩,⟨⟨Z477,(R (R (R Z4817 u29 29) u93 93) u107 107),Z477,Z477⟩,⟨Z1222,(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),Z1222,Z1222⟩,⟨(R (R (R Z2213 u41 41) u44 44) u59 59),Z6815,(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R (R Z2213 u41 41) u44 44) u59 59)⟩,⟨Z3579,(R Z7359 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z632,Z4947,Z632,Z632⟩,⟨Z1553,(R (R (R Z5704 u53 53) u63 63) u100 100),Z1553,Z1553⟩,⟨(R u118 (R u116 Z2598 116) 118),Z6925,(R u118 (R u116 Z2598 116) 118),(R u118 (R u116 Z2598 116) 118)⟩,⟨Z3823,Z7547,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z156,Z4350,Z7782,Z156⟩,⟨(R u1 Z823 1),(R Z5283 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1816 u100 100) u107 107),(R u61 Z6151 61),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u118 Z2920 118),Z7096,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨(R u7 Z340 7),Z4654,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1074 u93 93),(R Z5485 u45 45),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2022 71),Z6751,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3424,Z7222,Z3424,Z3424⟩⟩,⟨⟨Z493,(R Z4837 u63 63),Z493,Z493⟩,⟨Z1322,(R (R Z5575 u29 29) u93 93),Z1322,Z1322⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6840 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3649,Z7417,Z3649,Z3649⟩⟩,⟨⟨(R Z700 u110 110),(R Z4987 u53 53),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1604,Z5740,Z1604,Z1604⟩,⟨Z2659,(R Z6972 u28 28),Z2659,Z2659⟩,⟨Z3866,Z7605,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3996 u29 29) u93 93),Z7667,(R u65 Z23 65)⟩,⟨(R u71 Z742 71),Z5036,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z5788 u63 63),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u118 Z2800 118) 126),Z7028,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩⟩,⟨⟨Z267,(R (R (R Z4420 u29 29) u63 63) u93 93),Z267,Z267⟩,⟨(R u84 Z901 84),(R (R Z5337 u29 29) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1919,(R u61 (R Z6535 u28 28) 61),Z1919,Z1919⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7129 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4738,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5527 u29 29) u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,Z6779,Z2071,Z2071⟩,⟨Z3489,Z7266,Z3489,Z3489⟩⟩,⟨⟨Z548,(R (R Z4875 u63 63) u107 107),Z548,Z548⟩,⟨Z1385,(R Z5619 u107 107),Z1385,Z1385⟩,⟨(R Z2453 u107 107),Z6873,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3708,Z7468,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,Z7709,(R u1 Z39 1)⟩,⟨Z781,(R Z5214 u45 45),Z781,Z781⟩,⟨Z1726,(R Z5839 u53 53),Z1726,Z1726⟩,⟨Z2859,Z7054,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4510 u63 63) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z950 84),(R Z5387 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1954,Z6717,Z1954,Z1954⟩,⟨Z3326,Z7155,Z3326,Z3326⟩⟩,⟨⟨Z453,Z4781,Z453,Z453⟩,⟨Z1182,(R (R Z5545 u29 29) u93 93),Z1182,Z1182⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z6798,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3534,Z7306,Z3534,Z3534⟩⟩,⟨⟨(R u108 Z585 108),(R Z4902 u63 63),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u84 Z1429 84),(R (R Z5649 u53 53) u63 63),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2544 121),Z6905,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3762,Z7517,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4278 u107 107),(R Z7749 u28 28),(R u65 Z71 65)⟩,⟨Z802,(R Z5259 u107 107),Z802,Z802⟩,⟨Z1770,(R u61 (R Z5991 u28 28) 61),Z1770,Z1770⟩,⟨Z2888,Z7075,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z328 71),Z4578,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5427 u29 29) u53 53) u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1993 7),Z6737,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3382,Z7197,Z3382,Z3382⟩⟩,⟨⟨Z481,(R (R Z4821 u29 29) u93 93),Z481,Z481⟩,⟨(R u121 Z1265 121),(R (R (R Z5563 u29 29) u45 45) u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2284 108),Z6821,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3611,Z7371,Z3611,Z3611⟩⟩,⟨⟨(R Z650 u93 93),(R Z4954 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1577 u29 29) u63 63),Z5711,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2613,Z6937,Z2613,Z2613⟩,⟨Z3828,Z7572,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4375 u29 29) u93 93) u100 100),Z7809,(R Z164 u20 20)⟩,⟨(R u65 Z847 65),Z5295,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,(R u61 Z6211 61),Z1825,Z1825⟩,⟨(R u121 Z2957 121),Z7100,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4670 u63 63),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1079,(R Z5503 u53 53),Z1079,Z1079⟩,⟨Z2031,Z6756,Z2031,Z2031⟩,⟨Z3433,(R Z7238 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z503,(R Z4842 u100 100),Z503,Z503⟩,⟨(R Z1338 u122 122),(R (R Z5579 u29 29) u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2401,(R Z6845 u28 28),Z2401,Z2401⟩,⟨Z3656,Z7436,Z3656,Z3656⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4993 u100 100) u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5751 u63 63),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6987,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3895,Z7613,Z3895,Z3895⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3939 u107 107),Z7636,(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z5010,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,(R (R Z5764 u45 45) u53 53),Z1638,Z1638⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6996 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z4392 u29 29) u45 45) u93 93),Z7834,(R u84 Z184 84)⟩,⟨(R u65 Z856 65),Z5310,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R u61 Z6319 61),Z1871,Z1871⟩,⟨(R u121 Z3045 121),Z7107,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4687,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1108,(R (R (R Z5512 u29 29) u93 93) u107 107),Z1108,Z1108⟩,⟨Z2042,Z6763,Z2042,Z2042⟩,⟨Z3445,(R Z7248 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z518,Z4852,Z518,Z518⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5584 u29 29) u93 93),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2430,Z6856,Z2430,Z2430⟩,⟨Z3668,(R Z7445 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4012,(R Z7689 u28 28),(R u65 Z28 65)⟩,⟨(R u71 Z751 71),Z5044,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R (R Z5806 u63 63) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u118 Z2812 118) 126),Z7040,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩⟩,⟨⟨Z284,(R Z4470 u100 100),Z284,Z284⟩,⟨Z910,(R Z5364 u107 107),Z910,Z910⟩,⟨Z1924,(R u61 Z6579 61),Z1924,Z1924⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7136 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4748,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),(R (R Z5532 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2080,Z6785,Z2080,Z2080⟩,⟨Z3501,Z7275,Z3501,Z3501⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4885 u53 53),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1390,Z5633,Z1390,Z1390⟩,⟨(R (R Z2478 u46 46) u64 64),Z6890,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3716,Z7476,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4207 u100 100),Z7724,(R u1 Z44 1)⟩,⟨Z787,(R (R (R Z5227 u29 29) u45 45) u93 93),Z787,Z787⟩,⟨Z1756,(R Z5856 u63 63),Z1756,Z1756⟩,⟨Z2865,Z7059,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z316 7),Z4531,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5405,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1963,Z6723,Z1963,Z1963⟩,⟨Z3351,Z7164,Z3351,Z3351⟩⟩,⟨⟨Z464,Z4793,Z464,Z464⟩,⟨(R Z1205 u20 20),(R (R (R Z5550 u29 29) u63 63) u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2166 108),Z6807,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3564,Z7337,Z3564,Z3564⟩⟩,⟨⟨(R u108 Z591 108),Z4932,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u84 Z1435 84),(R (R Z5668 u53 53) u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2556,Z6911,Z2556,Z2556⟩,⟨Z3782,(R Z7526 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4302,(R Z7758 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z807,Z5266,Z807,Z807⟩,⟨Z1787,(R u61 Z6031 61),Z1787,Z1787⟩,⟨(R u118 Z2907 118),Z7083,(R u118 Z2907 118),(R u118 Z2907 118)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4610 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1044 u29 29),(R Z5444 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2010 71),Z6742,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3390,Z7207,Z3390,Z3390⟩⟩,⟨⟨Z486,Z4827,Z486,Z486⟩,⟨(R Z1282 u93 93),(R (R (R Z5568 u29 29) u53 53) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),Z6830,(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,⟨Z3619,Z7385,Z3619,Z3619⟩⟩,⟨⟨Z657,(R (R Z4973 u29 29) u93 93),Z657,Z657⟩,⟨Z1586,(R (R Z5728 u45 45) u53 53),Z1586,Z1586⟩,⟨(R u116 Z2642 116),(R Z6949 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3858,(R Z7589 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3959 u53 53),(R Z7645 u28 28),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),Z5019,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5778 u63 63),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u118 Z2748 118),Z7004,(R u118 Z2748 118),(R u118 Z2748 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4399 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z882,(R (R (R Z5328 u29 29) u93 93) u100 100),Z882,Z882⟩,⟨Z1899,(R u61 Z6379 61),Z1899,Z1899⟩,⟨(R u121 Z3059 121),Z7119,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4710 u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u118 Z1118 118),(R (R (R Z5520 u29 29) u63 63) u93 93),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z2049,(R Z6769 u28 28),Z2049,Z2049⟩,⟨Z3469,(R Z7252 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z540,Z4862,Z540,Z540⟩,⟨Z1373,Z5598,Z1373,Z1373⟩,⟨Z2441,Z6862,Z2441,Z2441⟩,⟨Z3677,(R Z7450 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4030,(R Z7694 u28 28),(R u65 Z32 65)⟩,⟨Z770,Z5054,Z770,Z770⟩,⟨(R u65 Z1703 65),(R Z5818 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u118 Z2818 118) 126),Z7044,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩⟩,⟨⟨Z291,(R Z4490 u100 100),Z291,Z291⟩,⟨Z932,(R Z5372 u63 63),Z932,Z932⟩,⟨Z1937,(R u61 Z6635 61),Z1937,Z1937⟩,⟨(R Z3263 u125 125),Z7142,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z436,Z4774,Z436,Z436⟩,⟨(R u71 Z1165 71),(R (R (R Z5538 u29 29) u53 53) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z6790,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3517,Z7284,Z3517,Z3517⟩⟩,⟨⟨Z577,Z4889,Z577,Z577⟩,⟨(R u84 Z1422 84),Z5638,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2487 108),Z6894,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3754,Z7494,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4239 u53 53),(R Z7740 u28 28),(R u65 Z64 65)⟩,⟨Z795,(R (R Z5233 u29 29) u93 93),Z795,Z795⟩,⟨(R Z1761 u100 100),(R (R Z5870 u53 53) u63 63),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2872,Z7065,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z320 71),Z4544,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5416 u63 63),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1977,Z6728,Z1977,Z1977⟩,⟨Z3357,Z7181,Z3357,Z3357⟩⟩,⟨⟨Z472,(R Z4812 u63 63),Z472,Z472⟩,⟨(R u84 Z1213 84),(R (R (R Z5554 u29 29) u93 93) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,Z6811,Z2207,Z2207⟩,⟨Z3570,(R Z7355 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R (R Z4938 u29 29) u93 93),(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1439,(R (R (R Z5686 u45 45) u63 63) u100 100),Z1439,Z1439⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6920,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3789,Z7533,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4322 u100 100),Z7770,(R u71 (R u65 Z126 65) 71)⟩,⟨Z811,(R Z5273 u53 53),Z811,Z811⟩,⟨(R (R Z1813 u100 100) u107 107),(R u61 Z6107 61),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2914,Z7089,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4635 u45 45) u53 53),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1070 u93 93),(R Z5481 u45 45),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2018 71),Z6748,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3417,Z7219,Z3417,Z3417⟩⟩,⟨⟨Z490,(R Z4834 u53 53),Z490,Z490⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5572 u29 29) u93 93),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2336,Z6834,Z2336,Z2336⟩,⟨Z3644,(R Z7413 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z680,(R (R (R Z4978 u29 29) u63 63) u93 93),Z680,Z680⟩,⟨Z1598,Z5736,Z1598,Z1598⟩,⟨(R u116 Z2647 116),Z6964,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3862,(R Z7594 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3988,(R Z7651 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z736 71),(R Z5027 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z5783 u53 53),Z1659,Z1659⟩,⟨Z2757,Z7019,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4412 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z891 84),(R (R Z5333 u29 29) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1909,(R u61 Z6471 61),Z1909,Z1909⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z7123,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4722,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5524 u29 29) u45 45) u93 93) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z6773,Z2058,Z2058⟩,⟨Z3473,Z7259,Z3473,Z3473⟩⟩,⟨⟨(R Z545 u107 107),(R Z4867 u63 63),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1379,(R Z5613 u53 53),Z1379,Z1379⟩,⟨(R Z2450 u107 107),Z6868,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3691,Z7463,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4060,Z7705,(R u1 Z36 1)⟩,⟨Z778,Z5202,Z778,Z778⟩,⟨Z1713,(R (R Z5836 u45 45) u63 63),Z1713,Z1713⟩,⟨(R Z2850 u63 63),Z7048,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z296,(R (R Z4499 u53 53) u100 100),Z296,Z296⟩,⟨(R Z942 u20 20),Z5380,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6714,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3321,Z7149,Z3321,Z3321⟩⟩,⟨⟨Z446,Z4778,Z446,Z446⟩,⟨(R u71 Z1172 71),(R (R (R Z5542 u29 29) u93 93) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),Z6795,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3524,Z7300,Z3524,Z3524⟩⟩,⟨⟨(R u108 Z581 108),(R Z4897 u63 63),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1426,Z5644,Z1426,Z1426⟩,⟨(R u121 Z2538 121),Z6902,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3759,Z7506,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4267 u100 100),(R Z7745 u28 28),(R u65 Z68 65)⟩,⟨Z799,(R (R Z5254 u53 53) u100 100),Z799,Z799⟩,⟨Z1766,(R u61 Z5971 61),Z1766,Z1766⟩,⟨Z2876,(R Z7072 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z325 71),Z4566,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1010 84),(R (R (R Z5423 u29 29) u45 45) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1987 7),Z6734,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3375,(R Z7192 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z478,(R (R (R Z4818 u29 29) u45 45) u93 93),Z478,Z478⟩,⟨(R u84 Z1225 84),(R (R (R Z5559 u29 29) u45 45) u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2214 u44 44) u59 59),Z6817,(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,⟨Z3608,Z7364,Z3608,Z3608⟩⟩,⟨⟨(R Z646 u93 93),Z4949,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1558,(R (R Z5706 u63 63) u100 100),Z1558,Z1558⟩,⟨(R u118 (R u116 Z2599 116) 118),Z6926,(R u118 (R u116 Z2599 116) 118),(R u118 (R u116 Z2599 116) 118)⟩,⟨Z3824,Z7549,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z159,Z4358,Z7784,Z159⟩,⟨(R u65 Z840 65),(R (R Z5284 u63 63) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R u61 Z6175 61),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2923 116),(R Z7097 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4659 u53 53),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1075 u93 93),(R (R Z5487 u45 45) u63 63),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2023 71),Z6753,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3425,Z7227,Z3425,Z3425⟩⟩,⟨⟨Z497,(R Z4838 u100 100),Z497,Z497⟩,⟨Z1328,(R (R (R Z5576 u29 29) u63 63) u93 93),Z1328,Z1328⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6841 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3651,Z7418,Z3651,Z3651⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4989,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1605 u93 93),Z5741,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2665,Z6976,Z2665,Z2665⟩,⟨Z3868,Z7607,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3998,Z7668,(R u65 Z24 65)⟩,⟨(R u71 Z745 71),(R Z5038 u53 53),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1680 u41 41) u49 49),(R (R Z5789 u45 45) u107 107),(R (R Z1680 u41 41) u49 49),(R (R Z1680 u41 41) u49 49)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z7030,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩⟩,⟨⟨Z268,(R Z4434 u107 107),Z268,Z268⟩,⟨(R u84 Z902 84),(R (R Z5338 u29 29) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1920,(R u61 (R Z6539 u28 28) 61),Z1920,Z1920⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7130 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4739 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5528 u29 29) u53 53) u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,Z6780,Z2076,Z2076⟩,⟨Z3491,Z7267,Z3491,Z3491⟩⟩,⟨⟨Z551,(R Z4877 u45 45),Z551,Z551⟩,⟨Z1386,(R Z5622 u107 107),Z1386,Z1386⟩,⟨Z2454,Z6875,Z2454,Z2454⟩,⟨Z3710,Z7469,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4086 u107 107),Z7712,(R u1 Z40 1)⟩,⟨Z782,Z5219,Z782,Z782⟩,⟨Z1729,Z5840,Z1729,Z1729⟩,⟨Z2860,Z7055,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z304 7),(R Z4518 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z952 84),(R Z5388 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u118 Z1956 118),Z6718,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3328,Z7157,Z3328,Z3328⟩⟩,⟨⟨Z456,Z4782,Z456,Z456⟩,⟨Z1186,(R (R Z5546 u29 29) u93 93),Z1186,Z1186⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),Z6799,(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3545,(R Z7310 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u108 Z587 108),Z4921,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u84 Z1431 84),(R (R Z5655 u45 45) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2547 121),Z6906,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,(R Z7522 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,Z4286,(R Z7751 u28 28),Z87⟩,⟨Z803,Z5261,Z803,Z803⟩,⟨Z1771,(R u61 Z5999 61),Z1771,Z1771⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7076,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4590 u45 45) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5429 u29 29) u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1995 7),(R Z6738 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3384,Z7201,Z3384,Z3384⟩⟩,⟨⟨Z482,(R (R (R Z4822 u29 29) u53 53) u93 93),Z482,Z482⟩,⟨(R u121 Z1270 121),(R (R (R Z5564 u29 29) u45 45) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2287 108),Z6822,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3613,Z7377,Z3613,Z3613⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4967 u29 29) u93 93) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1578 u63 63),(R Z5713 u53 53),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2632,Z6939,Z2632,Z2632⟩,⟨Z3829,(R Z7578 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4376 u29 29) u93 93) u100 100),Z7818,(R Z165 u20 20)⟩,⟨(R u65 Z849 65),Z5296,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R u61 Z6215 61),Z1831,Z1831⟩,⟨(R u121 Z2961 121),Z7101,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4674,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1082,(R Z5507 u63 63),Z1082,Z1082⟩,⟨Z2035,Z6757,Z2035,Z2035⟩,⟨Z3437,Z7240,Z3437,Z3437⟩⟩,⟨⟨Z509,(R Z4843 u100 100),Z509,Z509⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5580 u29 29) u63 63) u93 93),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2423 u45 45),(R Z6847 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3658,Z7437,Z3658,Z3658⟩⟩,⟨⟨Z705,(R (R Z4994 u45 45) u100 100),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5755 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2697 116),(R Z6992 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3915,Z7615,Z3915,Z3915⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33511 ok33511)
