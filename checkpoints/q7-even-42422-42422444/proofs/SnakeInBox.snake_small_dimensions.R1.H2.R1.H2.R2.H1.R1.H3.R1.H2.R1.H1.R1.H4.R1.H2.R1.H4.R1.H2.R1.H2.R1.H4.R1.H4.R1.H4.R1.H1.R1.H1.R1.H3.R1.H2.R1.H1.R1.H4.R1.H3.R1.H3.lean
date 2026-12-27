import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s31189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 2080595991) (lf 128651921064042) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 8634085135074296856634) (lf 12953559213) (lf 12953559213)) (lf 122610245066907)) (node (node (lf 1187977) (lf 3293529) (lf 1187977) (lf 1187977)) (node (lf 11611185315) (lf 8634085116382599184408) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 1008922872280514644) (lf 13624729795) (lf 13624729795)) (lf 15772475619)) (node (node (lf 3288604689) (lf 774704907143184412) (lf 3288604689) (lf 3288604689)) (node (lf 3288703019) (lf 7527109346167288709164) (lf 3288703019) (lf 3288703019)) (node (lf 8634004080183119200394) (lf 6051225687487578062860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943791)) (node (node (lf 18143619768329) (lf 1116994971498381370) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388627) (lf 8265096207105371308084) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 882806693175001126) (lf 1728595) (lf 1728595)) (lf 2105537))) (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 53328528777233) (lf 7822194189957278826520) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691405495) (lf 954868681635692608) (lf 106115691405495) (lf 106115691405495)) (lf 14832803997)) (node (node (lf 81000834017453136398098442) (lf 3539297) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10847144912193109417990) (lf 9150395794262824747036) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14295802051) (lf 1053959968065929302) (lf 14295802051) (lf 14295802051)) (lf 61029808136231)) (node (node (lf 1812111379) (lf 963864887317676076) (lf 1812111379) (lf 1812111379)) (node (lf 846771849111306380) (lf 954857686519414828) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082829) (lf 855765297221779476) (lf 114912724082829) (lf 114912724082829)) (lf 2023651)) (node (node (lf 85232590831888008332066826) (lf 112159246647372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 9150620987438333214772) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1071971072872398928) (lf 1744981) (lf 1744981)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893777) (lf 7896026202248525037592) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 8265096220299510841420) (lf 35738356162593) (lf 35738356162593)) (lf 15101321423)) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 12416491657) (lf 8265060165114212745244) (lf 12416491657) (lf 12416491657)) (node (lf 15503777987) (lf 1053968764158951526) (lf 15503777987) (lf 15503777987)) (lf 197920146980969)) (node (node (lf 86321931657363) (lf 954862086377865268) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 9150620983040286703660) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 7674755343157132083220) (lf 5302214727) (lf 5302214727)) (lf 2023655)) (node (node (lf 18143888236557) (lf 1035945571099918422) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526455) (lf 8634031089679745056822) (lf 12953526455) (lf 12953526455)) (lf 122609976631495) (lf 3178773))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2886000675) (lf 9150503878454858579992) (lf 2886000675) (lf 2886000675)) (node (lf 141300197630113) (lf 8634112166567665778764) (lf 141300197630113) (lf 141300197630113)) (lf 141302345490641)) (node (node (lf 1695883) (lf 837753102903230488) (lf 1695883) (lf 1695883)) (node (lf 90068884532267569981440010) (lf 8634085118581622439964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829174317131) (lf 6051198665889813790732) (lf 58829174317131) (lf 58829174317131)) (lf 876621)) (node (node (lf 7822122132367603810436) (lf 981884783653765174) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460911) (lf 7527136372163099492404) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 6272613645666841002010) (lf 1712209) (lf 1712209)) (lf 17181671612)) (node (node (lf 121506840682645) (lf 1117012563415990362) (lf 121506840682645) (lf 121506840682645)) (node (lf 1414164371814563866) (lf 7822284280641524072506) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8120868889) (lf 3375389)))) (node (node (node (node (lf 548869) (lf 3244331) (lf 548869) (lf 548869)) (node (lf 6375596055) (lf 136348770959472) (lf 6375596055) (lf 6375596055)) (node (lf 12684992669) (lf 9150620990736868098106) (lf 12684992669) (lf 12684992669)) (lf 999920078253867162)) (node (node (lf 221195) (lf 3440987) (lf 221195) (lf 221195)) (node (lf 1417381) (lf 9150620972045170425880) (lf 1417381) (lf 1417381)) (node (lf 15235375299) (lf 1053958868554301524) (lf 15235375299) (lf 15235375299)) (lf 15772442787)) (node (node (lf 10805715085) (lf 963856091493089308) (lf 10805715085) (lf 10805715085)) (node (lf 3020201997) (lf 8633941012189639344172) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 6272613637970259607564) (lf 1679437) (lf 1679437)) (lf 62129856913489)) (node (node (lf 2214797333) (lf 963875882433953856) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 8265105214304626065460) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 999900283486847014) (lf 6107586627) (lf 6107586627)) (lf 3162371))) (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 774702706307989528) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691372719) (lf 9150548936441364922432) (lf 106115691372719) (lf 106115691372719)) (lf 53332690034767)) (node (node (lf 112710479093893) (lf 3342697) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282355879) (lf 7084387479601361141788) (lf 12282355879) (lf 12282355879)) (node (lf 1613957) (lf 1008926170815397978) (lf 1613957) (lf 1613957)) (lf 127008828350631)) (node (node (lf 14161191059) (lf 1008900883859898412) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 8634040091381441675308) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 828747003763834900) (lf 114912724033677) (lf 114912724033677)) (lf 1859763)) (node (node (lf 120407060603027) (lf 963886877818667092) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 7822257256844736544822) (lf 105015777091751) (lf 105015777091751)) (lf 117112149942421) (lf 3178765))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 123705863905425) (lf 8264979098121896673304) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421881) (lf 8265105227498765598796) (lf 106115691421881) (lf 106115691421881)) (lf 14967070879)) (node (node (lf 385031) (lf 3219847) (lf 385031) (lf 385031)) (node (lf 96768164659336) (lf 9150503880653881835548) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027382981) (lf 5460866824533992112136) (lf 14027382981) (lf 14027382981)) (lf 7181262891)) (node (node (lf 117108525670547) (lf 1008905281906409524) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 6863008549512073887796) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 792721498568917014) (lf 7449731143) (lf 7449731143)) (lf 16577781943)) (node (node (lf 1279039888305635340) (lf 1053959969877868630) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953526453) (lf 8265105215404137693238) (lf 12953526453) (lf 12953526453)) (lf 135254830145746) (lf 3162391))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 15235063971) (lf 8634031073187070640152) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 9150639015030982262860) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 141302345375905)) (node (node (lf 1433759) (lf 954846692946640920) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 1053928082228723740) (lf 129204227498147) (lf 129204227498147)) (node (lf 99739700883462732043010058) (lf 828743704692031500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 630829)) (node (node (lf 7822230220957885309060) (lf 100064887177270) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953460881) (lf 8633941016587685855284) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502292496) (lf 6493992588950267789338) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17248805055)) (node (node (lf 121506572181645) (lf 1053965467436007520) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015911276715) (lf 8265060181606887161914) (lf 105015911276715) (lf 105015911276715)) (lf 1549304248956272664) (lf 3522845)))) (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 14966595743) (lf 8264843990133075312664) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244527) (lf 8633995066380284166208) (lf 35738356244527) (lf 35738356244527)) (lf 15101305051)) (node (node (lf 1269899) (lf 3211615) (lf 1269899) (lf 1269899)) (node (lf 12148121765) (lf 6641602571436743295004) (lf 12148121765) (lf 12148121765)) (node (lf 1459208065340948484) (lf 981902374027870294) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 15168209060)) (node (node (lf 11879456905) (lf 1116978478823964700) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 8265060173910305767468) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996997) (lf 6494019602851450667020) (lf 5167996997) (lf 5167996997)) (lf 7584161841)) (node (node (lf 101715631349909) (lf 1035933474257109003) (lf 101715631349909) (lf 101715631349909)) (node (lf 169328347742228) (lf 8265123228703135580212) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916739) (lf 101166881767472) (lf 14295916739) (lf 14295916739)) (lf 3252619))) (node (node (node (lf 1597587) (lf 3162431) (lf 1597587) (lf 1597587)) (node (lf 106113677910173) (lf 7527082313574408159256) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 8634085138372831739968) (lf 12953575583) (lf 12953575583)) (lf 12913153249393488019486)) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879637157) (lf 837755300114546716) (lf 11879637157) (lf 11879637157)) (node (lf 14295801989) (lf 9150621008329054142554) (lf 14295801989) (lf 14295801989)) (lf 135805189808295)) (node (node (lf 1220629) (lf 94567329038380) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 8634058105779951190060) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989769868) (lf 6272631656766815633428) (lf 990906280989769868) (lf 990906280989769868)) (lf 8121147495)) (node (node (lf 120409073868947) (lf 1035944469373550603) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530086) (lf 8265006136212335362102) (lf 855785096552530086) (lf 855785096552530086)) (lf 990909030104334484) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 8264866511433774596240) (lf 8265006119719660945432) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115691323553) (lf 9150548943038434689100) (lf 106115691323553) (lf 106115691323553)) (lf 1843297)) (node (node (lf 81605370723245044590002182) (lf 126452897726475) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 8634031075386093895708) (lf 1400875) (lf 1400875)) (node (lf 13960265924) (lf 828747002958528520) (lf 13960265924) (lf 13960265924)) (lf 131407411765419)) (node (node (lf 99516071190661) (lf 98963563118599) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446959) (lf 8633895980591412068404) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966989007) (lf 104465953177622) (lf 14966989007) (lf 14966989007)) (lf 17181909238)) (node (node (lf 88521223397517) (lf 1117010364661170262) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 8486484158687564480566) (lf 12953526425) (lf 12953526425)) (lf 6510272597) (lf 3293463))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 12013887651) (lf 8265105198911463276568) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 8634040113371674230868) (lf 4765294659) (lf 4765294659)) (lf 9445746397716005126304)) (node (node (lf 1187857) (lf 1008889888475185176) (lf 1187857) (lf 1187857)) (node (lf 6862972516324592599178) (lf 8264952087519248678956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509478091) (lf 7453151215494289850380) (lf 129206509478091) (lf 129206509478091)) (lf 61030076833839)) (node (node (lf 84023517438318590189256710) (lf 954865384644313146) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 7896125296833490157620) (lf 3959857203) (lf 3959857203)) (node (lf 14027448525) (lf 7010528444612839030810) (lf 14027448525) (lf 14027448525)) (lf 16040845503)) (node (node (lf 8117414157133615939724) (lf 1053968763756265483) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 855787295844155546) (lf 8265096210403906191418) (lf 855787295844155546) (lf 855787295844155546)) (lf 1558297154224275530) (lf 3277089)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 9150287705672744402968) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 8043735284817523802176) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15101305045)) (node (node (lf 42334217805837) (lf 3342687) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540203047) (lf 7822230220953321111580) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295802051) (lf 9150593984532266614870) (lf 14295802051) (lf 14295802051)) (lf 61029942616135)) (node (node (lf 14027202705) (lf 918828891043889196) (lf 14027202705) (lf 14027202705)) (node (lf 103915460010125) (lf 7896161321232462676012) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448781) (lf 720657306387398676) (lf 5436448781) (lf 5436448781)) (lf 974899)) (node (node (lf 101165808427144) (lf 1008918475777507404) (lf 101165808427144) (lf 101165808427144)) (node (lf 828761849185206420) (lf 8634085131775761973300) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430134419) (lf 936857586492899398) (lf 14430134419) (lf 14430134419)) (lf 3449251))) (node (node (node (lf 872488965) (lf 3309887) (lf 872488965) (lf 872488965)) (node (lf 123708011454623) (lf 8264952076524132401176) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819292335) (lf 1053947873438023744) (lf 12819292335) (lf 12819292335)) (lf 15101321435)) (node (node (lf 139275) (lf 3252619) (lf 139275) (lf 139275)) (node (lf 11879637129) (lf 864776897878818844) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504384708614) (lf 8634112177562782056544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1108012517094375590)) (node (node (lf 29139004465157) (lf 864790093561856052) (lf 29139004465157) (lf 29139004465157)) (node (lf 7449600047) (lf 1008900882047959084) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 7010528441314304147476) (lf 5436465227) (lf 5436465227)) (lf 2040055)) (node (node (lf 8043618171440365453450) (lf 1117009264881107028) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1107989974287311014) (lf 7896161326730020814902) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6376054855) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3260743) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671490523280) (lf 7896125281440327368728) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557105825) (lf 9150566957436944203852) (lf 106115557105825) (lf 106115557105825)) (lf 6510223393)) (node (node (lf 1433745) (lf 810731499300257799) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 8486466129995403804700) (lf 58827831894059) (lf 58827831894059)) (node (lf 13960265864) (lf 855785093397463048) (lf 13960265864) (lf 13960265864)) (lf 130857655943338)) (node (node (lf 117108525670533) (lf 918834388602028086) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124826914795126800) (lf 8264979113515059462196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714443) (lf 122058139484182) (lf 16040714443) (lf 16040714443)) (lf 17181909176)) (node (node (lf 103914386186389) (lf 1035947770391609434) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 9150593966940080570422) (lf 1531963) (lf 1531963)) (lf 6510272537) (lf 3244315))) (node (node (node (lf 1188963496369373188) (lf 3490133) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1315075282931302404) (lf 9150548914451132366872) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 13356277955) (lf 981901274516242516) (lf 13356277955) (lf 13356277955)) (lf 1892579)) (node (node (lf 5435957261) (lf 1053925885017407512) (lf 5435957261) (lf 5435957261)) (node (lf 8633913991695749628042) (lf 7527091331768779194412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416439491) (lf 8781316788803793485836) (lf 120410416439491) (lf 120410416439491)) (lf 16040943847)) (node (node (lf 1253401) (lf 1008908580441292858) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 918833287546896436) (lf 12148170915) (lf 12148170915)) (node (lf 14027432081) (lf 828753601907441700) (lf 14027432081) (lf 14027432081)) (lf 140753462083774)) (node (node (lf 2214846491) (lf 126453166243942) (lf 2214846491) (lf 2214846491)) (node (lf 12685107381) (lf 8634040099078023069754) (lf 12685107381) (lf 12685107381)) (lf 122610379350219) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 90117) (lf 90117)) (node (lf 4228112411) (lf 128652189499498) (lf 4228112411) (lf 4228112411)) (node (lf 12953559197) (lf 1008908578629353530) (lf 12953559197) (lf 12953559197)) (lf 122610245001371)) (node (node (lf 1253513) (lf 3342681) (lf 1253513) (lf 1253513)) (node (lf 12148056227) (lf 1008889886931681304) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 9150593983432754987092) (lf 14161600707) (lf 14161600707)) (lf 15504007363)) (node (node (lf 5436088337) (lf 810733704162213916) (lf 5436088337) (lf 5436088337)) (node (lf 24741897609229) (lf 8486340038001930223660) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 6272586616372495335436) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16040911055)) (node (node (lf 2214797335) (lf 918839886160166976) (lf 2214797335) (lf 2214797335)) (node (lf 12550824099) (lf 8634031088580233429044) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 891813892429758502) (lf 5839167571) (lf 5839167571)) (lf 17249018081))) (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 7895981166252251250712) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405487) (lf 9150539929242110165056) (lf 106115691405487) (lf 106115691405487)) (lf 14832738461)) (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120685952352403462) (lf 6863008536317934354460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295867589) (lf 1117010363386036310) (lf 14295867589) (lf 14295867589)) (lf 108203214782563847118798886)) (node (node (lf 1812127763) (lf 963864887586111532) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580074636) (lf 9150539918246993887276) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849541) (lf 6051225691885624573972) (lf 121509793849541) (lf 121509793849541)) (lf 2023635)) (node (node (lf 85232590957989897410068490) (lf 112159515082828) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512784544503578662) (lf 1053941276368257076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933397) (lf 130854232637544) (lf 5704933397) (lf 5704933397)) (lf 3260681))) (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938193) (lf 8633895965198249279512) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926223028272) (lf 8634031101774372962380) (lf 175926223028272) (lf 175926223028272)) (lf 15101321375)) (node (node (lf 253963) (lf 3506553) (lf 253963) (lf 253963)) (node (lf 12416589961) (lf 8486421093999130017820) (lf 12416589961) (lf 12416589961)) (node (lf 14430101703) (lf 9150639029324633423974) (lf 14430101703) (lf 14430101703)) (lf 1925227)) (node (node (lf 99516071190675) (lf 963869285364187188) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 1053936878321745964) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 765696601867108374) (lf 6375989323) (lf 6375989323)) (lf 2023639)) (node (node (lf 15944730714125) (lf 1035945568885194763) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719513) (lf 954863184077553718) (lf 106115288719513) (lf 106115288719513)) (lf 135804653068487) (lf 3195157))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (node (lf 11208532131) (lf 7896161310237346398232) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 1035940071998275660) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 123710025113761)) (node (node (lf 1302663) (lf 864774700667502616) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 1008892085954936860) (lf 102816082665643) (lf 102816082665643)) (node (lf 50032947060803) (lf 6124985642184786214924) (lf 50032947060803) (lf 50032947060803)) (lf 876589)) (node (node (lf 7822230220957885309074) (lf 1008906381149601846) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460909) (lf 7822284277342989189172) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412365) (lf 6493974574551758274586) (lf 53331750412365) (lf 53331750412365)) (lf 17249001695)) (node (node (lf 103914654638221) (lf 1117012563684425818) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414162721943142426) (lf 9150449853951027707962) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 8120967193) (lf 3391773)))) (node (node (node (node (lf 155659) (lf 3309867) (lf 155659) (lf 155659)) (node (lf 6375858207) (lf 6346382606463792283672) (lf 6375858207) (lf 6375858207)) (node (lf 7084401006900703232156) (lf 1053944574903140410) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 999920078253801626)) (node (node (lf 352267) (lf 3490139) (lf 352267) (lf 352267)) (node (lf 1482917) (lf 1053925883205468184) (lf 1482917) (lf 1482917)) (node (lf 1613893) (lf 1117009263874408532) (lf 1613893) (lf 1613893)) (lf 15235326117)) (node (node (lf 11879456909) (lf 1035913683047514123) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 864785693971841068) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 828750301761896460) (lf 44535388921925) (lf 44535388921925)) (lf 62129856913457)) (node (node (lf 1677893641) (lf 963875882702389312) (lf 1677893641) (lf 1677893641)) (node (lf 169328347856932) (lf 8634040095779488186420) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107586579) (lf 101166210678822) (lf 6107586579) (lf 6107586579)) (lf 3187075))) (node (node (node (lf 1335435) (lf 3440955) (lf 1335435) (lf 1335435)) (node (lf 87046201075363972919820304) (lf 9150359763266782461976) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691372703) (lf 8265123235300205346880) (lf 106115691372703) (lf 106115691372703)) (lf 52232909938767)) (node (node (lf 112711552835717) (lf 3162479) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503581351) (lf 7822257242551085383708) (lf 15503581351) (lf 15503581351)) (node (lf 14295867589) (lf 9150593986731289870426) (lf 14295867589) (lf 14295867589)) (lf 135805726941383)) (node (node (lf 12013756563) (lf 1035922479140667403) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 963864885774172204) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301325) (lf 6272613642368306118676) (lf 121510062301325) (lf 121510062301325)) (lf 1728691)) (node (node (lf 120409073885339) (lf 1008922873824018516) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802102669479) (lf 837769593765707830) (lf 135802102669479) (lf 135802102669479)) (lf 120960574963908) (lf 3195149))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454617) (lf 7527136356769936703512) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421857) (lf 8486466156383682871372) (lf 106115691421857) (lf 106115691421857)) (lf 14967038159)) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 101166211170440) (lf 7896161312436369653788) (lf 101166211170440) (lf 101166211170440)) (node (lf 13356277897) (lf 6493920521460625080328) (lf 13356277897) (lf 13356277897)) (lf 61030076604459)) (node (node (lf 117110136283283) (lf 1035926877187244043) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 7084369478396991160372) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 101165807435798) (lf 7449862223) (lf 7449862223)) (lf 16577650871)) (node (node (lf 1279038238836817932) (lf 117656804786262) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288703129) (lf 8634040096878999814198) (lf 106115288703129) (lf 106115288703129)) (lf 135254360342726) (lf 3211543))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 11476983971) (lf 954846691403137048) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933327044768) (lf 1117004865827897420) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1153045214564942032)) (node (node (lf 1695903) (lf 954846693215076376) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 1116978477548830748) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 7010429357724455305228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1957999)) (node (node (lf 30238650343447) (lf 1116992772206690358) (lf 30238650343447) (lf 30238650343447)) (node (lf 864788446912544912) (lf 864790092018352180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396716465226540220432) (lf 6272640667264605274138) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16577847519)) (node (node (lf 6936696433977169445004) (lf 123154362925152) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015911211163) (lf 8633995063081749282874) (lf 105015911211163) (lf 105015911211163)) (lf 1549304248956256280) (lf 3178785)))) (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (node (lf 12819095707) (lf 8486204919017992585240) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244511) (lf 918839884616663104) (lf 35738356244511) (lf 35738356244511)) (lf 14832853205)) (node (node (lf 1400971) (lf 3244383) (lf 1400971) (lf 1400971)) (node (lf 11611185285) (lf 7822194192156302082076) (lf 11611185285) (lf 11611185285)) (node (lf 1459212463387459588) (lf 8486511197877514797142) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 15168209060)) (node (node (lf 14026940553) (lf 810742500255236140) (lf 14026940553) (lf 14026940553)) (node (lf 103915460059277) (lf 8633995055385167888428) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 855785093665898508) (lf 42336231399437) (lf 42336231399437)) (lf 7583965233)) (node (node (lf 87971199090824) (lf 105562176880704) (lf 87971199090824) (lf 87971199090824)) (node (lf 101716973625493) (lf 8634058110177997701172) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 891817192172601406) (lf 14295916691) (lf 14295916691)) (lf 3260675))) (node (node (node (lf 1597603) (lf 3211583) (lf 1597603) (lf 1597603)) (node (lf 123705863954589) (lf 7822230218754297856024) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325111) (lf 1008911877164236864) (lf 12819325111) (lf 12819325111)) (lf 12913148743045081579550)) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416508069) (lf 7822284264148849655836) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 1053962167089184858) (lf 1630279) (lf 1630279)) (lf 1108016365720846534)) (node (node (lf 29139004497941) (lf 1116987274648551468) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 981879284283686956) (lf 7449468971) (lf 7449468971)) (node (lf 990904631520952460) (lf 6272640663966070390804) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121147479)) (node (node (lf 6862900449933387776138) (lf 1053958870097805396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 120960574849172) (lf 3326221))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624773784) (lf 864774698855563288) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 8486484170782192386124) (lf 141300197744801) (lf 141300197744801)) (lf 6510338129)) (node (node (lf 1187979) (lf 702645114081869848) (lf 1187979) (lf 1187979)) (node (lf 32438747504683) (lf 954848890426392604) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362498449544) (lf 6493974564656153624584) (lf 114362498449544) (lf 114362498449544)) (lf 129207851638955)) (node (node (lf 117108257235077) (lf 98965375549492) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446957) (lf 819754095744565300) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 107764488110102) (lf 16040730831) (lf 16040730831)) (lf 140754200477880)) (node (node (lf 103914654638235) (lf 1008926172627337306) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711688377) (lf 8634058111277509328950) (lf 16711688377) (lf 16711688377)) (lf 8120885333) (lf 3326231))) (node (node (node (lf 9739988966106397196292) (lf 3375445) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235113123) (lf 8486466127796380549144) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 963886876006727764) (lf 5033730115) (lf 5033730115)) (lf 1153045214564843680)) (node (node (lf 1140957193) (lf 1008889888743620632) (lf 1140957193) (lf 1140957193)) (node (lf 8633859947400709554314) (lf 8486313016404165951532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410282221763) (lf 7674512144379207122956) (lf 120410282221763) (lf 120410282221763)) (lf 13503521126143666995246)) (node (node (lf 84023517546404981246148614) (lf 954865384912748602) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 8043699249423435006004) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 909828290133966874) (lf 123709085573325) (lf 123709085573325)) (lf 140753999085790)) (node (node (lf 8117414155484147122316) (lf 1053968765970890854) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 846779546229620890) (lf 8634031091878768312378) (lf 846779546229620890) (lf 846779546229620890)) (lf 1558297154224275482) (lf 3326241)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 35736342732825) (lf 6641602569237720039448) (lf 35736342732825) (lf 35736342732825)) (node (lf 11732417495893935505438) (lf 8265096213702441074752) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 15101305037)) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10846928735012479320070) (lf 8264952078723155656732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1614019) (lf 8634112172065223917654) (lf 1614019) (lf 1614019)) (lf 61029942616103)) (node (node (lf 7674638256168252833928) (lf 918828891312324652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846773498580123812) (lf 8265096202707324796972) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5167947789) (lf 765693303332192276) (lf 5167947789) (lf 5167947789)) (lf 811059)) (node (node (lf 1269787) (lf 1035940071326973963) (lf 1269787) (lf 1269787)) (node (lf 846776247694688404) (lf 1008905280094470196) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14698569923) (lf 999907981276201030) (lf 14698569923) (lf 14698569923)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 88521223381137) (lf 810731503327019032) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819292319) (lf 9150639008433912496192) (lf 12819292319) (lf 12819292319)) (lf 123710025195679)) (node (node (lf 139271) (lf 3375481) (lf 139271) (lf 139271)) (node (lf 12416508041) (lf 9150449837458353291292) (lf 12416508041) (lf 12416508041)) (node (lf 12027736550504854511622) (lf 9150621011627589025888) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1108016365720617126)) (node (node (lf 46732801187861) (lf 864790093830291508) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 9150593961442522431532) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 7010555462912068419604) (lf 5436465223) (lf 5436465223)) (lf 16712130791)) (node (node (lf 8043618172539877081226) (lf 1117009265149542484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1107989974220161190) (lf 8043735279319965663286) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6376054807) (lf 3260687))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 1335331) (lf 8265060162915189489688) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 8634085144969901506636) (lf 106115288670369) (lf 106115288670369)) (lf 1585320401457250336)) (node (node (lf 1695889) (lf 810731499300257803) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 8634040082585348653084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13960249480) (lf 666609712141336588) (lf 13960249480) (lf 13960249480)) (lf 129207784521898)) (node (node (lf 117110136348821) (lf 954863182198259719) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124835161333678096) (lf 8633913994989921583156) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972615) (lf 12348882966) (lf 14966972615) (lf 14966972615)) (lf 2105565)) (node (node (lf 121506572230805) (lf 1053962168632688730) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638576050203) (lf 1035927977370370102) (lf 34638576050203) (lf 34638576050203)) (lf 8120885273) (lf 3277083))) (node (node (node (lf 1188963496839159814) (lf 3178841) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1315079680977813508) (lf 8265123213309972791320) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13624713411) (lf 9150566961834990714964) (lf 13624713411) (lf 13624713411)) (lf 1925347)) (node (node (lf 2214731785) (lf 83571944325144) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 8043600165833586163756) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 693631310174011404) (lf 129207314800843) (lf 129207314800843)) (lf 131407411994831)) (node (node (lf 18143619768341) (lf 1035930175722176523) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170899) (lf 9150503893848021368884) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 828755801064947750) (lf 123709085556881) (lf 123709085556881)) (lf 135255903944894)) (node (node (lf 2214846487) (lf 1117019160485757030) (lf 2214846487) (lf 2214846487)) (node (lf 12685107373) (lf 963872582355566650) (lf 12685107373) (lf 12685107373)) (lf 122610379350171) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 6375596059) (lf 1117021359777448042) (lf 6375596059) (lf 6375596059)) (node (lf 12685058221) (lf 9150593969139103825978) (lf 12685058221) (lf 12685058221)) (lf 120410684874907)) (node (node (lf 1138699) (lf 3359067) (lf 1138699) (lf 1138699)) (node (lf 12148121765) (lf 9150593950447406153752) (lf 12148121765) (lf 12148121765)) (node (lf 15235342531) (lf 8634112170965712289876) (lf 15235342531) (lf 15235342531)) (lf 15504007331)) (node (node (lf 5436219409) (lf 954848892238331932) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 8633913990591875072044) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058123378647646346) (lf 828747003226963980) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040911023)) (node (node (lf 1677910025) (lf 954868683179196480) (lf 1677910025) (lf 1677910025)) (node (lf 12550824083) (lf 954862084565925940) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 909828290939273254) (lf 6107603027) (lf 6107603027)) (lf 17249018049))) (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 8264916047727113371672) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691405471) (lf 8265105220901695832128) (lf 106115691405471) (lf 106115691405471)) (lf 8265136760400524181660)) (node (node (lf 112710479126669) (lf 3228009) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282290339) (lf 7822239228152575868956) (lf 12282290339) (lf 12282290339)) (node (lf 1679557) (lf 8486511200076538052698) (lf 1679557) (lf 1679557)) (lf 131407143526599)) (node (node (lf 10403094675) (lf 981879286095626284) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 8265105209906579554348) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 6272586620770541846548) (lf 112713566560397) (lf 112713566560397)) (lf 2023603)) (node (node (lf 120407194837147) (lf 1117004866834595916) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437512784544503578646) (lf 9150639001836842729524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 5704818709) (lf 3293449))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454621) (lf 819738702581776408) (lf 123708011454621) (lf 123708011454621)) (node (lf 175926223028256) (lf 954875278705459276) (lf 175926223028256) (lf 175926223028256)) (lf 14967070935)) (node (node (lf 385035) (lf 3539321) (lf 385035) (lf 385035)) (node (lf 828759099600830600) (lf 8633995046589074866204) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15503909063) (lf 1117019159479058534) (lf 15503909063) (lf 15503909063)) (lf 7181459531)) (node (node (lf 117108257235091) (lf 981883684142137396) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 9150638997438796218412) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 101165404733462) (lf 7449731147) (lf 7449731147)) (lf 2023607)) (node (node (lf 18143888187405) (lf 1035945571368353878) (lf 18143888187405) (lf 18143888187405)) (node (lf 136902151184567) (lf 9150539923744552026166) (lf 136902151184567) (lf 136902151184567)) (lf 1108007568553951430) (lf 3227925))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 11476967587) (lf 8265096191712208519192) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 9150621000632472748108) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 141302345490593)) (node (node (lf 1433735) (lf 918817895927611416) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 1035913683719208988) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829979623499) (lf 6272559594774731063308) (lf 58829979623499) (lf 58829979623499)) (lf 925773)) (node (node (lf 7822230218758660702340) (lf 1035927978913873974) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 7896071253637961613364) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192783) (lf 828750302701420570) (lf 62128917192783) (lf 62128917192783)) (lf 17248936159)) (node (node (lf 121506840682637) (lf 1035951068658057312) (lf 121506840682637) (lf 121506840682637)) (node (lf 105016045559979) (lf 7822338323837052616762) (lf 105016045559979) (lf 105016045559979)) (lf 1549291054145634328) (lf 3440925)))) (node (node (node (node (lf 286731) (lf 3178801) (lf 286731) (lf 286731)) (node (lf 10805829787) (lf 6862891440528599253016) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 9150639005135377612858) (lf 1564735) (lf 1564735)) (lf 990912328639266970)) (node (node (lf 614411) (lf 3539291) (lf 614411) (lf 614411)) (node (lf 1351813) (lf 9150638986443679940632) (lf 1351813) (lf 1351813)) (node (lf 1459212463857246274) (lf 8486484176279750525014) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 1851588)) (node (node (lf 14026940557) (lf 1053928084040663068) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448843) (lf 7010483400919983849484) (lf 5436448843) (lf 5436448843)) (lf 62129856716849)) (node (node (lf 2214797321) (lf 1008911876090232839) (lf 2214797321) (lf 2214797321)) (node (lf 169328347856916) (lf 963869283820683316) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430150867) (lf 1071957877524906022) (lf 14430150867) (lf 14430150867)) (lf 3195139))) (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 87046201075363972919787536) (lf 6862999526919656341528) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953575607) (lf 9150566950839874437184) (lf 12953575607) (lf 12953575607)) (lf 105784551419033653416149022)) (node (node (lf 112711552966797) (lf 3244399) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503646887) (lf 8264979100320919928860) (lf 15503646887) (lf 15503646887)) (node (lf 117111747289221) (lf 8634112174264247173210) (lf 117111747289221) (lf 117111747289221)) (lf 135805726941351)) (node (node (lf 14161240211) (lf 1035922481624170540) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 9150548925446248644652) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989769924) (lf 828750302298767380) (lf 990906280989769924) (lf 990906280989769924)) (lf 135255098540210)) (node (node (lf 120407194820755) (lf 1008922874092453972) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841255) (lf 9150422830154240180278) (lf 105015642841255) (lf 105015642841255)) (lf 120960574963860) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454609) (lf 7822284261949826400280) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389105) (lf 8634040108973627719756) (lf 106115691389105) (lf 106115691389105)) (lf 14967038111)) (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 101166882275464) (lf 8043735265026314502172) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027382921) (lf 828743704423596040) (lf 14027382921) (lf 14027382921)) (lf 131407411962059)) (node (node (lf 99516339658901) (lf 1053941277911760948) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 7822239241346715402292) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 891800691847462934) (lf 14027448523) (lf 14027448523)) (lf 2039929)) (node (node (lf 1279039888305586188) (lf 117657073221718) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12416622745) (lf 963870383332311094) (lf 12416622745) (lf 12416622745)) (lf 135254830145734) (lf 3227927))) (node (node (node (lf 1368199) (lf 3260753) (lf 1368199) (lf 1368199)) (node (lf 12013854883) (lf 9150539907251877609496) (lf 12013854883) (lf 12013854883)) (node (lf 9445602263833815416992) (lf 8265105231896812109908) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1013431976714698912)) (node (node (lf 1695919) (lf 963853892201398296) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 7527082324569524437036) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385788735498) (lf 7231790286609372577804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856929871)) (node (node (lf 47832447000599) (lf 1116992772475125814) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 9150449850652492824628) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078771728) (lf 828753601236353050) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16577847487)) (node (node (lf 8117288054694580748428) (lf 1117015861950873696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855787295844221098) (lf 918836586081779770) (lf 855787295844221098) (lf 855787295844221098)) (lf 1794139) (lf 3211553)))) (node (node (node (node (lf 548899) (lf 3326257) (lf 548899) (lf 548899)) (node (lf 14966579355) (lf 8633778871607937433624) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211759) (lf 9150503900445091135552) (lf 35738356211759) (lf 35738356211759)) (lf 14832853197)) (node (node (lf 1663115) (lf 3277151) (lf 1663115) (lf 1663115)) (node (lf 12148056197) (lf 8486276978811053899804) (lf 12148056197) (lf 12148056197)) (node (lf 1459212463857246212) (lf 8634085150467459645526) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1605796)) (node (node (lf 11879587985) (lf 819749699509993516) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 918828889500385324) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 101164465848332) (lf 5167996941) (lf 5167996941)) (lf 62129454063665)) (node (node (lf 101165808427156) (lf 1116998269764829248) (lf 101165808427156) (lf 101165808427156)) (node (lf 846777897163571364) (lf 981883682330198068) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698602707) (lf 936853188446388286) (lf 14698602707) (lf 14698602707)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3244351) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 7896017195049270280216) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 9150593972437638709312) (lf 12819325103) (lf 12819325103)) (lf 123710025195735)) (node (node (lf 7527046286980976582794) (lf 3359091) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11208532105) (lf 8265006121918684200988) (lf 11208532105) (lf 11208532105)) (node (lf 12027664488512300269574) (lf 9150639022727563657306) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1108016365720846502)) (node (node (lf 46731190542357) (lf 1116987274916986924) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 9150566939844758159404) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989720716) (lf 828753600833699860) (lf 990906280989720716) (lf 990906280989720716)) (lf 8121147447)) (node (node (lf 8043492070650799079562) (lf 1053958870366240852) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107989974287311026) (lf 8633995060882726027318) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 1761367) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (node (lf 8265006124671624773776) (lf 9150449835259330035736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557171377) (lf 8634058123372137234508) (lf 106115557171377) (lf 106115557171377)) (lf 6510338081)) (node (node (lf 1187975) (lf 774702707851493400) (lf 1187975) (lf 1187975)) (node (lf 32438613270563) (lf 9150539909450900865052) (lf 32438613270563) (lf 32438613270563)) (node (lf 114362498449544) (lf 828750301493461000) (lf 114362498449544) (lf 114362498449544)) (lf 130857656139978)) (node (node (lf 117110136316053) (lf 1116991672695062580) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672337) (lf 7084387492795500675124) (lf 62125695672337) (lf 62125695672337)) (node (lf 13893198023) (lf 108863999754262) (lf 13893198023) (lf 13893198023)) (lf 140754200477880)) (node (node (lf 121506840682651) (lf 1035947770123173978) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 981884781841825846) (lf 16711622809) (lf 16711622809)) (lf 5839167513) (lf 3162395))) (node (node (node (lf 9739988966106397196292) (lf 3391829) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8338730055520019054755) (lf 8634040080386325397528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 9150548947436481200212) (lf 5033746499) (lf 5033746499)) (lf 1153045214430625952)) (node (node (lf 2214731789) (lf 1035911484024225803) (lf 2214731789) (lf 2214731789)) (node (lf 8633913991695816810634) (lf 8633886968994110799916) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206375243971) (lf 8191020978444014092300) (lf 129206375243971) (lf 129206375243971)) (lf 110620845065368920025317422)) (node (node (lf 84023517546408279848181766) (lf 963872583899070522) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 8265060178308352278580) (lf 12282405043) (lf 12282405043)) (node (lf 15101206735) (lf 936849887898239002) (lf 15101206735) (lf 15101206735)) (lf 140753999085758)) (node (node (lf 8117414157133615890572) (lf 126452897808486) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 855786745484361882) (lf 954865383100809274) (lf 855786745484361882) (lf 855786745484361882)) (lf 1558297154224209946) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 7084324427007554584600) (lf 53328528777241) (lf 53328528777241)) (node (lf 11732417495893667069982) (lf 8486457142587358347328) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15101304989)) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144907794593103878) (lf 8633886960198017777692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289283) (lf 1035945569556414550) (lf 117111747289283) (lf 117111747289283)) (lf 57731273252903)) (node (node (lf 1204243) (lf 954857688062918700) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 8486457131592242069548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 792714901499068436) (lf 114912724082885) (lf 114912724082885)) (lf 679987)) (node (node (lf 50031738724379) (lf 1035940073810214988) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163456660) (lf 9150593965840568942644) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14698569875) (lf 108864000032838) (lf 14698569875) (lf 14698569875)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 106113677893785) (lf 9150395792063801491480) (lf 106113677893785) (lf 106113677893785)) (node (lf 7084410014100092207262) (lf 1116998268758130752) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15101321431)) (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (node (lf 12416589989) (lf 7822338307344378200092) (lf 12416589989) (lf 12416589989)) (node (lf 98531217821735768159698950) (lf 1053965465624068192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66528037642343)) (node (node (lf 83417800140907063963435012) (lf 918833289358835764) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 8634112148975479734316) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 7305703368091958116372) (lf 6376005711) (lf 6376005711)) (lf 16712130775)) (node (node (lf 1286173) (lf 1008923973335646294) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 8265096208204882935862) (lf 106115288719541) (lf 106115288719541)) (lf 5839052823) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 2617548835) (lf 8633995044390051610648) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 1008918474234003532) (lf 141300197695665) (lf 141300197695665)) (lf 123710025212113)) (node (node (lf 1302667) (lf 810731505138958360) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 963856089681149980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (lf 1071985919098699946)) (node (node (lf 117110136283269) (lf 954863185621057590) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124835161333661712) (lf 837768494254080052) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040714439) (lf 891817184522125334) (lf 16040714439) (lf 16040714439)) (lf 2105533)) (node (node (lf 88521223348365) (lf 1053962168901124186) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629418) (lf 9150620988537844842550) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 8120967253) (lf 3293467))) (node (node (node (lf 10268844169) (lf 3227993) (lf 10268844169) (lf 10268844169)) (node (lf 11611185315) (lf 981868289167409176) (lf 11611185315) (lf 11611185315)) (node (lf 14161584323) (lf 8486511196778003169364) (lf 14161584323) (lf 14161584323)) (lf 1859779)) (node (node (lf 3288473609) (lf 1116976279532273688) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 8633895976193365557292) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 101164465176588) (lf 129207314768067) (lf 129207314768067)) (lf 131407411994799)) (node (node (lf 13745439023113) (lf 102263910432826) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550856883) (lf 7896161325630509187124) (lf 12550856883) (lf 12550856883)) (node (lf 15101206673) (lf 828759099599880230) (lf 15101206673) (lf 15101206673)) (lf 2105593)) (node (node (lf 4228128799) (lf 1117019159478976523) (lf 4228128799) (lf 4228128799)) (node (lf 12685107357) (lf 981886980865081402) (lf 12685107357) (lf 12685107357)) (lf 121510733373595) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 286725) (lf 286725)) (node (lf 4228112407) (lf 136348502524016) (lf 4228112407) (lf 4228112407)) (node (lf 12685058205) (lf 1035930176393625658) (lf 12685058205) (lf 12685058205)) (lf 999920078253867210)) (node (node (lf 106507) (lf 3391835) (lf 106507) (lf 106507)) (node (lf 11611185285) (lf 8634112137980363456536) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 9150621005030519259220) (lf 14161633475) (lf 14161633475)) (lf 15772442819)) (node (node (lf 9731940489) (lf 963856091224653852) (lf 9731940489) (lf 9731940489)) (node (lf 3288703013) (lf 837764096207568940) (lf 3288703013) (lf 3288703013)) (node (lf 8634058124478159274122) (lf 7453178237092054122508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1076488969238724782)) (node (node (lf 18143619751945) (lf 954868683447631936) (lf 18143619751945) (lf 18143619751945)) (node (lf 6863008549520194945170) (lf 9150539922645040398388) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 936849888703545382) (lf 6107619411) (lf 6107619411)) (lf 17248821441))) (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 8633850929201975492632) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953575611) (lf 8634040102376557953088) (lf 12953575611) (lf 12953575611)) (lf 1826911)) (node (node (lf 112711552868493) (lf 3309929) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503515811) (lf 8264961085922410414108) (lf 15503515811) (lf 15503515811)) (node (lf 1745093) (lf 8634085152666482901082) (lf 1745093) (lf 1745093)) (lf 131407143526567)) (node (node (lf 12013707411) (lf 1008900883591462956) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 8486466138791496826924) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849485) (lf 6493947549655459119124) (lf 121509793849485) (lf 121509793849485)) (lf 1859795)) (node (node (lf 102814874558611) (lf 963886877550231636) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107957927) (lf 1116991671688364084) (lf 101717107957927) (lf 101717107957927)) (lf 1531270608053633044) (lf 3326217))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 106113677861009) (lf 7822257240352062128152) (lf 106113677861009) (lf 106113677861009)) (node (lf 175926222913568) (lf 9150539935839179931724) (lf 175926222913568) (lf 175926222913568)) (lf 122610245099679)) (node (node (lf 647179) (lf 3187075) (lf 647179) (lf 647179)) (node (lf 101166882275492) (lf 918820093407363100) (lf 101166882275492) (lf 101166882275492)) (node (lf 8486466157489704943750) (lf 1117021358502314090) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7181459499)) (node (node (lf 99516339626131) (lf 1008905281637974068) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 1116987273641852972) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 765699900402040854) (lf 6375989319) (lf 6375989319)) (lf 16577781975)) (node (node (lf 1279039888305635348) (lf 1053959969609433174) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12416639129) (lf 8043744286519220420662) (lf 12416639129) (lf 12416639129)) (lf 122060220809414) (lf 3326229))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 12013838499) (lf 8486457120597125791768) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545760) (lf 1053954470507790412) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 123709890896033)) (node (node (lf 1695879) (lf 918817896196046872) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 9150620974244193681436) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979639883) (lf 6493920523659648335884) (lf 58829979639883) (lf 58829979639883)) (lf 925741)) (node (node (lf 7822230220957683957892) (lf 100064618741814) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766673) (lf 8265006135112823734324) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 6272631660065350516762) (lf 62128917192781) (lf 62128917192781)) (lf 17248936127)) (node (node (lf 103914386137229) (lf 1035951066443415563) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559963) (lf 7896125300132025040954) (lf 105016045559963) (lf 105016045559963)) (lf 1549304248285167640) (lf 3490077)))) (node (node (node (node (lf 548875) (lf 3211569) (lf 548875) (lf 548875)) (node (lf 12819112095) (lf 7822122132363240767512) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 7822338327135587500096) (lf 35738356244535) (lf 35738356244535)) (lf 999919527894007962)) (node (node (lf 1155211) (lf 3162463) (lf 1155211) (lf 1155211)) (node (lf 99517413499013) (lf 1116976278525575192) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953868503918561476612) (lf 8634058128869695373398) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1851556)) (node (node (lf 10805715081) (lf 1116978478555529244) (lf 10805715081) (lf 10805715081)) (node (lf 103915460059301) (lf 7822338316140471222316) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 828753600296828940) (lf 44535388921869) (lf 44535388921869)) (lf 7584161873)) (node (node (lf 88520954912905) (lf 1008911878976176192) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387137825643986964) (lf 9150548929844295155764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698586323) (lf 101166479114282) (lf 14698586323) (lf 14698586323)) (lf 3227907))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 88521357631641) (lf 7084360455804573614104) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 8486511185782886891584) (lf 12953575599) (lf 12953575599)) (lf 12913153249393756454942)) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8486322024707295297670) (lf 8633913981795782049820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931077) (lf 1035947768579670106) (lf 13758931077) (lf 13758931077)) (lf 131407143297191)) (node (node (lf 945853788618653843) (lf 1053936880133685292) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 3154468903) (lf 8486484153190006341676) (lf 3154468903) (lf 3154468903)) (node (lf 936861435992506508) (lf 7010483405318030360596) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023543)) (node (node (lf 120409073901723) (lf 1035944471588290644) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322663) (lf 7822284278442500816950) (lf 135802505322663) (lf 135802505322663)) (lf 117112082825364) (lf 3260685))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 7084274890716363292816) (lf 7896071238244798824472) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691389089) (lf 963882477960216652) (lf 106115691389089) (lf 106115691389089)) (lf 8265145767599913156766)) (node (node (lf 647215) (lf 85771235328007) (lf 647215) (lf 647215)) (node (lf 101166882259080) (lf 8265096193911231774748) (lf 101166882259080) (lf 101166882259080)) (node (lf 14027366537) (lf 101164196741128) (lf 14027366537) (lf 14027366537)) (lf 131407411962027)) (node (node (lf 117108525703317) (lf 1053941278180196404) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 8264961099116549947444) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 101166210138134) (lf 14027448519) (lf 14027448519)) (lf 206716307161192)) (node (node (lf 88521223397525) (lf 1117010364392734806) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622837) (lf 8265123229802647207990) (lf 16711622837) (lf 16711622837)) (lf 1108007568553951430) (lf 3277079))) (node (node (node (lf 1630343) (lf 3293521) (lf 1630343) (lf 1630343)) (node (lf 15235080355) (lf 8043744270026546003992) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 8486466160781729382484) (lf 1597507) (lf 1597507)) (lf 1153045214564941984)) (node (node (lf 7600842271574581133446) (lf 981868290979348504) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129205167055019) (lf 7822230229749414133804) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 7305577262904345001996) (lf 120410416455883) (lf 120410416455883)) (lf 62129856897071)) (node (node (lf 84022336846697872777953286) (lf 864793392365174842) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 7822338320538517733428) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078755344) (lf 6494019610548032061466) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16577716415)) (node (node (lf 8117414157133615939732) (lf 1117015862219309152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855787295844221082) (lf 9150503897146556252218) (lf 855787295844221082) (lf 855787295844221082)) (lf 52232909840411) (lf 3244321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 702645112269930520) (lf 14966841503) (lf 14966841503)) (node (lf 34638576148527) (lf 7896161332227578953792) (lf 34638576148527) (lf 34638576148527)) (lf 14832853149)) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 8633850931400998748188) (lf 1368103) (lf 1368103)) (node (lf 13758931139) (lf 1008923971792142422) (lf 13758931139) (lf 13758931139)) (lf 1892455)) (node (node (lf 14027071633) (lf 837764098019508268) (lf 14027071633) (lf 14027071633)) (node (lf 103915728511117) (lf 9150503889449974857772) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 693635708220522516) (lf 44535388872717) (lf 44535388872717)) (lf 974931)) (node (node (lf 101165338624136) (lf 963882479503720524) (lf 101165338624136) (lf 101165338624136)) (node (lf 846777897163571348) (lf 9150566944242804670516) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430134467) (lf 999903583229689918) (lf 14430134467) (lf 14430134467)) (lf 3326211))) (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 123705863954585) (lf 8043591147639215128600) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 9150620994035402981440) (lf 12819325087) (lf 12819325087)) (lf 123710025195727)) (node (node (lf 7527046286980775231620) (lf 3391859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416589991) (lf 8633941003393546321948) (lf 12416589991) (lf 12416589991)) (node (lf 12027736546106338197510) (lf 1117012562409291866) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1071983720075411622)) (node (node (lf 46732801155093) (lf 819754097556504628) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 8634085127377715462188) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 6494019607249497178132) (lf 1695823) (lf 1695823)) (lf 7986667575)) (node (node (lf 8043618172539944263818) (lf 116557293158484) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1107986675685277862) (lf 918834387058524214) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 5839151175) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624741008) (lf 7822338305145354944536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557171361) (lf 981896876469731404) (lf 106115557171361) (lf 106115557171361)) (lf 53332689952801)) (node (node (lf 1302673) (lf 774702708119928856) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 8265105201110486532124) (lf 58827831877675) (lf 58827831877675)) (node (lf 13289160840) (lf 828753600028393480) (lf 13289160840) (lf 13289160840)) (lf 130857656139946)) (node (node (lf 99516339626117) (lf 1116991672963498036) (lf 99516339626117) (lf 99516339626117)) (node (lf 11215908654132681342992) (lf 7822257255745224917044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 114361557975062) (lf 14966972619) (lf 14966972619)) (lf 16712122552)) (node (node (lf 86322065875085) (lf 1035947767908483083) (lf 86322065875085) (lf 86322065875085)) (node (lf 9150449853405433594008) (lf 8634085132875273601078) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 8120967255) (lf 3195163))) (node (node (node (lf 1188959098322862084) (lf 3424597) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351717) (lf 963853890657894424) (lf 1351717) (lf 1351717)) (node (lf 6644359235) (lf 8265123246295321624660) (lf 6644359235) (lf 6644359235)) (lf 7181492323)) (node (node (lf 3288473613) (lf 1053925884748972056) (lf 3288473613) (lf 3288473613)) (node (lf 8633913990596238000266) (lf 810742498443296812) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314784459) (lf 666609717644263436) (lf 129207314784459) (lf 129207314784459)) (lf 13503521126143398363182)) (node (node (lf 84023517546408279781031942) (lf 963872584167505978) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 8633995059783214399540) (lf 12550840499) (lf 12550840499)) (node (lf 15101206733) (lf 828753601639006240) (lf 15101206733) (lf 15101206733)) (lf 140753998954686)) (node (node (lf 1302559) (lf 126451354222603) (lf 1302559) (lf 1302559)) (node (lf 12953559227) (lf 9150539925943575281722) (lf 12953559227) (lf 12953559227)) (lf 1558295504352788506) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 35736342732817) (lf 7527046284777389129752) (lf 35736342732817) (lf 35736342732817)) (node (lf 11732412989545260630046) (lf 8634031095177303195712) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 14832804045)) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144912192639614982) (lf 810733702350274588) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758931139) (lf 9150621006130030886998) (lf 13758931139) (lf 13758931139)) (lf 56631493189671)) (node (node (lf 1543675923) (lf 954857688331354156) (lf 1543675923) (lf 1543675923)) (node (lf 846773498580123788) (lf 8634031084182186917932) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510062301387) (lf 101165002047508) (lf 121510062301387) (lf 121510062301387)) (lf 1666396739890462770)) (node (node (lf 85231410240267290920763402) (lf 1053954472319729740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 8634112153373526245428) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 1071965575314260038) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938201) (lf 7527091320773662916632) (lf 123705863938201) (lf 123705863938201)) (node (lf 1581121) (lf 7896161338824648720460) (lf 1581121) (lf 1581121)) (lf 123710025162911)) (node (node (lf 385041) (lf 3424633) (lf 385041) (lf 385041)) (node (lf 11879620745) (lf 7896125283639350624284) (lf 11879620745) (lf 11879620745)) (node (lf 14430036163) (lf 1117015860944175200) (lf 14430036163) (lf 14430036163)) (lf 197919610052710)) (node (node (lf 83418980732527781374738436) (lf 954862086109429812) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 1035922479812231212) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 101165002719252) (lf 7449747535) (lf 7449747535)) (lf 16712130743)) (node (node (lf 18143888236565) (lf 1008923973604081750) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639157) (lf 8486457137089800208438) (lf 12416639157) (lf 12416639157)) (lf 52232641372183) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 2885984291) (lf 918817894384107544) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695649) (lf 9150593979034708475980) (lf 141300197695649) (lf 141300197695649)) (lf 123710025212065)) (node (node (lf 1433739) (lf 819738704393715736) (lf 1433739) (lf 1433739)) (node (lf 90068884532267570048622602) (lf 8265123215508996046876) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 50033081294923) (lf 5903624713299868942348) (lf 50033081294923) (lf 50033081294923)) (lf 925803)) (node (node (lf 6641530511650192507012) (lf 963870384875814966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 9150422829054728552500) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 6051252716781923729434) (lf 16040845519) (lf 16040845519)) (lf 1810621)) (node (node (lf 103914654638229) (lf 119856096477274) (lf 103914654638229) (lf 103914654638229)) (node (lf 1414164371814629402) (lf 1053942375879884854) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 6510256153) (lf 3326235))) (node (node (node (lf 10268844169) (lf 3277145) (lf 10268844169) (lf 10268844169)) (node (lf 1351843) (lf 8486511163792654336024) (lf 1351843) (lf 1351843)) (node (lf 15235326147) (lf 8634085149367948017748) (lf 15235326147) (lf 15235326147)) (lf 1859747)) (node (node (lf 5435957257) (lf 1116976279800709144) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131661) (lf 819749697698054188) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 5903651734897633214476) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040943823)) (node (node (lf 1677910037) (lf 1116994971229945914) (lf 1677910037) (lf 1677910037)) (node (lf 12282388643) (lf 8043735278220454035508) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322190992) (lf 855785095410728998) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2105569)) (node (node (lf 6375612447) (lf 1117019160754192486) (lf 6375612447) (lf 6375612447)) (node (lf 12953559221) (lf 9150566947541339553850) (lf 12953559221) (lf 12953559221)) (lf 122610245066955) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p31189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x342782c067074239ca781c1191e03153c0774eff82323bf62a880ee8ff31fe404f4efb86c203ba77cc70d0ad53bde22082269deb022c74b4ef390a61e72778c7d710a93bbe1e383b29d573aac1164ecd88ea3b32739ce7301a13bb61978e4e9dd704647734ee990aa218646488609dcf024c19d80ee8a07025428147b580c603443da88c70f3a01dc0038e509ceb0454128485781a239d40b847b981a21ed43dc88c711721e7442b8075001212d2771c0d10f6a1ee446388b90f3a215c77184b48a0f02542834ee580da0cf40774edf8406022476f4ee3801201da770c3a110013b7e0918edd87423a5a76dc039013d3b6607e85410f213b5e29c806308ea12da76ac063096d3b4e433856a8f7f1efc0684ed181a21ed4463879d00ed3b3e031818102e13b3636584ec9d97195c6e84ec99d3621aa3c8c0630f213ab60c08eac9d8f1ed40684e519ca20a7275cceb901a122de46588b70e3d3b0e0318ec29d8b3a6c408407b80c601ea761c03d00e53b060c080fb0652200275fc0631cd53af6031803f00e93aee220835a9cbb195c2b6480180c639f444b8801053600440038e5c9cfb018c3d287d11cf939ce73982a09d731eec41bc8af106d39863e687d88f1b005c0688e610f19202e44b880a909b22e4426485d907621723fcc7f901a11ede3db80d09ba303442b68dd10f693ade74e82269d6b018c079809b00ea3ace74d87ac9d63048c0b742db87b60b6a757c08b05b520a646588289d5b018c07d81fb044e05bc755c7cd0fdd3aa6438883b0f651ec640588970f613a06047810b062a3a02753c8bf1081285650a8133026e2b4250aca6902762852443c8cb110d209e3e688088f371e6c41348bf918222fa3dec7bd01a121d646588749bef0dc41c64805900a37dc1ab4ea586e20e2a724c1091c911f0e3e188c90f3d3a8e2a980ee8f2b041c3ca4e9586e23a52750c8c710093a7e45c87fc9d3b1fbc74dc8b90f413a660c082269d2f01940688e7502ed3a561c58e2707bd3a4e4668826903320643a74e91900e203c1ac4e399c721d3a3d5c8c90f55393672683589d03015c05747fb8116019c1308e8105ba1fec747c8c9100d39ce73987fc9d1b09142364e8b80ce3a02737c1f90382034404e87f98f6a231c3d44795811e0134057478b8ff220043c587950f3a216c7374e898f7203423c8c0d10f6a1ee43c587910f3a215c737ce6f00ed3a1e45c88569d0b200444b885a9d07204c1ac4e8184c20a7273fc4750b7e12f273ec073000a05ba407c8c9101d39ee04a8e798a9a03ba73bce7501a139c673880d08f9b22e43e64e758f9a39ce45c87b89ce31eec6f4816e90271e544094e6f801212da724c08f03ba39223e4c8c70f9139b6032803d01f60604735c0731c970344725879c8fb722bc3ed4e699bf20d5a72cce590ff1399e100816e9ccb0d241db4e63918e1fe23ebc8c90fad214e46388529cc323243db4e5f8fd608a20dbc091036d1f3e3e788af0ffd39760b780731cb71f2472cc8c70f39395e3f68e5591921f0a6f1c0951bc5394e3ca88009ca3200406887950f79393e130829a9c9b03444068e4b918e1ed2724c055015d391e36f8b46837702440dd4e458ab619aa721c4a31c83187c2d54e279c4e209a71fc26d04de1cb271ec07d033138ee0ce81c69c730e3440cc8bd0eab232c40c473f869e110a1e2c73f0f0a0f143aa4e378e3a0e3271ac269006938ce42184449c6316142f9479b8f3620f42224e2f888a0e9441e8821919a2082716c223088938ae2c385f29c53163440dc621029e16b23ccc81b088a1e644204e27919a205a712c36f0719388e04184d89c4318543b04877918221da442c885119a1f8270fc12d02561cb270ec11708d9386e445889f1059386646688849c2f0fbc1f8838305e538563f28e139182206a708c273068e0bca707c4030ec138361a282f09c170d0c17947898c3e12ac296458b8b0a162c24780171092231c3c44e098c2a13dc296426784ce09941f94e0787de0fcc0498265068a0bca187c265061e0bc2702c42707dd380e2e0812e9c031d6c3af861b04a6094410784648b9b12042e64dff812a155424085069bfb0ffc1ca47598f061d626fdc3591bf31fe46fbc8c7101937d61fd83f28eaf1ce43ab4831918e20c26f9c7811be310043b04def81b603ac1284ded9bb237942e5400180120014000853b0b7a12d40b88deb90b237a645787ce9bcf0fe41bb83949bcb1d0c6ec40e181c2039c01a426984ce09a43964de38aae141a6f0c55f01dd167e094859e9bbf186c2984ddd8e421c9c2e44ddb8aa23766108864e9baf1e143ac473b8e761d5a447c8c7111d2f8e30d853484b30354071825484a7096406b8252961b2c341fd8be29bab1ce43aa4dd38ad2214c6e8c8c710cd173604a855509fd171e2e687230b8d198633486670ec11976330865d0ec1373e14586949b9b084412782510f0e197c3b04dcb812a11ec28e854d09fd37261ca8283852a0a0c01a4dc78c46371620487609b87100c6e0c6230ec136fe13582f09b7b186c3b04dbb8e561c8c1e38db9855a0eda6dbc4e50bed36d63578da49b6704a409681ee9b6315d42be80ee9b5f04b40da4dad9b5a32042e98c969b5b175c2ee8c729b5716442c980349b5336a4371828b174536a6144828b15ed369e1b9840f07b936961358343055d) (ReplayFast.packedGroup 6 0x16142fb4fd180ce216c7438e531d12003414e4fcf811a151444f4fcd811e04240774fcb8ebe14b27e4c6150c193f1e02c80b09f8b140c283847b17c53d7e08b8f5e9f871eac42a4fc188ea3efe25b8fbd9de601da7ddc55b041a17047cd86010486193a7dcc211022e3bf27dbc0650b7e23046f581769f6b1f243d44fb3838a026a20cc32b088210627d8c03f1f5f03f403b4fad8d021b527d5c32b08821ef441c84189f53144c02287f89f4f18740fa4fa5807e12dc7d1cef300e93e8602680b09f3f0d042a987069f3b0244320863901de008c0da4f9b8c0236ba339c7090d321bd2336c6730eb619b27a4c09b1e9208a27ccc44103fa01ca7cbc207074205ba7cac5950c2218d43034f93824a08340e781b29f2306cc0db812d0c0d3a4617e825f1d213e3e2dd81769f1b00f403b4f859f0a23327c5c031024e04a42638f898d4a1aac3964f878ada3e1637285689f0718843b04f818e8a1dca242c63d0cd5120e24284830e593ac672c829c88c30e8475887cf0535116623084590ec13dfe0b2862103e13df62c685aa904f209c17047538e421d4a7bdc37507293de62ad84c69eef14f444f4f758cc6095a22ac4550ec13dce3a1877f0c7a1dda7b8c0390a2e3dbe03a8f6d9d6602727b5c34106d53da637f87729ecf113421e4f658cf61a327b1c0f3007201d27b0c3331d113d7e33182549ebb1e043ba4f5b8a7e227a7acc61f0ec13d5e1ed83310faa3a847ab801105c13d5e1ed8203033d3d562048320884b10940774f53867e085c77f4f51842e37827a7c58d1c853d3632c85689e9711c425a4f498f561fb27a3c3290d361c2c37a4de1869a37827a2c7c50f593d0e03d8ec90ad13d0632c8f3f80f63a741144f3d8faa068279dce9b00e93ce61b883dc9e6f145c04e4f35873e10f2799c61f0b593c1e78387ac8f27196411445f182e237a43c9452b905a222c2f8431986321d820f4c10d03d214ac0584e958432064a09ece9502793cc609f87c710a212526fdc3290d361c2c6fd829c9e5f16fc0bb4e5f913e397a769c89f1da53cb6252852c9e57169409f4e6182e239840d04f199e3210f2794c67b0db53c9e23c84c69e4b09847318ea105360b841cf8f2387b210f2790c5b51e3f1a5c2634f1d9d3601da75dc0fd1d753c6e21e87431e330d343b94f1788e212da78ac54f098d3c361a68f038aba03ba76fc1291c853a461938e9105b93b6e43385689db3015c08483191dab078c0574ecf8f92399a766c3d9087e10f2763c10d0a5202ca402c08b05fa097c4024e8584be3a1223fc47f08fa1cb2760c0751cb6399a75dc70d0a7e15aa75cc77f0e8618f43b94eb59042205a742cf0d05b90ee60c08e6687630ec439283b89cff0a8474284b69ce7082c75c4e6980ce39a2402c32710091fe604387f89ca3019c7284e6f80ce39ca2c5c0f51cdd16262c4858a9cdb023476c478b80d21e2a72ec1fb1cd911ae033846a85b7022c16d4e0181fe15a2466c53d1cb9232e1958eba9193023476648c7866a3b7a460c5431cfd22e60438eb4916b188c70048b380de3c0a458c1fb1d9d22be0fd8ec0915714ec76a48a9810e3b6a3fdc32f0ff501de031807680f3018c03c407580c601d20cfc089033d0a6e033829a813f021c04f42dd81160b720d0c0890341068e04481a2897301a425c44b780d212da04dc087013513ae04684ea896b01a425a44bd80d212f225dc06909750a7e033829e8547019c15142a180ce0a820bbc06502ed05c6032817082e701940b9417580ca05d20b7c06502dd13a604684e8813b021c04e40a1810e0282170c08b05c113b604684ec85bf022c16f4825918220923f1c8cb0fc51e3e45c878e914b22e4452487d917221f23fbc8b90fed1f1645c87c4913f231c763485f918e22aa423c8c710bd21164238844905f211c417481f908e207a3f4c8470fd1227644f889c9117227c4454879913e21e23f3c89f0fcd1c7e466871e91472334451483b907622ca453c83b1151226641d8898910720ec4414871907621c2428c83b10a1225e44b88b0912b225c453487f915e2252425c8af10fd1fc645787f08feb2324425479791921fd238fc8b50e3d005e3cb80168f271e4c00b478f8f1e005a039c0fb00c601ca776c0671dd9399e09180651ccd38460498e109c17024c7054e0d81263832187c093061d13fe04a84fe816f023c05b40b3811e02ca6dac06d1b69140604a85008a0b025428242af80da0aba17cc09305f10bc604982f085e7024c17942f581260bd26dfc0931b7d0bde04982f68163023c05840af811e02ba05ac08f016936be0488dae836b02440da41b3812206ca0dcc091037136960368da49d6f1dfc3b04805900a0b72039ceb700e51e860c6822883db1e8445c881106ae1b9c1ad41eb83da1d7c0f54f1388be1d82788cf0710213c3e3c1873d8e7a1d42786cf071011203e195810108820d5a403c80f100d392617d8e489067022410183db066a09841d082e1100e2324419841e9d63080c03383a11d61376e3318dda9d733ae40bb8f0b8fa220e420f4eb98c563ae420f44c780de131a784c7cd1069393e73e8839912e20e23fec75b0ebe1192235c33504060f6c727841f0ffa22e441a446388d61d742314865907621923eac8c70fa939a672782d71cd13c1e45c87f704f11eee26285ca853b019c14e40d18f76)) (q (ReplayFast.packedGroup 6 0x2432482c61d048a07c2481c0950122184c85448ff91fe24442278d2091d7240c48288dd027623aa482c13502662502481c8d3120604dc48249119a2e336c0e08d1891ff346c1ed8d1688bf26044ab845f122206744f188ff0c22184c4f789bb0ba2420c4e848ff9302255c22f8911033a278c04a8091211e182c30689d10b1e26ec2e8863913dd117e20183d1079223fc4b6845f048a27bc3b086210bbe26ea4b6c08f0052006c0488d0092af023c014801b0122428c488840307a20f244ab90a7126a25b422d8d019efe07aa4b6c095011e024c048896d1e52281416b8d03060a35ba4b6c08f012602446808d6705fe35a24abc3c912ae25b41b98095012609dc15e8ea5102e3a4c1f190ab211224d2855c403011e024c18f50a98b1e1832853c403214b023c0498320a147428c85281bd011e00a400d809301220f441e488ff02be255c0998cdd1a460c0c69250a5837a023c014801b012602441e882bd079223fc0af89570266337469382ff1a49428e49a808f0126428c49a8401011e024c15e831ea1470d8c18e50a18f021dda84fc6270be54216200808f0126421284ec6e71411426e37389de9263025404989310dce3ca45014d61811e024c0488d031ac207146924fc18a823f0284ccf291219425e04a80930dbe1b94794899ea12b06744ee5083812a024484150939262280c373892e92631b7c3718930a10b0d8c18f4d2f850a0c82686d0851a5e070c68650918c7a19ba847c095012216543064eb3807201d475988a89d6b1cd41b9838d1d6a0e92846c08f0122187411f81f0a1171cd41b9840f1c5d422616b8f291409421e48b86e712f942160df81c119d5420e2ca86450c1d42063a18776a0ff396c0b7507d80b202ca138c27104e61cb283dc08b064e1ef2802d005081202c283cc54108ea12f477484eca0ef04642bf50758a8a11d435084bca0e7048c42b50718a02141c30a9016a0df02342a1889ea0db0cd41058e88a0d7194c318506982160c34059506784260fac0d95065822a418e10780eea0c3045482fc21101dd417619d830b20b7099417850598a1e142c67650578c3a3ada7d1cfa3096941560c28cdaa0a717a444187a6a0a301bc2e3504f8aba1dca826c117021233ca7dec53b1f7a12ea825c6cb1d21412601c850f0139411617f9044a08f016c0b2504581361ec475750438d5e0aba820c7830ec1172631e85c8a07f0804091819ea07b3b242b54f2b80923caa81dc093068a03ba81cc6d71bfd1f0e2d287c300e940de08f812319b91f0e3e1813ea06b20fc222485780ca215a819c05f006940c612f83031d5d40be3bf8772900f0c9c1ab88071d5d40b6193825f05fa0b72815c5490d3212da73bc1fb1cee05d2814c21307d60d1421e502787d63832812c10b0165408e7098840a043188c05681f4a03f11b47a986749baf0f4c6eb501d850a0e5280dc6190ec1406630c85aaa02f16543044169824a06ca0b1c169003a058a80ac67b2027129434650118b56403e393868ca01b163c721500b8b1e16aa804c347061d401e0568322a00b043405950038e521a4a800c6130b1e16b27ffc37707e53ff62c785b09ff70a441cd4ff98e96173a7fbc4a70b1a16ba7f5c4a70b653fa61ff828b07393f862c685ac9fb312ac2d949fd87fe1d824fbc4ab0d2527c64158e131bed279e3a583b493af0bac6fa49b18cf61b524cdc24508cd264630a84f70c0d252e33e868c92571d2c2e4490b894e1a32468c67f0069223604184da8ec7129429a458193ee266c2c0878113221dfc4f38763105a1f9c7ec890b13ee1d6c46880850112023404386e70dbe24ac4f880ad111a275c27b8f290a66341c174849f095e06a401a488d8b021e044c8877f13ce1d8c41687e71fb2242c445882b1c261d6c044808d111a17dc7e9871d136212ac2d8813102b60e344a549c38cfe19f401a47638b02270c3b1876513ee0224045888d0dce1b7c49589f10cf61cb436b836d05d63fa24e1c88d0b021df44fe877f13ce175c4e188f58e861722446c5810efe279c3be89fd0bba26c42c685d7138520be2c786068b033fac4fb8581111a20bc47a89e70c361b9c49587610112022c1fd84051fc13fd610c866e9fdf0fec3b04fed9d4e1112119c243046603ba7f2c15b073525ee1a687068b0327dc47a89e712f616044eb899b13ee23d44f386390dce1b7c49589f109ee1d84305860708120fec7c8872304261dda4cdc6e51335160647a89e712f602240468fd30bea17dc4d886270b02161c4e187430b8a19ac26485aa92f7022404686110c323f9247ac089011a25ec47a882d11163fb247ac97b11ea242c3118fea91eb25ec044808d11ea26447ec87e11c323fb64fb86e51336185430f8fe593ae3f4c4d84fd7881a111247ac97b1fae02240468fe50eee189c47a87e11c3217d44eb86151fd523d63af8089010e072c0e48219043a119c47a83cb129604ec4d8861f1fd7266c37289f692f73fb44bd8fef1216022404587611fd624ac2028df3129626441b88fd907c63fce74987e09fdb1d841fd8fec9fe30bac36b4fef8ec210247f6c92b1fd71b9c4fb4fe987c625ea7f3c67b0d1d3f96044808b081a0f84213897a9fc70bac1f64fe192f6252c7efc37107c53f7613282f29fb70d8c2324fd98112021c7ea4fd78e86270c39c85d713f93f5611181c89fa7) (ReplayFast.packedGroup 6 0x1724657840d0c7a1dfc38c8717033a0f7c41687e7111617dc26e8b4313c627a46314b438e6227d44fc861b17b6318a4c0c0a51ee61cd43988eb9128a14ac21d85c907b20d34206863d0e321c5c38186f919662804501898115d206741ef882d0fce222c2fb8b430c36319c5edc515039208646d8866c968713747b98eb9069a280450180ef0c7a1dfc4f18c6713d315ec3388fcd1bbd278e28a8ff5039126067b98eb9069a1c0c37c8a01140603bc31e877f0c3a08cc338857b12e625e663386e9168525161ec80a51ee63ae41a6863d0efe1cc439a894517b625a44b387030dc22edc30d8979041e19ba4bcc61b087a03bc126857b0ce125162e480a51ee63ae41a6840d0c7a1cc421d89450c36273438189790dc2315a4bcc61b0c3a255c4c087190dc625e43af86c307b21b840ce89a307be03bc41687e713c619b40868119063e0c8c14082f893c7186c30e89570c3225dc10c8249038e04d44b049cd8dc2318a4a2c0a51d7218f43bf89450aa619aa4a2c0a50c7a1dfc4a286e1134615dc33549458efe02947b9863d1d720d3421d89450cd602947b98eb9069a2604077863d0efe267e08b866e93031b844d0497381de08cc086897292f31b8458a49778dc231124b9c40903e23e9c09281ba92c31b8452f49578dc22b1a4a2c66b0af6414407745c9814a1cbc298c5950b9114ae5ed86f917bd029e2ac86cd09121402052c77f0e621ccc39a872f179a272c4e68c9d014a324431c87770ee610e421d87030df203bc65086110e661b84627857b0cd502963988733193a1cd45e687190e2e14c42068439087610cc5fd80a70c4e19043b880a50d021c6438b852a814b27344e580ef014a2fea053c9cd13961dfc39787730e06029a295cfad0dae1374168852b07b9029665086e1189e02941ef8945105914c6399872f0e6232744e689cb0efe1ddc3ba86430c821c14053c6f901de32843708c4f0af632842f686e31656029c7e28dde814b15ec2f6819d15ba02947e28530928b222c2f949378be6221644281c8926b0fdc3b049318e821dca497c58d0e961cb2494c7871be1249626b8f1509b5248e30e867092371d1421690a0922f083c81d49158cf63ca480486d4922713dc29949118cf21a32486c67b05ca1b5a484c37b02960e6a298c61b0af602942984905893612a401a49018106065a47fcd7b1b0a1b2c6c648ef91de0212479c08f012634ba477c08f01260d8c142831c91cf0a141ce48d3894e135a3c2ceb100ed08766c78d1505fe3642042d087043a021484e8934810b1e140428dd48f77163431e88f48f1b15dc33a4221812a024c794421d9262021410e891f0f1a24040478029003602442ee89290f0e08843dd83ff1226234c0b3813b0496237e6968d29038233a246ec61112ad1eee6de89288f1b138c2ee8928843b2454042878d1206249404a808f0122235c3dd8901033a34146b98d4502da248c2c6821d203206146688e43099e246c2878d74843b240446b80dd01a602444948251043a35923ddc4e30bc624a23c6c6dd1252175c491878d0b1a390c48d46dd8496117e041819884431e3448d408587a6117c04286dd210a24541e887bb11a6188411048d391a6235a3ddc3d111ae1eec469c5e1123d1eee1e483d10442100c789896c8443240c49283c912260f4446b809112020884099819d1a2e05b449185e305aa24a23c6c09501261b84794892e8dbb02140478093122e0d8c144831c8c1f0dbc099838c844300a400d83d10792057a042c3d308be021411044e38806023c048890488b71d1c3dd42218052006c1e883c911c208840af85e312f217844b982d50bb625da16ac6191fc10886470840312da09142f18978810b0f4c22f822101090b4e37b88970f7908861e883c9080625b4122809501263ca437188f90bc627a2042c3c907a20f4c22f80dd01a600a400d815f010a116c227845704a2088416982d513c623ac30c8f1285ab00a400d815f011e06741ed84e319d60bfc69d42d381ba034c1288457089e116c014801b02be024c04882d3126e237c0998d25033a25843088f1285a700a400d815f011e024c04882d3033a26042718ce5060a0b52271c8eb120623bc099894485ab23fc69c8d3107420acc69942d39a06350c6b78d7107420c146b582b31acd088646980dd01a609447b985db121102161e883c9012a024c042822105ae4262110c8d30052006c0af8093044234ac0c18d1a8443234c049818902fe351a042c02907a2006c1e4815f012a023c049809112220b5c04289e31a0233ec67f817b1e5223e2042c3d107920214014801b02be244416b808f07b6343422684490442423c48186dd139226d42ea88f8844300a400d815f12220b5c04a80931e522432042c0290036057c48882d505a60b5c04a808f0126024404283db133e067468686d90db61dc4393860f21350216014801b02be244404a808f010a02444f188eb0c32187c6808d0719f633fc81b806503f605ec47988e711ba088409c84e3120623ba271c4df09c61e32680c2ff060607146b182bd1abd278e047809119ba0bfc1818d27057a348a4cfc90d0c2a1ba44cf4981811e024c68881c31a6d1b7604a80930122183430587270dba1e043b8846892af025404886390c1524460498d61122207040e18d2a92233584047809319ca06fc684490da12a))) (q (q (ReplayFast.packedGroup 6 0x141c2a68534a1df1df48775133806200840b25131881a0e8a897c4a51abd44b62bc80eea257165c01a422f845e03ba6e0c7810ee519de33b87311b8144a63a283b28913122423d868c84e709cc132868ea24f129448847998f323892892c48b0b4d43de1b190f6a24700d41c291218b321cb288fc13b223b389488dd023088d44660828ed2a22f111c753cea70e9d4456709888893671b7c4d951138dbe3082888c3630645443e2528692a21b12bc885c2930d25442610680eea20f12bc29a51058dbe300a73bc0651ced440e09b813b1421440636f8b84a1ff0a2434950fd8dbe2daa87dc2890d2943e6144868ea1ef0a2419150f58446071a879c083032543c6135834305f143be39c8776a1db04940b34a638bae298a875c20d04a92e3e2ee85d1171d28f62ee85df14792eae07f8baa833f0cac0cf4f4981ea3d227a0c0ff1e8143a607f90bca0e315648384d0981fe3422572c47315c9439e2ca892aa0db019c83647a181f61e82835c53d20d53ef607f8fbc9f6f08247db46738a9219ca7cec2151f39118619a84609f1715747c54de1811e37827bfc0431efd278e10289e2922718544894f8f84123e3a79bc0f91e6d419619f9064a1231dfc8484fb380823eca7b8c0f91ee10b6e19882da919b040c46648cb8202232a464c5411191230603488c0917300e445c50e18c2e4382274c53909d1439610a9098a01301048044d5f8c46357a821c34b2085401608690049ebf08447af4fe987923fa2454c0f3115138161fb8e04a1af1e0486b50d586ee4352300c2150c0142561a2909491e710144794f9b842a3e6a0f4c05503d138463678e109b7f0d0c6df50e38d421e2a870c1ab0c15437e304872b07e5437606c80db05e600cc28050db8abe0d1c07750d9848a248a86bc42d101543561fc83ec8f731ee4001800f1f453d763a18f5c9dab042476a50d3830235c2868c72b076d433e1bb83f907dd433623884b8a197043405a50c985fa203a699c559068e1b44383478b9a661e2a38cc2610e3117162ca86450b89405e3229016a18f1dfc3bb50c580b6059a861cb1f0dce3222860c119022a19b285fc3f30616381a300c12d0c01378603581071bc142f632c856c9f43041c7d050bb8b1e182285cc21502d11a16342803489d311cc28584e8a0e31b448384e0b84d6382a85bc04b09213e067c0843c9a33101468c50b58d0e13d436a50b384c60aba858c2eb063542be374856aa15b0cac0828dd18e2a3742855c5d50bb2176c64150a984a224a412750a3a14626ac853c5d7134d428e2ee85d3137942862bf84d29b8337043a7509d91e2177469488fc980f1a84603509b83a202c247bc6df11ed426630181b4a12b0f94187508f873e40a2844c0e501aa0f441b550878c7a171a842c3d5139d420e3bf8674a0e70824822c5bf02e1408615e868ea013071407a809ca0071d2c1dd4ff58a26027269bc04101ea34da7e2c7270b613f0e34e832902023f4425e800f002a340a4cbc6e5132d3efe1d088ae9f4b1e7403a4f7f860a027a22ec62d11321f4a22ac45d08a93d1612e829a85af0b5c6d34f3380de173e39387210b9d3c7639587250b9d3c5639386929d1709847284985865e3a2a1a9c98506a626da789ca0706a62652758c6f91f5938be80790189bbf1cd46eac8191c4926264e5898906a6248268dc7451a35370638f88ba9b2321647438de91d12002c0b84d8f8cf21a3a6bac7270e42172a6b9c90f044626522c5c0890b1535c619a8ee08d770f340b346b78d761c8435b4d6f99be35ae0fd8cda9ad3003c25e4d37838a34da6b3c7c902dd358e2c68f329ac313dc36a4d5f815a14d26a3c25d1a05350e23a84e89a7708048394d398e86349a69bc09d1e8a04fa699c015000e3efa698c4910fea1e7a0bec06b02f934be7e1809c9a5b3b0c3ce8299113d34ae2388fa49a531ce43be87509a4f01bc2c685ca9a4b060c667417d82fa3494666806b02f6333a692c17d00d633520bec17d0302061c68f417d9a5a05f46a54d2385461f3c0bb4d218812408268dc06d08660df41dd4d198522400c1ca437580da0dd41db4d1780de01b468ac6790d7134460368d0d885a0ec2684c7a310b212d400480749a0f1b4436986b2883307f420c4d03865239423c5c78b0539340610082031c5d33fe393872b04e933ee17c82f306fa319e1fd83ee98c70974603c33705392f6e0b2815f0c4216aa5d5c56916873c744354ae58a72142c274848f13f3213443149f58a4a25f623d84fe90171d143ba46018c0206ea0cfc3db05fe202c0cf8005002225f2405c7dd0fb6202c3d782db000e026a4f4c3fd1b81278e2f781a29303082c19c841e92fb0c9c82249698402048c0bb494589121cb23fdc6030b991c6619782a28b93081c0bb4355811a1b2c1308e51053a1fec401835510761bd2295c4b100b61a4a052c7310e6a1dfc0528f731d7218f41a685c90a5625144be8bab08761c624a2c0a50e6a1cc47b98eb90b9218f429584330efe0d344b484370e3114ae30d8945086614ac4b9c6e1176d25166038bed0df21b8460547198cd641446d845c987b202947b98eb9069a18f43bf87310e6a17244a2852b087626044fc89f519821bfc077871915ca187411986710af625cc63186e9167d1c660528f731d720d34398898113f21cd44a2852b087627d466086ff01de) (ReplayFast.packedGroup 6 0x465280ec4052039492e3a087050ee94926346916d1209491e09d8df6a48b10143b05243841e0d343359241822e3a8a91fce3b247b38546fb46858eea0d1c34283f1025606d291dc24d08613fb67f6874e976b2ed43728bdea0371dfc80d523986824182218c431085e03ba8cac6390ce1381e1fb8e06998f0e041bf87491a2e19e42608905232a476a634d239198e1b9463452398dbe1b846355237811e025429952358122025430643bb876a0acc1dd5233a3b64482918c7230e4a04ba917c107016548b633e84a10d19067e07b819ea4570ec4158868f24531ca439083b4a44f1f5c3cf52258d5a1cb27d3c403048a3e9a4b6c62103e6053c4b652238cfe0a04347427384e60be2910c05d02c9165e3a58596a43f053c11f866f03d618042d6521d8bc6310290dc2fd0885486625085910b61485e37486e317d5485637486e31821482e04a920a835306a486f521380be1a3279bc0451e6d484613282f6a41f0ddc1cb520d842606ea905c47b006948260b8800b113d481e08f8170949329242ee8a46a40b0d1417c52038d960b72900c48709fd47fe0a68196a3fb16fc69d51fb89e614b28fcc599025d06960d28608a3ef1d248ed872ca2431d2c89041478d1e1ca433e867f0736051c01a51f586f20dec01a51db86fe476a763c0591d8d476e1c0803486ab0cdc1aa4f41831a3d02484c90907360de401a4a55a3b629528f9c90523e31d2c2cc83810e5947be3108dab006a05242d651ed8e960eda1cec14d073947ae11f866c8f7301a43dc4127824e04a439643b38c461d8a11dc381076508be11d822ea3d3188c29950df8b3a1822212c4090cf60bac36b84250356185c86f877107e1109621282eb23cf102405682890641479675087eaa3c71db4396513d934a1b94503442585d619ec36d86d70ab244f427f44238846109252aca551845476e8ed85d323b6178452751e18dc2295a8efc59b0a0147668ec85d30bc229d28eec5db14d5476e60b85db149930a66458a8f0baa328a52acc290baa29523c1c0290f05288e8ed85d30bc2288a8edcb190bb628828eccc710bb629a2596cb23165a175451551d78e4616aa8eac61d07fa3ada8e9c66b0cea190411951d18b0a160c6484783803605940f947518f061d42242c77f0909473e4308868a39b0d1c3bc51698b0a45a28c9c4dd0bed1a1621a919307d91a0e341868496c33d3c5b051cb8bae177458c4225844a05b46a544c18e920ab434184c10d7146c63a591b0a3933aa42b451c78c961dca8e2c5e10ba629c214ac295102d470e068887f0c5947063108f7ca047408c1c65175894645d28dfc64b0986171a8bcc5570c9d44b62ac89450a0d3c0e2b8912c94b301bc78143ef83560fba241c483098d27a657a86e717451df652c90c313d21df48bc4b298dce2ca24f4ca5921862ce43bec97913d21df42ee8e46a24b16141cd8693026244928dec0ed068e1e047ae864f0ef146ee08b825701d615fa8dcc28b0d21165e2cb872ca36f395442a42959c3217ca0abc157052a0e6a8dac9050d19385e2138e16a367155c28051b1878e0eda8d7c5f3235b189c3bb51738e4a1dd2588cb1122e546ae1468694a20f127c34950c3a1861b7c3718b20977f1cd43988bbe8153188c0549106a3530dbc39a83a2a34f32ac2c28c82994f1b7c65351a580d606628d1c38307d946861e88198a0171b7c5474b158cfe09fc3494a59962a18848058a58a2f745ec51c85db1711467e23382bd08d145ee2f185d714690fbe1fe917b07de083c0f7519d8c4216ca8cdc3ef07e2024c1c151998122024c1f8496d81a6037412b896c87070e0c1c2803483e7024404781f2a32f19fc13a4e1787e20fbc04987251c2d45268a4918e9c0f109c2334a598c42381c2d544e594ea139452c517b83de07cc08482569c0f25e42c8872b0e4e0ff431089f71c0e45ec89ad1350a65465614686909c2f1e042138e1707e2464e1a387749c230fb4708872ca32304fc72b8228a31f1e042138776a31b1cac391918b88660ed28bec47b0a012c56255897992f21b8437186df16292cc65988cb30dc62cca598c6df1661391e8be86e31c8d462637186df15fd2bf63738afca2eb18848ba51878e920ab433c86b496231b8c3708b1096731b8c36f8b38a30b0df421983eea3070df421983eca3031e5426a517f98721b9c5844b138c26402a282c47b0a0925e64bc86e50dce2c4a8beccc70dce2d128abc77d22ad2cc63738b30a2f7075c2d95179966e1b9c65e517780aa02ba8bac14f0b6545ce62d86e9166d0fce1f983ef068a0bca88bc223222d45c639483eca2df04c4712516d8cfe09fc3474e338fce38ca8b5c6130b1e017c02d85b0a2d3161c58c516786fa0fd28acc34f22b1459644b885aa2c7042405751618b7e33d28afc89510b545760d784370c121c8c3bb48a3914622ea7ebc2191fad234634a868f095e234239fc40d0e7d453633c87492299456e074824ea2b3086422351578e721dca05bc057016d45561b7838a928b121c4a251538ab203ba8a8c0570161453e1a7831aa29b0ab435c514b8b3a06c430451498e4a38128a3c54d0a01451621991438e8a1dda71bc13b1c6e169a8a0c4810aaa140289fc289063544f623d90fe95af174c56b513b8ba6325289cc61f0a3a15342d585910b1e141a89bc7430e5944462009110a26b)) (q (ReplayFast.packedGroup 6 0xbac1c28ff11e5237d42ac81b109fd442e258910aa60f0bac1fd90b1260b0c8408580b0a60719fc14089f69abf12ac6af913923d14c0614489f6a5ff396c0b952fd823e05ca14fc25d053d4bee39a881922a94be6429887a9de73bcc85d52f7848a19ba97ac6510afd4bce4298848a5e3374c85d52e589ae136497292ef8a523f1a697c0f92176143c69752ed840e481a975c0ff1d794ba62878baa8c7f08dc31f866e9fdb1cd47f64c7d98fa178c5334a7f8bba178453f52e78bba17845414901878e2402972c10d020e1362971c2490ce936660248d98a5c308441069148a5bf1a0437c86d6a5bb0494872473f86361cfc86a514f881e369c22182d1229d4b6e2048f82890f121c2ff8506a5b31e04200842d1fb54b5e7e490b90c0d4b5637c86b2944b19e454186e721f22892969c10f04a14b460988fe0a46748cc01a52398abe48e2870c4f721c14b3e3a1864d0eed4b3616382c901060f5a965c7410df21ad2964c59524014a1e07e8715250d4b1e03180fd064e0342762cec51d854b162c692c38e96172a8c8c11f03f6464295fc6110c3a06d2936c62124d927e623984eb13f21242917c04d245d4aae2c6892a9a174afc9558d0a8c13049409486089ef718842d843bf877e3dea960c093068e490295fc1c51a154af619a82a0a5771a7493e4e7f8d3a0cd473f50e38a92438a95cc5bd1f4534c601f84730a2634c495bc0f300ed4ad60fe81030f7d4ace383855f0eed4ac61a382f8a55f1e042188776a55b187c2d9499f933e19aa685cd0b037e3412955c1c31ac93c1e02183051e0e3dfa692c18d1a494aa601c809aa54f048c0b852a5824606824fec9fd02bd4a8e20181f0a54309c4178529f8aae180c4be529d84260fac7c8529b8aae25f294cc2ff064e0d5a762cec506ad4a5e2de8170a52b16f42f2517d8a9a45f2949c37307bd4a4610a81b2a51f204c465528d80be128401a47ed8fae1fb2403c25f05fa201a402cce719c22014672483399d6336c66e8ce310663392945c03300620e1c23f4eab83f63aac0b7528982f633a2943c32706b54a166c183a11b254a0e42887b28f27040c3c95281809e059293fc5550902131a453c69b18c6200c45386bea4fb3f4425b927b801e005472852798dce1b8c37a527788f646ca8b2d1650de949d627b8fc8a4e7184431c8608a4e30fdc21190d51dce119270ace151c751d4e1a590b2879f14e42b54395879e0a2c93883950eba1d4c34752718e521a3a1cbd1f5006a050c1cb4b3b87f20e6a596c55709fd2c8e5968a250bba2882515cb231676177c5154b2d8bc6178458d4a2394462cb2448c62d03421f5c448526f869e0b32936cdab0b5549a6215846287ff0ffc934526b89fa181a934c3bd1ef5499e02f920a9b3b1a8434d8d9c9cf3083404881171cf1499610681b29df3041477c401790ba005a768c0631da1498e08283590ad621c440a5261807604840df80fb0342489c03a525f8a1642da92ec2090b76481a92dc5471e95496629d85bd1e953bf6089806b042e3bf292bc4811bfe40e434084c6a3db024c1a180eea177150423a84b4a14704840fc81a09edf144c7b750a18caa07fc3d047c380761f0a797c20102e1112e229844b0ec136861048f2e9b3311c46cac5a5091d35ce086854d0a4202c401084fe9a9b19ec87c4d278cf61b5a4f2c9e5107d345e30990ba9333100c7c148f1804e23c44768d290bc6273a4cac40d2359249e46a86e711f523c60138d29124e175c47e47478f4601d22ecc84d0921089639c899911e2009c2ec82251ae517664aa88f1004e1c8c037806b044a09643a189cf249a176472188fd134a064c098874512d638943a3881d113a196c2dd85b91a99089647889950e461d0c3a289cf044a206c926422592d6009c07180d511fa095c1eb8224932b1ce44ca49ed80de171c4af43ef8c2e0fba4f5c6d10a012796414896291e323c44ccc743133126f609d8e249357185c70749998e46039c06a806f00d6428c72184a72141258e1b883de928f0e846ac48f18e8623c439c924d139d23c639c8743139e23c41e888fd124f176401348f18e46390c3a2896b0e8227ec503802701ce0354037806d134a15fc2b38d991b0e355c1d086a11b2a1db46d047478ace281a013c027137a1d0c47889471a5227b43a389e513d61af439889270e4e345c3a78963117a0dbc3aa8998924f009c4de806f0b9523c64f588f1004e26f403787430b961cac80e86e7124d17163a1806f0b8923c601389bd0e8634a44f683cd11e2009c4de8d270bc226aa68bc027137a1d2c69489ed00de01b42e58d270e5626ac8f683c70bc223c23a3c027137a1d1c68b4027804e27943a08d16804f34a44f685b50d2e01ac01390a3094e249292ac6130ec1494e2df8d08a49f02c41914fe387f63f8a4ccc6e50716493c4cc52519f8a1a4a927c277221d49362da90a3137217444f650f7880243da7d1c17b1f45381e3c08e06a3d302b48f4439d880e0e720abc40702ad43663c390d89bc3085c6f050b187f642c27bfc0f71efd3ece07a8fb28353185c0d4520f87f2483a696c0671a593eae0bf8f3a9ce701947394e7180ca39c2680c1f91a013c960fe8faa9cd30cbc79242d985b239a26c8c0651b213e8e0fd92069a1306046848de91162004c0028fa29a77022469d511ba23637da8cac77f0c22) (ReplayFast.packedGroup 6 0x33c467782af24fe0e7c2da80751cb64cb2684c0f10222332408c8cf3022a337c9c28ce3030207ec01e808b01b603646848cef27120abc1cf80751cba1e7419887c919d605d41d683af0b6a120a684c11519be0444664818103f6022c031811919e603c468485bf1d8633d43ce8e9b113e4dac199933519d54e26078811119920464679811519be4e146718033030207ec06d84c70b6a17047618cf50cb21e744478630a70f14e429d853d19e233bc67a85c124fd4e16045818103f60cbc72e8d710a7a14fc675933519e94e0e0c08cda9d9b0c9c17e8ec51d9a3aba9c0c5bf19b54dfe429934d1b6a3694677869709753b2e29e8ecaa6fb03c4679904d0226337c664937b831a01ea73bc53f19e517e61f58601042e0d1413590f11b7e0bec73b90431b4a10f47d68df30ff6188c2fc4e7780de085c2ad903b01e20e7c1d683af0e5a336c36986a90d9e33c42418cf9011a151404085b5065a332482a807b1cee1e9466f8813209a1c341ac4f679ece33a29bccce9056633829bbd34319c14dd6009801502e21f3c14e537390b2216c6f48e5302e2004414e520990d6219c3e69208a6e301ac08880eea6df0f649b6c1bd03654dae04583311d113bae194832f19ce3bac67253698182033482681150a7614e429e853f19ce33bc6788cf519f24ce493f503388fe40ca9b3c06d1d8601d4670803704c600fc01a847f19d94d96087904d199200f49ac53638a7e33e28b0cf5122c13bf62a38efd19e94d6607f8076a15b2674087806b0a7601a49b1800f08ea33c49b293590ab24d9c34e8ce3069603bc0fb8211041e33d46758653215a4d7a9b3c53b26c212ea9b1d36326cb33e4406935ea6c714ec9ac84b526c316f466d5359933a043c035853b10b63a1c729886b26c24d74673935926b54d86743886b0a76157c67a865326b64d7e673935d858633a29adc1050e2a15b29acc65319ea08440778325068e0d2c6728ce304c21a7414e5357901a33da9aac2fd06b1457e34c902b22be1afa9a9c48319dd4d462ab8486a69f083466f534d875233a2745c08b1d154d2e672902919b94d1e9a39349820a0cdc871534599da45f628e917c9dfb150429d8cf119e6025477e4f478c0637fa37ac0bd0d362614401883b07e61b0c3658cf11e8e37fa1f9c70b0d360ca437942f58e161a6c19483f3011602240068ce519ba37ec14e83eb068a0bec40182f510761b0c37a43f38652019c72887bd1a8e393412d8261112e338417d8ce50dea42548138e0d0d860fa41f9531f8d361e1498f4f4783ee03347a385612692413466f81f903fe4d129a4c55500de1c2c34d83292076339413089851bf6200c73182fd10761e7467086f50d86450428e8ced1f624d1e6649343858233a27a3c0cd19e6203467793431e8d4d1667a860319b93d1e24085550e16173428385090d8615ac7a3889710dd4d0e9a18cdd0402336a9a1c603268333d499fc20919b54cf641d86f68f0b000c0068784a6731a5c108855b00de1abc6718cf7065226743828fb901de33cc0878cc926764ce4678533b811a14e43da5339821e33243578ce30d2e1dc46758cdb26720e8467692bd1cb23ec299cc4790d5e336c99c91b30ff61b0c368877110654ce63578ce300de33dc4ce923919ce0ca428e8cf3020a1dc4675820719d61abc6718ee109963322770ccdb20aa3b8293cc77119d622b61038cda901b1c341968105101a0d6434c853b267222b493c53398e1a1a6445286be901b1a64196870d0a76203442f86f68ce7339c196810521c6338c3399337856633a2339cce719ee0cb429d810519c200f403b879d0f4e217c43886730dc23be299ac77119f14cce35084710a9212f24f8c9f112c54cc61f284091c19352e18a8ec68147102405181f49a17053c0b44a19941e28442ee8a1891bf342c46f45c18b82170c71f4cd599aa06146a54e9981f63a624f9c3fb13e52c8e2ee8b670bba04ec55a4aef98462aec09d8b6c94572c8c5154a93a3b6279a548d33115de2a4c09b8a9095df04cc09a8aeea6632884505813b1435069630b81a4a65f188c2964d41a65e35042898cf2a65f145c2858cf0968703fc5a183cea65b06040ba532b88e240aa994c1fb0b7a05d285ec53b21794c9e0ee93249d6703cc759532580aa059a991c50b079e1b2c434886109d54c8602e8166879f142c1e7531f866e1ed284bc0ff0ada3b2403a4ea99d5215aa6fac1af219d281642b8d911407004c25a49f39bea084c1f64237846e19ba2fcc2150bf606da291c5230bf24a6a4d1c2231c7507ce0ad81f2933b08848498221140a0a246c78695094a27cc37089a30d7a26724f9ca0514061af44f941f3880e18840f949bf8516363a4d6d09713461b8450149a99352174c2ee89be935326a42eb89ac9c5f129c717531d8c3e12ac91b531b894e3df298cc6191fd54536262914ca62f023c049875d064123be7ff88ee94131c9439486b2940b34a450486df0442281298ac4a5246d4c4e049809106fa37d206ec0df01ba021421e5311838208a2987c09301224c3a7edc4011fb50fc6049809107f60fc2987c3f707e13ffe049809107f23ffa778c8c11de2278a96ac7410d024b52986c03300620e1a7e2c61f09563f144fb52918062166c7e492910c0d4c2e1fd930b05ce468a985c0350362466a277c4ef0c6e181a984c67b0062)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec0128ce30b7a399c66f846b041a083c6648cdd19d603fc4634e6788c233cc29d81030cb2399c3e988710ad21b9485e4e67830600946719329208a3c32230ce6719ce11849ae8cc89ccf33dc2308cc91e22337c0128ce303ee0ca408084cd099e33bc676869d08e249f49a7880310ba4d8425c4e4f8efe19ba230ccf7004a338c72780fb19be08341078cdb19ba33ac1d090551cce11846f48007274f1e8c03c4e4f9c9e009467181f7274e33bc34e927d066a33ac9d69045275f396c03d53a7a0aa4e9a9d6c20f27574e0c66f53a7a74e33c40468e4f1e5f009467190d319ea01ec3ce8e9b0f9241b4675821319b633742dd90371e5d4e9e0128ce31c9e07dc2648ced007e4c7c67c93a9065e0ca46728ce70da24e9c7cf53a9a0aa0094671806703ee39ac0448cdd04264e5a98fc337263d4e9e8939140a74b09c417c4e4f8182434c67a854719de393c9d1c79d2743415403d50d3804a338c0fb82170422336c8698ceaa72f3b84675534f819e0094671869d0a8e0a8467a821719b63c361d08cea9c9f398c3e480cf004a338c7278697053a0a840088cdb074233ac107821719be3c3467a4e4f8f924d3c7278ceaa1a7434c66f534f841e084c10b8cdf19b640dc67a88b10a8616d493f8cf09c9f0304067802519c607dc7704d03a0aa3322012d38d20aa4e54012862b820203f420accdf1e223322012ccdb19d20aec0128ceb065633249d087a5102633dc9cb8cf51d36018c9a782b319c24e8c3ea87c91a06393c67c8cdf041a105481b835720e60bf46778db519c900969d187c9269e07dc109904519b640dc6778d0302e233e40129042882b07dc106820f1cce336c66e903719d6105420781710112068c3158e88a08b07dc109821719b640dc8228cf4a7471e749d0938ca2bf0cb48af53a1a72a4e7e07e807aa69f4cdc670934f2729399e1068cdb1cce33729a7ce7f199200f41cf80fd00ea1e743e4939319ee336c7608e4f269e33729c9c20f0426337c9c98cdaa73b4d34675539b8a7a3b429ccc7d310ba12ea9cbc2170422336c7278cde9d7f16fc25d4d039d7e083c66f8d0303024e3673f8cc89d7f39fc6648ebf011233741068cdf03024e3275fccc919d60ce40fb8ebf030233a466f82b7056608446738ce119ea03f401e854b1da13afe6648ceb06724e3466f820d0422337467a854b272e00f467082b11d7e03f46735397842233d42a5833900ca07dc73580fd272b4e3c673538d9c9e33da681ce7f042e33d42a5821319ba332407d938d1a05393e9c78e4ea7270ee466e4e4fa72633e46648ceb03ee03a4673832b1d8a0e7c7274ec5999233ac220832b01f64cdc670803d1d8a0bec17e8ce504d636d46d282f319de1a5c3688fc119e14e4e66480fb19d64e3c673870b1196204499b8e9b27233b0c670538f856e33a2727c0fb0882393c20e515f8e160d6a75fc08903ee457c75f538d81d6035c0718cc9017e0ccc19c832d19ca33ac67389170426085c66f8cdb206e33d40c082b119c200f403a879d0f923c362dd88b09a0716ec69d46f580de2674077903b06920cfc6728ce319ce022c1308f0d01fa1bd4681538b866e14dc37b51618dae121a012c26b19ca098c670802b004a4e2c357879722c233ba9c5c5b500664d1c2de8ceea68f15742634d09866633e41938ce70f2e3422996c0cf017e0c94036899d08ea4cb434b8da5216633946708327007a339c03b879d10a612d466d85bf1a123d4467a532d817e3f048afc03d26f14466195833919ce33e408c85531dc9433629c847309d542b6676847122bd3d1615c935719cd3c462358e7f857633a2453c715079d11ae4538ce319ee2674087806b223233b47888cf30aa63d14677847108d6339448b834719d63ee467a8cdb0a8e0e8473f446b99c633dc7a28cef0d3a229c7888cf3223233b44ce806b08d60d346758cdb07423bb4401885d0b7a43327a2cf11099a33ca235cce308d64902788d119114e338c67b899d021e01ac8568cef0aba3d146728f1101de11ae107820d19b633ac66e83a108d53c464538ce319ee0d0467381050e2a4d0c130832f19da338402582fd1e224d5288cccf7099e132c67990ad19dd229e67b8ce319f244649a188a6a23333dc385935e914f229c6704f8f88e6497a7a2c55d021e01ac0498917068e33ac07783350422083466d8cf5074240dc7c787d11ca63d149bb4f0d933a1a7434d8cef1e1a33e2691c34319ca022c19e8ce7069633e40328325020a14fc38682d28547081c03283a11a463a2474b8e9f00220a8a691c00b001a348a6fcc70d020a0c941a4834519c633949a38ce1130a37e49aa50e9811609846814fbd864a0cf419f8ce319d609841d082a30f9e25a240ac70d22310d562a283548f2f1abc6778cf701e2036c06b80d901a61e5c6648113021e4dc46798cdf19ce1c5419382fd06b2205443890bc8f2f097c078803d00ee1e7c7de879719ce0bf413c4fbd823233cc7de853b0a7e33bc3578cf89f7b045466f811919e600f434b808b21d233bc7de932d06620ccc6758cf919b64e262df93858ee233d2996ce5d19b543a608a8cdf023233cc01e93590d2e1e743d38e6310e24cb467186af19f233dc38490e8a65b097c197829c9cb3396403b4d098222332401e811519be046467980f101b207ec0c0938519c6342429c853b270e) (ReplayFast.packedGroup 6 0x3e342da8545106a33e41cf904290670d5466e812d0256022c018802f0aaa20cc671830b098e3e342da8835073e410c6748cf90566152c67b8ce119ea1c2c7a386c31d2120d666d8207018a047478585c890671554413ccdb040e031408e80310742107e2738835083d139e3e68e9f02ee3c8438c435599b6081c20682d1023a066c91281a30bda380c1aa8cf11bfe1b0c4194355823a336c10392250346031404585ed2072380c67183a11ce633d4130803106aa131c2da8e9712d2139c41343558d2e0d5438c8cf90ffe4ce441b841919bd40e62ad855519ea17bc6784e0381160b440cd8e031f1b336c1038065018a3a2474d8ce905760acc6648f8d19c1380e018802f0a6e380c82186af070247e42634e038a6e33e42a5854519ea33c492b90390e52380a912ccdb040e022c03280c50fb21f6c74d87cd01a23eb46719225069633e429f8cf3099213346768fb11991489e9d08cc8a44b14dc66d8031004600a4017802501de44843578cf90a7e4df2890c2af098e0e7c2da89689f5b1f6474f82611e030e8414d4cfb8c561a846a39376912b4c7c67b46bf8e163ec43d288950d7d278e8718cc88d9b1b343cbc76b0e591ac60118029004a03c420a80ef0aa633ca354c5491e8a13b6664879107eb1a6467b430b8d521ac439640c599b600a41928023004a0c2c1fa8cf9005e03143cb82af0df603bc34b84ed19de033c065811d13c633ec0408cc9252e05b40c084bb19d2337c42e82b30f4e4d946704cfb8b7a05da4f1c325005e03143cb82af0d2e13b467780cf0fa621742de84ba918f33cc826811319be33240c0807a8f2f03149c78ce706564e72276c30b018a13b467886cf07ea33e2367c031005e410c35786cd07021e5a1fac3f5018913b606284ed273a0e0418580c500620ce41988cf919ca1abc3678797a2424d1a353c0230052044c78044ed89ba0c2c0628325005e0abc8218fac861703141858cf907eb0cb49ca43e587ea05da185c0c5064a0474017830b0aba157c2ac8cef19ea33c41f282af073e336c2df8da107eb37ac85d43e58e060c2e0628325004600a4017802501de0c2c17c8ce50e0e1e5c9bc430b80520c9401180c5006200741c1830b0e0e0d9e3539224861700c40148023003a0e0c1ec80c5064a0474017859d025a336c2838cdd19e20c2c34b86af19de0d9c778938486cf319c70583f486170abc2198cfb22cd031605f8325023a00c400e8023005200946718337066a0ca41978cf919d6339c6728eeb19e60314832937119be332418583d907060fac1f28cdd06ce42fc67087710e0e00f467a876d0cae13b42ce8cdb0a0e06046788ec3244e278a276c697019e02fc3968f8919de3f045d58cf10a12029a1b3cce3066a33ac19b8cf9270a338c1978ce5066e33e43688cf10d860cd4675830b07d633741ec832919ce00940148325018a4dc4664802320ca337c067811d0bde278c3ec87df1d36219427680091e190c2e671832919ce00940148325018a4dc4664833519d6008c8328cdf01de3bac679832f19ca0cdc67c80cf017e00c401782f91c1a1b3c1b3843d070244843b886f919ea4d1c66d925319dd0316671833719f21564678855d19de11d42af8cf500463bac679832f19ca0ca4673833519d6033c06580c9018a0c9408e802f0dfe0bcc17c830b07b20fac6708cdd04ba17bc4f187d90fbe1e3c44c803d0c5e332432b88c69dd70cdc67c80250aa63baa9c5c1ff1d9520ee34d8337053a200c41d938aa6db14fc2a4854519e633bc67880951165446666f81fb073e03c40698ce7004a01c40c0811b19d20ea467591190882107441a8e9b05664e42039c18103f60474002903726da01ca9c9c20700ca10543ce800b113e0cd4195939519c54d7634b86af115633ba9a7c03d26530ac4670527d8a7e0ce4744525f90ba33b49018cef24b2336a901c659082a33dc38a856f0a123d948a04d41882a15846788d410a7215a2869c55d004a0d049b89045933a33da7c2c69d19ed3cbe1a08ea29e1b03ec0c680749e0b0ccc9014d919b2212d2755c53f03f6019420a86590e1248242b646478ee233aa235ce530e311186788818319bd00962308cf3082a11ac29e8cf5004a434c6644025804a338c2308cf308d614f467a821719d6336c1d0821119be085481b84150cb2060c7868eaa88d71184679841503ee11ac66f864719d6084c10b8cdb206e33d432b81830b7605c43e988711f09191e2308cf3082a191c7828cda9e1b11049af4f05804a338c2308cf3082a3c340fb83351e093c362308cf3082a00946718089018a3374109821519b633ac67a85bb0545399e38788cc88d7118467984150c8e009467181f708d608341078cc919ba33ac04483350f69105607f81030829231e7888cde8c8f1a5c4638cef08c233cc0128ce31e1a33247888cdf099633dc676869b0cb233e473388c719de1184679802519c6019c0fb8f2f24fe16d482280d1113e21fc43385690a1217342f686470c5a33d2822c8c719de12040128ce3066a0cbc6758ce50426085c8384f2f88c233cc0128ce300ce07dc0748cf11a8211cc2b4886b10d2219c4268861113e497c275832f065233843618ce519ce099418582f29e1b3c340128ce3066a0a6467593ad275e4e4a786d0551e5e000c9d44e67811602346728d3319e1231e66d846119e6)) (q (ReplayFast.packedGroup 6 0xa8467186a11cdd0bd60b98cef0a920a8467186a119b6080404480c5073e39bc155c17319de336c08e802300520094078841501de33cc2a8854d19ea3edc67842a182e633bc66d811d004600a4017802505420aac07884150c5633cc673833d1dca3cbc77f82af0a9a33e467a839f19e233dc34c8fb685570a841558cdb040202240b98cef018a0bd467c8ce9057613b217ac08919b6080406282a1055605cc677811d005e0d2c157839f05e90aae0b98cef19b6008c014802f004a14dc2a485470a7633e467a8cf30696490477f82af01de044c88c8cc88543066c0b982a10d5233cc0cd82ab06921a9466d820102e633bc08e8023005200942a9924101de337c46381130f3a33243e48181252d1aa60cd82ab06921a9434b8cdb040202240b98cef00ca031429d86a90f7e33e442e86ab9d7e4e12352c1730d620a821aac17319de336c0448201023a031417ac5bd1d2d0aae0cd817319de336c0118029004a0a841a586b1055614dc29d80ef19e6413446381190226337c3ce8ce719921f241dc8181073e3b12155c17303360a841a586b10d2e336c100808902e633bc0628ce905761e4466442a1a46228243598727025d05ce66d8065018a0a8434b835502e6338c3578cf919ee0bd466e808904020aac3de8897271e339c38586f685570a840b98ce30556008c014802501e21054077854f19e50bd6095812d061505ce17a8cc905421a5c0b9839f19b60e843528ceb19d202f40fd820102d6337c66e844f205233944c28e630d4f1e7403d46a58052336c0b983a119d60314150869706aa0bd46648487073e009467486a719ce11344598cf3082a3a2c3528ce48d4f0bd4664835505421a5c062862b0f0a1ed2352d02919ba02243da4487867e0d146738ce50c563a2a17ac17319b620d43a3802505420d5466d8f1119be07ec24386a719e6105434b8ce905860b046738ce119ee351c17a808919f2337435586a51c3d121e34b833f05560d146738ce319ca18ac874435586aa33240b98cdb090e20d667583a10e8f39fc671448786aa332429b80230052009404080ef069a33e42668e7686ab41541aa80c100f50d5629b817319b60d5467985390a7e14f46788cf919ea121c67186cf8742191a1aac537023a033466d879d0f9205c42da8071054205cc0128cf70b7633d42308ce706aa15f49b4864f032640046948a250ba2175c53643558f4a204c3ce8e63018214dc1508173004600a401280ef0d9e338c357834923da33e46758ce522be103c1aa46cf85421a5c0b98cdb004600941d0898519d640ec672446199b6008c014802510690a8666d811d00620a8426385b508c233cc2668cc920aa1d1c06680c102e2396c367474780620a842308cf3099a33242648ced007e415426385b519b604743a38cf5041205c46f493a68e8f118467982a102e6336c0118029004a1d1c67388359ea604646758ee50742338a3a3c2a108c233cc2668cc919ee336c0118029004a18ac3a381fb040e337c675904d1ea21bd467c44618542336c0628023005211846649055106a03340fd820719be33ac832896919cd380e38693349a8300fc20a8b430ad633c428487fa92d3332420a8cf700f61c543d287a7102621c48578358906b00c415084c708c2332482a84150b6a336c08e93af02e1118601882a1098e16d466d80c5023a3c44265846119be33dc67681fb0cb23aac0b88cf90fa6434c4388ce7240635023a3c0310542131c2da8cdb018a047482a81710e8e215a38cc0c51b4a33940458ed08543336c062811d0a6e156c2aa854f19ea33c46798209011a1054150885709cf1c6466d42a199b6156c2dd8cf482e7336c062811d02e614dc2ad85550a9e33d46788cf30412023420a85bb1d2d05ce0b98de90f4620d466482a119c6139c6739055104f18ac03d46cf8992415475e8cec890f00bc29f853d19f233d482186cf07023d1c243812e89cf00a401284e7067a22cc9b6882719e50a8641a8cc902e637a43d187d11ca6031420f82a119ce0304273483582e61f4c4388f11099a132c66f8cf319da19646a0925f19ce139c8699362854303141508076883f3ebc150c007053505ce66d8031004a25a46758835019a07ec1008cdf19ba3c44095812d1992107c6718173098e0a847c4904d1a0733e437a8cf682e7336c08e85b520aa05ca150c4e719ce031401884c70d2e3e241508cf910061c3499e441f817a0d2420f483599b6047441a496999b60474103883582de1c662308d0289cf336c03280c5023a00c441a8341067a0cfc19d8cf919c633ac67282070116139c744841519e633dc34d87191ca613343e88cc920aa3e5a41bc7cf0e3120d666d80c5023a008c014802501de4dc407881151992337c0c081fb02de39c43a3cde900061d1a20fc029004600940778cdb023a00c410481fb040233d466f8cdd1e223eec0958cc90616131c2da905525fe01ea1aac35519ce107c419d38f19c5209e29c8cf919e21abc3678706883f336c103808b00ca03141d088270a6e156c2ae80d119ea33e441b898086ab336c1038065018a0474018835519c60e8420f85370ab6157483d8cf5106a33e21aac35519ba04b40958cdb040e0194017830b106603b429b855b0aba0abc83d8cf519f20e7c41ac839130120ce1aa8cdd025604b4185883319e2022c018802f098e) (ReplayFast.packedGroup 6 0x47405e84150c5633cc673846106820cec0bb8cf919ca1f44350846a85eb0fd415d8ce319b6031408e834d068e33ac672820707423bd2161c3f50576338c1558cf50346337466d80c5023a180c678808d05860bd467c834d19d6081c76e42f58586068c66e82ab19ea180c67885ed07ea0aec671817319de336c06286a1054641e467586cb068a3392161c0ed07ea0aac67a8cdb023a02f420a862b19e6339c2308341067605dc67c8ce50f9621841aa42bb855633d4161834319ca0d2c67c808b018a0cf4673862b19b601941a48ceb040e1efc4328355113e1fac3de88391d121f34076811d004a0bd466f844106ce215c4589289057633221b3c2070b6a193c328822d02da10721aac1a319ba05cc67785ed0c06232467842f599b605cc67785bd1e223324161833d19ce18ac66d834919d6081c1a18ce50116031417a42c3855633d40d18cdd025a04ac66d80c5023a00bc15b83f5058633e41b38449055e0e7c74b82070c8d0b0e1618355199205cc677938f0ce50fd60b9936119dd0d560b98f4519dd0b0e1558cf5056e05cc6778cdb004600a40128cf31f72154466f80ef03f6044c66481810b7a05cc67780c50f710ade0118029004a03c420a80ef0aa233ca155c2c319c60aac31593948557068c66e8627056e0aac1cf802f0586338c1a482af025a04ac1b3835519ca022c34b8cdb041205cc6778065018a1efc42e8ebe86ab40a43c0893085570b0c67182b70692336c104817319de16fc0d18cdd025a04ac062811d005e36843e9885d05563a5c045808d001e339467884bd07d61a5c87882af0da60ebc39642ab82e633bc35882aa856f0b0c671817319de008c014802506aa0adc07884150c5633cc6738f2f067a0aae67c83f505550ade67582b702e633bc08e8cdb06aa36843e9885d0f9a0b0c67182090b7e068c66e812b00ca03140178e9726d6003c67284bd06861a5c157874507690ade1aa817319de047466d8da10fa621741618ce3041216fc06282b719ce12d4315800f1d2d0d561618ce319b608240b98cef0b7e03141cf938f19ce33a431582bb05663324670803d00ee1e9c38c8ed110ba1a5c6b442c38d52337c1aa8ce702e633bc3528cf90d42336c0628ce90d6603ec16146b3841216fc15046a986aa339c0b98cef0d4a33e435086cf19b6009435986a905560e7c1d08f6719d51b3e0b98cef19b6047419d833f19ca33ac1d088371b411ace3528cf906aa339c0d18cdd02e633bc66d811d07b2069c359833f19d60e844c08f091b411ace1aa8ce7022a05cc67786a519f21a8466d82090b7e068c66e80c5004600943548415055633cc1d08e7919d633a4678844d1182093c0bc93728d5305cc67786a519f21a8466d82090b7e031415046a586aa339c66d820902e633bc2df81a319ba031408e802506821ac422488571d2e1a940bc839f0742337c6758451022a10f40d3824e8893068c66e8031005e022c0468ce5089233c2352c35519ce0d043588cdb041205cc67785bf018a047442b818125120b0e1618cc886ab336c104817319de16fc1aa8cc91e22337c7e18cf68c671b4495844878d420a821aac62b19b608240b98cef0b7e068c66e80c5006200bc15086a119f20d54045808d19ca33c41a384498ab21b4417c81b10a0d0d5666d80c5041205cc67785bf05eb047482a885685433f4493d84bc8347068c17a8cf90542338c66d8201011205cc67780c5023a008c014802506821ac41aa80ef26e2045408c8cc919be33cc0c0853b23fa39c43678cf486ab0bd467c8cdb040202240b98cef00ca031429b85590abe1efc6788cf510ba0d520d1c2f519f2336c100808902e633bc03280c519ce18ac24387bf10ba068c2ac855f19e233d41aac4750b7e12d20d1cce70c56336c10080c50112019424387bf11321edc74782a119c60d5467483a119d60e7c0d182f519f21dc467a86a519ca0a84671826102e633bc66d85bf05ea33e410080c5006200943b386330c6217b42f78cf10a0e13fc36182e107b210f4227844919be1d8432b851f19e51a960b98cef19b60bd467c8ce706aa0a8467183a119d61dc467a85bf0c560804062808900ca121c3df8899006218cc2f685ef19e213b63688506890f336c1508ce306aa0e8467582f519f205cc677854727090d5667381a30542338c0b98cef19b6008c014802506aa33ac24385370a763bf4077904d199222bc66f448799ce0d54675862b05ea33e466d8201011205cc67780c5023a4e2474b4355834618ac1508ce306aa05cc6778cdb004600a401285370a7603bc6798113209a33247df8cde834718ac17a8cf90542338c66d820102e633bc062811d006203b41a6834719d633941d083db1f5a0d540d185410bda33c4380850685eb0a846718cdb040205cc67780c50d42152417a86a519ce18ac27683a1090e33aa352c2f502e633bc1508ce30d42336c19d8ce50b7a3ef217ac17319de0a8467186a119b604740118029004a0bd435280f1082a18ac15580ef19e6339c1d085510a9a33ac6748cf519e211347918ef08d4b05cc67785490542338c3508cdb0402022403280c50f7a1efc729885d09da1a946738cfb180e332400a8007097a05b473546a599b60a846718ce902e633bc2a48201018a022403287bd1ca61a8415e8c6319c113b60b98cef0a92336c10080c50112))) (q (q (ReplayFast.packedGroup 6 0xcdc4ce806719920094076853705b21e2c67788b30ab615546798cf519e21c2499d883b040a082c1308cdd19d633941f5905d04ba338216cc067017e3322136c99d00ce33240128177068233cc07784150a6e15742ac855f19de33c467a8ed7011a216c7438e531f8200f467082b119c641b44c28ceb19ca1bfc82e909507d60fa485f40c7806a11e42408ced079e33c2033d35f268633dc1368cf9133a01ac0338cf302260094063854f01de33843a38cf70e160c943158f1119be1a6c12e829d1bf63a7c17e881119ca232c1a28cea84db33dc4ce806b00ce33cc0898025018e153c077862b069e3c4466f834b068e0d346718ce519d611049a18ce1100a201c13682d885670acc0d940c780ce33cc0898cf7133a3c4466f806b004a33bc06383a919f2154c077834b068e0d346718ce519d6261474f881121924dda1d4ccef00ce33cc67b870b099e42b2063c11319ee267403580250d3a1a646718cf906963a8a033c74719b60ca43158cf71e22337c0fd806719de14ec95d40678752031c7888cdf03f60ca40338cf70e2a18ac4ce806b1d9633d404084cb07ea14fc29c8cf919e23d449018ceb251e21ba1fac32900ce3742063cf1119be07ec19480670c5633dc04680c7001a33c4240855503064d6c43592091d3e16d478f829c87e715641a0937087533c4432c8cde870f14ec78b436799f21564678855f19ea11d40468069082a14dc1358ce5064e4cfc7448e87270212d21aacce70e2a18ac2ae855519f233c41aa826304d633848258ce486ab1554678855b19ea157467c862b018a4cfc9c680e180c602341968537102a3b4482c803708f20382137d38f0ab601b4031802519ce0d5426385c119b64154413879d1d361f241b3912119ba024413780ee86cf10541a48343069633ac6728cf9040e022c93e435588f233b401f848119e22d0c38a8cf685670f6420c4073a70635ac10c839f19ce18ac0628025269a33ac2208355056633a41d583a719b64d9c039907e86ab33ac672809119ba459c1ed88e112de0f1c23142b3a70635ac1cf862b07b2106441c8e7d19b509be1aa8ce719d2415466d879d1d420d9c67582b319c21e9440987c901b6081c137839f07560e9c0ba85b50b7a4d4a137c0f101b209bc1578da5270e339482690c919bd0d9e06c82b319c203c401283a9055e369412d8ecd19c90d569bc803d01e201da19ece6310a6301c00a902a867718ac74d93a085eb336c1038ee0858719ec34942aba0ce337205fc99d0c56339c20a8cf3004a01c415d88b319de336c2de905519b626743158ce7082a33cc0128071057622cc67780c1017a02fc1558cf51dfe01b4671869d26ea4dcc25b42aba0aa336c4ce862b19ce1054679802500e20aec4598cef01820adc1558ebf00da1a7467142b790b221746f487a7056e41ca15dccc919b641543158ce7067a338c19f8ceb07420d0467c869b067633944c28e630f3a1ffc6f480bd02de0ade002807885570094078841519e626743158ce71e5e33e445980ef19de1534815847519e109be0318da521663394670808b066200f473540a7a0ce409c998832280c333dc4ce84c919da3324031806f004a338c775806119e2029c67c817719ce3ec43ce8e63055633ac15b8cdf258209ba15bc62b03fa3b82155c02519ee2674037817719ce18ac1a6924119be4e14150c1ff20dd029e0308cf100de338c66484c919da33dc4ce854f0ac200942a280a701de03c48268d6f1129029e67b8ce30d361514664803f004a036437a8ceb0556339419d8ce70c5622b444a406199c633242648ced007e33dc0308cf90d36029c1508ce706763394155c9851cc61e74151d05500f10a8667b8ce30d361afc66440a7899233b401f8cf7133a153c037802501de22cc78180f119ce450403b86c30f3a217c1f94061890201bc7758cf7133a13246768cc90a9e0314012817700c2339c1418fb10f3a3a8473182a11e0613fc8a080a70d861b446728261130a3bb41708697073e0f649a385950e8644dc13483868543332467b84c919da00944ce806f02ee339c7d8879d1cc60d341a38ceb04df3394776826d8742336a0d1ccc9018203340678cf7133a0314012854b0a8633e46788061266e338c0d1834d272d068e0128cf7133a01bc2a58cf902ee339c2a18cf101821324676803f00ee1e8c3f8879d019a49047818cdf2282063432a86c30da208b4672843f088239a46754061890201bc0bb84c90a9e0b24030834b0d5e00d4781934704de09b4964913682ef0464797412d99be33240c0812d0c8e0304066806d02e735c4671412da08a009409683411dfd04b666f8cc919ce04b429b802501de05cc67187712232332409681811d8905ce7df8646825b0d2c1a68ce31f7e33aa062c03102e633bc0d18cdd025604b406285370a92151c2a08cf919ea33c430186cd0a0d03160bb82ab19ea0adc1fa82bb19c605cc6778cdb018a0a8c66f81fb1f0a0a82151c17319de0a8c67c82ab19ea3c446648cdb018a01941fa8177056e112493c8ee2854705dc1558cf502e633bc15d8ce30d420adc1fa8cdb018a0a840fd8cdf1e22278a0bbc3f50576338c0b98cef19b60314161817705ea33e435082a319d60cfc1a28ce719ca37e44c28cf31006217483a933319e2372c676417781da0fd415d8ce3055633d40b98cef19b6) (ReplayFast.packedGroup 6 0x336c00380f100ce332404580890186339466e908f10010a7e03b8cdb000e03c40338cc9022a337c0fd880119d20e7c2268173011602249a5417399b6001c08a8cdf03f603c40338cc900c6227c3ce937a80ef336c00380f100ce3324675820700ee339c08a8cdf030205cc9ca8077800e03c40338cc900c6336c675820700ee3a2474f889f0f3a0a7c67183a1083d0a7e14f8cdb19d6081c0338cc900c6001c0788077113e1e741598ced05b200dc01e8ce104c7098c00380d901aa034c0338cc9018a0abc34b8035241611e46788e6d19dd0b6666d8ceb040e019c6648063000e03c403b889f0f3a0cea159c067199200fc159407799d6336c00380d5018a022c0468003001a3394678807719c209949338ced05661e747318f01266e338a159c00701e2019c66482b700ea41349d5407799d6001c0788067199201dc17a8ce280ef001c675829f0566337c82680671992022c672800f000603c46d2869719ee1c5403b879d10a6217c9ae86f719f10ace0338cc9011233740018cdb040e001c07880c5004a06042208f991d8606f43ce81b310620f6420d429f99d60a7c67182d9056633b4062808b19ca09ac0468cf1000e03549338ce100160e7c66d820701e2019c664905505f90cee03382a319910bf60b78e5b1d850ace16c800b00060e7c66d8207000e03c40338cc90566339c08a8cdf030241fc03a42b385b2022466e808d19e2022c672800b073e336c103800700ce3324062802505fa413466f8181088205bc75687d1037a20e415942fd869e0e7c66d800701e2036c033856102360bf43e4816f02f233a41d383ab06761e943d3881310e233dc38a935b06b615ac1ac8651087e142417d825321ba36fc1f786d324021cb219dc067056e332217ec06719921e7415b42d9873e336c103800701e2019c6648063113e3a243ce87eb0f9a0bf416c82b719d90bf666d8207000e03c40338cc900c603140128cf3209a046466f8ce7077211047928cdd26de3a6216cccdb040e019c664800701e2035406980c519d20e9c1d582bb19c200f476842bb84c640ca14fccdb19d6081c00380f100ce33242738d70818f07fc83540bf8bae177460b4007800e33bc05f80c70ab64d02063c0c719d602fc14f800719de01bc0338cc9004a336c100820919ba33d40488f511a05031e45680bf85b23394049829f000e33bc03780bf018e338c1948067199218ac031802505763a240468cf10aaa03bc1a38cf905fa1a5c3c242fd818e338c2c0869b19ed0b6614f80bf018e338c1948067199218ac031808b1d120aee0338cc9067602fa15bc03f26b10a9e0fd8cde853f001c677806f017e031c671832900ce332431580250a6e0bd482a8ceb2076339414f8cf3054e33e42648ced007e01d43ce8cf71cc61a6c4c2429f853e33d405f80c719c60ca4315806719920bd4675800719de01bc29f853919f233c404a8f50854f0a7c67a80bf018e338c194862b00ce332417a8ceb000e33bc03790451ea10a7e05f80c719c60ca4315806719920bd4675800719de01bc012853d0a96150c6798cf919e20d3473d4007853e0334003429f818e338c7c280bf0652019c664862b0f1505ae0b58cda800f02fc0638ce30652019c664862b19b6001c34b829f19f21e2c2a38cf50b7a191c1d092bd0ffe398c6f4879d0b9200147d7429f80ce332405f80c719c60ca431590e2800f336c05f80c719c60ca40338cc90c56018c14f8cf90d42152424385811ca239bc44f800702da3e9214fc0bf018e338c1948067199218ac67b869d1cda33c469982bb19c903862fd81b4818f03841a58cf9017e0a7c679870d0a7e0d0c672808b069233ac19280df00da18ac0338cc9054e3384131935719de031c67a826f0d2e336c1038d22818f019c6648063018a082c9cd889f006e219c06342a78116018c01e82fd04be01dc3ce87a51d42204c8168eaf04da0d5c20986ed113d0a7e070834319ca0d2c67c80bf0c56019c6648cf70e164cdc6708e9104da1b0c365881119e23a6c8be8fb119d90386036802501c233cc73d8cf1054e0a7c67742a781c233cc03680250a9e0a9a14fc0e119e601b4012829f19ea1544153d04501dd0a7e0708cf300da33dc05f8067199200944ce80ef0aa633e434c832d267e39b2070c06d017e0d3c0338cc9004a33dc4ce80ef01c20d54677880d19f20d9c2af8559055e33d4678839f267e336c2df83e52176001442e87a726b103860338cc919ee02fc31580c5053e33bc357855b0aaa33e467a8cf1054e4cfc070429f8d2e14dc0338cc9017e1c543158025101a33e42af85590df633d46788ed710b63a1c42e881310d61e9c9ad88cd00f6194466f817904ae10fc943835d19ca0bec705426d864e4d5205fcce719ee20cc05f899d004a1a6c34e8cf919de0d0452c40bf80ce3324136806d00de336c05f8ce319de0adc14f8965074233ac67482bd19c2097401e80770f3a214c731833d053a33e406786aa853f09b40338cc900da338c05f839f053e338415e8ce8853f0a7c01e8e58856f09b416c806f00da1adc0338cc919de336c3b88cf50a8e3afc9c082090eda216415b86b910fe05e479986310ca223c216cc067199201b467180bf19d60cd417a42bb930a398c9d1426d906609b467c899d00ce009416c8ee701de339415d89851cc61e74033922685b3)) (q (ReplayFast.packedGroup 6 0xf3e02a80b0877f1b6c190855913e90ee631d81a4806700cc17882f7068e42d21d7c3eb0c010e761e6839c875b0bac1fd832087574afc75b43a9a49245b44e1890523550e9e20291f507350e863ad8534867b0d743988ca5067a1cd48c38bce86cf10240f7435d8e6a1ccc19e8eb9178e1cc48c38c8c86af1d743af863e86ab10147fd4343880a0a141df433d86aa0cf41a18357194d0d6e2168f7286af0d5c30d86df0dca31521abc77f0e061c1439987350dbe27744ed8c8f17a618f47b9843b133e03ba1aac3430e6232b436f833c86871ccc39887350df21c0437f89d9195e2f4465289d5191a18f43bf8f73087603bc1a186e518a6186c33543438e6215ec3728c52867b0294654433b806200840af4337826a04dc54d430b861604d409b8a9e86172b4c0998b84855f42ac15785e10bc631b217ec09500da0d2c8a942f58a9a148428142d994fe31f215dc0950aae417a157d0ab055e3262159c57717c50abe85585df18e90aae1fb8466854f0834969429d853a2a1453685d114f10a8e10a9178853f0a7c68f818b199d0a7e0c2817f19990a7614e91c514c90a762ee8a628537295c52d85dd14c109be391872b076909b63c38403133509ae043832705fe3932131cb9f0d7a2e8a12ec79d256d07b66928cd48347128c9564173880e3f920b7d105180105ae3718b24825b048c73040c585d61b6a061c4f70db5029e05780d9021a382417940a38eb614b42998077821a02ba039c3fd1f05019e1448d8e80c30d34831403d80d647ba01bc5250a09009620184688017040c7bb400780160184671800719d60cac9ca400780c2338c9c78025073e01846718cdb00ce332401e8cdf0302002c067800701e2339c08d832d064e00dc67c8ce519de33dc6d2932d0d2e1ab46788d2b1a0e4d12012c06119c6336c0338cc9007a337c0c0800b000e03c4062802500ee339c193832b19ca33ac135807b00e61e747678cdc80ef0184671800b19b6001c03b8ce51a124ca203bc07719d601846718cdb00ce332401e8cdf0302001c07880c5004a09ac0398cdd269e3b0203bc007023233cc0308ce319b6019c664803d19be060400580cf019603c49a780750f3a4e4c6b3407387d6419c81381bb0c2e028a030cce900160cd4675833719f2001c06a8eeb19e6336c0338cc9007a337c0c080f100c2338476187a710e233dc3b88e6719e901860058329057a339a01ec00b000e0454673832b19d60c9c672832d19f20ca467180cf006e33bc01e879d26c24dfa01ec007022a339c005832919c64d949bc403780160cac675832719ca0cb467c832919c64d346da400b800e03c40338cc9001600dc826853d0a7e01dc67a8cf919c60bd432340378016019c05380070236337c01b8cef00c24de466d8067199206040538ce700e6001c07880d9004a3b0c3ce87a51d42204c0618ce5219200f467540c38f4a204c3ce885f014e339c039800b006e33bc00380f11b4a36d434b8cf919ee1c2c1ac82fb1c161b0c37940a78016033466d800701e203640338cc9004a046408a936d19e6337c67c853d00ee060467a8ce30ee235c4675407380160e7c0398ce3019a336c00380f100ce332482a880080e70e7c01b8cef019a336c00380f100ce332499b8ce100ee33cc826811919be060417e8e7d00e640dc4098cf7014e33e409681a319e9029e003807719e60464673904d19be00dc677870b0a96232c67a85f919d501de01b8cef00ce332429e853f19ea33e4357826e806f336c00380670a7615242a38cf3209a33e40968cf4801b0ddc59d400b89ce336c01b82a7006e0b643d288130f3a214c66d820919ea080466e8077001a338c005817319ce001c062904d01860eb41d7816b19de05bc67081ed19ca09ac05341ed800e03c4701826c82df001c8268cdb01aa034c06282bb24b233b20b5c007209a336c1048cf5040233740338cc904de3eec18540c3800e00dc16c879d1d42336c1008cdd00ee0034671800b02e6339c07880d900ce332406280250186339401e93788187419c1209028807b097c766403780ee0034671800b02e6339c66d800701e2019c66480631cd600dc002803f007a39c46768ce1073e098a005ccdb000e03c406c806719920314012808b011a02240618003001633946788cdd00ea09ac1f590670f3a409c0dd87c90bfa05bc051844b1e69003603b8cdb000e03c406c80671992031401281ed19c20974151879d0f463a8473187f105360e7c674800d053e339c7668ce502d610fc2278cdf03f63a6472e81bd01120aaa0b5c067199200940f68ce104ba001c07880d900ee0a8c3ce8e6305360e7c0068ea1053e339c7668ce5053a336c15790291a5a080466e400d99b607b4670825d05461e74731829b19d201dc00380f100ce3324031818102d6337c44f844f00190a8e0f68ce100ce332401e82a283db019c664905503d900360458089001a339466e908f053507b600380f1053e339c159843f03da0b62159c29f19ce01dc66d800700ce332415782b3041207ec67a8cdf209a0b643ce87a71cc621c419d8cef26924cd219dc00719b607ec66f904d041233d41008cdd00ee036c06a80d300ce33240628fbb067633b47018d408677017c23c803504b609a414e85c30d2e3c9a16cc00701e2019c03d8cc88567001c07880671992018c44f86a6855f) (q (ReplayFast.packedGroup 6 0x1d747f08bf104461b1c3a7870f21e610a4967470f873e0fec200875d0e1e189c78d90808e1f1d7c20083fb080a10240c4832f0e1e196c4508845153a111a387c409080a0fec387894e8d8f06241ab83fb0eba100420284090ebe0cbc5f88223073e230c462889d108a38b4223840d259e1d0c23086270cb61c4c4a7432f82622aa45aa813b1fc22f820c4c35708121014200818916460cbc0c4837302621d7c20084050e6a3f845b186c7117a1d3c35e806718391b1e3aa838b0dbe1b9413b8c1f181e0f7625282c2865f0d5c2008409031204c4202875f1fc22c8c61042618ebe4b420c4c40f06e61cd409883570b6a10243af82fb1fc20f744148da725260624222908b108220f40bf8803104a1f2c1d18e8f065e098416e86df0d8e1c7c2d186450fa2067463c47d188122b4a0c4c40f07ba20a4949874d031206fc50c8219026243ca1eec40f06e61cd4411883f117a0e8c1d2844508861d3c7d1810106521f44409871106b10d5e1fd84010ebe1d741ab89e2871b1cd420783731d6a0e3471c88170eaa2084749883f23524a4c2228443065234040918183020205c41ee87d10d7a3a0a54ec711129d278e3a1863d0eee424410784608abb1d7c3ae854f1c890d5e4f183570e961d7c3ae863d0eee3ae424290910872267c828892b0b8e3774960855d1cf62a72557c6df0dc22de2551cb971c762a8254ec6db1b761c1a542c6df04c529fe3708bec94cb00c40108166948f0064011806b148d24be49791db08f24b12531c19d12d304ec4b44295833a0a546fb4a0d941a1fba530c5cd2402172a504c0df23b6282252ccb49154604ec5d44a4782ce065a143c27d050e00d2506c7cd100528263a58e65152527a64f48965145927a6099813516ad1fe628c85390ff1278e20484010ebe1d7431e899f0cde093c4eec20f259d276e313908093b304c4480499b9c26266a4eace3f2005266e5778df716d9261620792929303310c36f8c4492df1ca41c091b492db178490e4969a47a12f24b2c965155604dc5064965827604cc523494f929a2fd247ac8f504c52536558813b16b923d6557813b17e50cd6055815e86630cd41988d7a8f9f0c9c74246458c8a165447a43dda5260f7440187cf130924c6325904e8b0316043064913825606e2484c14502a600d2403c1f9100d1bce30986f28ddb045c376462b83f218aa20ec3d10839238601f844c9193151c75f48c7820642f2460c4f3252122de07b92989167022c96348b184223dd2457c53f1df122b60f9896c906703a4419419f8406067a44bc5411a85225628590cc8deb1e1c37a487d8a763d2a1aec65106b90fce04a83f290df04647b544ef8c2213ba432c3c125b11a0634092ca90bf00e495b485b82fe497241dc5b924b520e60df90a28b931dfc2e443e583ba0f921f4c1cf07d11a1608692ee880f10d43424147880e051a41bc381076d20d630e921e906710bc8de48318c2a47ea3c6c61b0f1920be1fb8e16904f19248ae445d88ba481a40ac1091f8d2046084909a8547180c151480d80b638d2403c0f5262120160af816300ba2c4a401c201254d200617f92a883b7084c81d40e1842a04940ed80e08fff180c6f147b9868e1b447ee47b58e464342169c20b05a51b3630d85771e59098e5d18263173234a45d286cd0bba2e0a366c7b517163d3c36647b59a522e9413185d717311e461e085c088db100c1b4824108d917063c085c08ea3136c79384d884c7098c5d2875104c61ce45d2478b8f0e1874201901f04d91e1615482ad0e0d1db630d8eb68d9f1d141be918a84c727a43678639172618f45c585870e661dfc5d1862704c61d3c45e88870be61b945bb861b1fde371c5ad819d15391d9e893897884c7019c1314747894a43ea367c77f0d9d1c664fb87271c851bde2bb912e8deb187497b46f3962645f441746d38c3219aa367c6cf0da62da45d186e712522bd2369c6cf0cde08645d186d321de1ddc2358ba50e8a098c3738b511d6e2bd41fd8fed081e2d6a369c6cf0cd619bc4cf894d129e1bb4369915717491b4e4a7894d0d9e267c337866b0dda1dcc39789310da6098c75346ed8aa60182369c6cf1fae19ba367cba30c361b363728b768d7f3dcc0308eb88d7310041b1913e897b04ec0e3429981e600e403a879d0f92214c04380630412151c83985bf1cd6004c0ba829909791ace27b92d70b3a058402e805512251ac608a8256871f0dc41c741819aee353c0c08cd68d5f067410d840f1c763fcc94945c18b821dda356c40d2525091e12386728d570dcc45b46a98c8a439a352c045091e4a0c04e46a181861c9c93a467386d211b2323c6e5134918fe0fd82288c630624795462b830e49822fdc72907020dfc8da45f9826604dc55940a78cf6030c161891304ca015c18880a68b931d0432087030ee5170e25286948b831e04233846524721dd22c0c1b303720854303450581b2456a273c787126912de2f2887b10fa214c3f784b5019a030411444878a8e19542dc84b525f21792235c7410eed118678c8776889f153427f444da1423a74786444983121e4c72b8f2a888304843e141f183e201540f74429841e095406c843c883f04a4895441d848e38f220dc3c7055210a41d844198d1a3d9433e9134882b270c148869287eb1014148890887df04940da43e9824a08340da43e58212) (ReplayFast.packedGroup 6 0x1d743a191ad1c62266c44443df87be10463ae873c87bf0d5c3228405081204e41fd84010ebe0f7c5d38b5f15422e5c0ce8b6d173a088c208889b0cb615842b38b7b1e9e2e1c2c28937012e1d8a208cb5f15422e5c0ce8b6d173a088c3f18887154638c40988fe1170d0f7e202840106ae189c3ae81390c8a2e5c5ce87430eee10342048aa116da088c81a840507f62d7c2048aa1033a20a444383df07c21c7416885f709ba1b247948262874708540db4337905a1f9c44584bd0caa38c2197d23d1345087e7128e271309082e2c28e311fa6169c31486c90a22012c4fc41cb92c643d42068cab234e46ba0b7c40f0f36261209cc75f2636087c09c816f041637dc40e87e703961914204833713460cba19bc1cb08121774144883c865f1d742ee8df70eaa20fc40e889d159a088c716911b081a1d0c3bb86270cb61c4c63c420b8c8a100420481cb043e05bc09c875f2636177460c8df7103a1f9c40b8e931c321774559819d1c763f7c38786550be9072e10f816f06e204e41ab8645081210043af82fb065e30ac55a898d2636067460d8585066e2ec46fb8a63102e207470c8e930fce21e47e985f307be072c2d385430416105c07a8fa8866f10041ab816f131e009c10f81390fa230bc3988371080238e435e8c32865f0d5c013821f02de0dc409c86450b6a0bec1978337033a274c19e8e39071a2f3c3e88ca50d7a32a219bc21f027205bc6fb881d10f20d5c32284090ebe2b7c98d8acf0b0a169c24590fa865f087c09c816f1bee205c7498e1906e20d5c204875f0eba0f7c4c2840d066e0cbc553931b0e961ddc56786271c610cde10f813902de37dc40b8e9306e20f7c206898506ae009c322875f13a62f3c98d8c770bc2488c53d896f078e279a197c21f027205bc6fb88171d260dc41ef840d103a1f9c70c875d0396025c197851513b617d2197c21f027205bc6fb88171d260dc41ef840d1c320d5c322875f0eba4c6c1978c410b0a1d0c8d7432f8ebe129420c416f87f60d5c1978c0302de1b9480a8be8865f0fec13085dd0e8e35345f286e117e50ca66dd845a84c31d7c98d421f86ae10141fd875f043e2d642ee931b16ad087e13083570c8a101409c832f1722067410f8b810b0a0ca43f088730396169c28d874716e90ca6202864506ae1004130832f16ce087c5c88b810b0a067470c8e930be626143138b4f125616644a480270751087e13083570c8a10141978b91033a25242008b67004e0cdc0bc81390b6a1d7c17d85a10b1a3f840a285ab02a61044286821f0bf2208c41f88bd08861ab44978b4f0e6a0dcc1d1874f06521c442f2835910262202356c949004e270a2fcc829110e4a4c1ef8b4f0e3a427c495450d9c6638ea208c949004e103420785f9169d0cbe3af931b0c8a10142088357065d10461308405080204e43ae8411044614342ee8b628a1b1d742008405027209842088655044614342c687430802101449d83370ebe3f8449c85ab081a17e41fd928b244624222fcc1530b1a1d2c962892f08f21ca44ea89088a1b16343af83370b563f840a98401080a24ec49c87430b9611e44848e3f0a1a2d2c8ed91b08a1b10042028261033a04e4949882d0fce222c0e585f50a2a2d82208c19d1c761f843f487e71c323a4c45088430bba10445b1850d0c4e4aac5a587430d5a1dda286c5f50cb614345b04411833a1114223840d0826104484086270bea196c046850d0a72041438989511da50cde13083570c8a1014200813907f61d7419b8a2d11b2236c51b8a39145e067411190f50fc21fa43f38e191142210c2228447081a104c20887430eee189c2fa865b0a1a14e408287131da50cde202835707f60cdc2f18b58866f09841ab8645080a100409c875d0bc62d9c5c8821b0d5e067471d8b4f0fca1f843f3874b117e38644218445088e10343bb86270be61c5c3a78711173509861ab840508121d7c54d85dd26362a620c4c913036e084c4f341398bf210142048357027209840c483370bc628ca2fcc40508120d5c09c826103120cdc3a68a3c866f2e0419b8a38831327640c4432f972217745bf4189827206242028261169a0d5c2ee8b4e827304c43af8fe10802102409c8189026217e41978baf12022932387c4dd05a21b247948c1e865f1004204813906ae1014591413985121fe409d875f02623f840c483571b1e0cbc5de8bbf0272088c41f88bd088e1d3c3888bc2865f1fe4099813b0ebe04c47f08409108104e641487e30ff204e409d864506ae1d7c0988fe1065e0dc40c483fb08021d7417d8bbd1776256c111819d0d8e07241f1840d0822104c04b82d1259e1d0c18e8461069e189c3878446908304c46a687471202478450a482592ee32223fcc4090ebe04c47f081890ff220944808aa4907b2b4c36f86e515a20f7455e48258ff20d5c2048131031217744808aa68ff30d5c204875f02623f843fc85dd22051fe656785e3141d1f4691189110cf247ca387c223107e210c3f18887113a3f542fa865b01f21fe2363c9e5088910a63a58776865f1d7c1fd840508120d5c0c481311fc229642148b57120225920c4c357081210141fd8189065e10a62ee8aad02762d62197c75f07f610240c48131065e3f84555432f8ebe0fec2028409031204c41978fe113d10cbe3af840107f610142048189065e1cd41cf813106ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f672d880286eb0f340f64299880a1cfa12cc29904b2257c1b6896b12ce0dd42bb85b686eb01bc03584d30ba6257425185b686db0f540f64259853216d412c4299804e0a644af8d3912ba34a42ee896a8533009c2eb8d2912d50966488895e844b0a2c16541ed80de01ac0f6822504b20a64269857711f61b94472429983da089423584a711d109660f6846b044a23a469c875703da089447e80270bae23b2112c2590532009c235836d214e0a641b6802708d6038c06a806f00da01ac2e391a51046189c10c82550262053449f82250b961ed44ae8e25103a227426c85610cb50db607180d500d6208c0cc814f04a90a661ba8299087a01ac0cc882302620db221ec82302aa186498d894285330dd423589a710860a621bac06b033208fc2e2837500de01ac2de85bb1b363d7c26c437586ea01bc03584771ebe1a7a1bac46b105a039406a893f06ea257421e887310ee103c23b891312e117160358199047e208c098838906da291a23bc06f1aaa16e46ac436d905a0864036847707621d1420683b7088a0db4811447788ee1714037806b0d3f129c26945c58aee259c2dbc6e512b111de41682191101096623581ed0eae01bc036806b1372208c0cc813102aa053c10c895504b219442e289cf0e2625ac1b787371c4a205c3cc840d10ee35546678d4f0b7216dc2f589470e3e21ec7af869f08ee214c4558d568f3304c441687570f3225aa389c14f121e05544aa813101c601b43da8d1b1a1625fc9398df71c2a27822e2c06b0332208c0a787bb04b111ae0f68757105a01bc035871308d6255447e85c51112208c0cc8131043222fc2c2858313c2273c31a85c6917f111441f88750b4e122c50386e71a3224ca444c75708d61c4c4aa81ed11fa01ac8ff875708d607b447e825923491716071806d081a0ec44b5840f12fe483c1fc90cf029a0fbc2e289cf11121744013488981c6008c1d5446b83da177423588bf004d11ae2ee80270b42236c2e98299904622240a6806b033220b4071806f00460a64206892f0b8e27b420789750efe431c3bc846b219e435439192bf07de34cc303492f881a20b407280d511ce257c207897512273e7486748e7881a3dca14cc1ed00de01b4035843d1aa2364c6bf8cd925ca13646898f5f0532365a21ec0e501c610f41fc88e6922318f44f648e780de01ac33084d891b7177401385a106ea2222461c40f08891c4e0f6875700d61c4c09888c3032e4272461c131118523660ff82289187208c47e88bf8ba620f44764713871216840f68713117e177401388890ba623b2444c06b111122fe389875703da0e242d0806b139e23f40cc8a47047e4932389c82d0eae07b41c485a100de01b403590510c4e229c47e8199148e086411f8027044a172c3da896b1c4a20743aa889d107e196c2238713140d229e82888a18bba18f4013488991120662440c06d00d622020f6c17901c6035403581ed053e095c12781e11137077c75b488b8bc2176c4d34889847e291a440d26f223921de037806d0b7a4a12439c8730b7a3542439c06f00da4a146ae484380da1ed4037863d1ff10dd63a28374905b264c037806b09ae12944164841894e3d9241ec63d20a120b637289828b8310c42e0424787a2091a411c06b032d1fe636a86db068e4a823f4c1270b5220323f2d1cb164a174c58d47e1a1e20c6a3e8c09122111e6e30b81eb0efa06ea3b1cdc10879003e502800f1b2117fe2ff855724011cf69cc81708543195c150471d8a9212ea1f6c3fb07d91c5e6d585b08b2f165c919429d855e0a72388c9090b5d1c3e387864e8927169402484928b3b1cb42cdc59d0b3600d2387c77f0ee91abe29f870d0ad90dae08a845106d51ab633a82110cd51a263bf90c7248619ba314c67b21fd046e124811a8bf336b465f8ca30ba2322a2fac68905d21b5a18fc3fb05d60c7a2ccc40511cd159e2e991dc8a2315644f5450d820a229a25ec09321b510a62dd8802854314e408182a11db5105e21383f707d9104e1858a17027628ea208c5bd1b050f7e2de90ba86af37ac4014187807603ec0c38074865f022c1938e8884eb225c77490ba804b1e04213802484c30bac69341738e5616442c9828302e509762ac897c843f1d1431c90c6841740642d9888d0397164c0af418985d21a2413a41398822102409c818915d604e4208840903121b943a38ac883130d5c09c86450822105c1ef83fb031230143af81cb2636320a0e5ccab033a1d742d0813b248e087c40b881d17b2386474987e70e96072a0c4c645082204e40c48d4d0e8e32d43708c58831306240ce841102720fec3a38bef0dc23534606418987be062409d8417044604e4322841107f61d7425e87e50fc21f9c70988771c323a4c4218e25088a103412e8e310c4e082c2148bac84170e3c1058fde84bb491c5ff4189882e088c09c864508220f7c1fd826118f62fdc0ce832f07f610243228139082229b4200841717ee14341e38189073e0f7c1ab85b50eba1b1c6b28d450826277412a810f021205d46688d050f9200e412e450d82de2f12197c133065d105e09c835708021d7420b873d1869105e322840102721d7420b873d1859105e09c8401082230f42008139082e104461186df0dca30ec60a867b2601105e3ae873d080204e417d8b0d07be102455d819d0b42101419b8963081a) (ReplayFast.packedGroup 6 0xea2117c007045d051e00381468fcf001c9054423800e108a3d8c00723dd1e6e00391f48f33001c8ed4791800e3c0a1c1c00707051cfe003919a8e6f001c468471f800e2412389c007122d1b6600390608d9f001c81d46bb800e419234fc0071f9908ce00382328d03001c7dc465b800e3d42323c0071ea50a0e003828281df001c0774623800e36c201ac007006917fe0038daa8b8b10cc7b945b186ee0f3480e452b878e1b3a235c0070efe474a22ac3f91d6d0f5631c927323be182a1e9cf910c150ef63a283bc87970534690434585f24ac41a28774877b001c21687908757016476a4375855a1a0216dcb2d0da90af696a85cd1d6108f639192010bfe3da2112c2eb22e203120f7c4b10a5616c20d8c3cd1bcd06be0d783eb24e906be27b87710db105f64c890e10e4e185427b80c3253a182a0b6c0070b3649ac01a40e7800e18e446e868901cb18e481740e3800e372206ac4350e021dd204dc3f7229206c40d783aa81330f44231406f8c72393a036c007011e4c9401a8dab00d71274720402787ca07740af8edf02c5008e1f581b68033010c181825f01361ec416d400781ca001c1e98757000f039400c823d004e008c0038165079201b40358224800f0394003840303de0d8c07180d5004600640378099057a039c0598fa703ea3f9c3cd40e78132039400381ef0c46115204cc06f01ca07bc1b1823d02fa249a037c0e5000e09140f7809901ce01bc03584a520ee136204cc06f00d6135a013c0e5000e100c11e806f00d618842538f7d11e2134c32e86f4800f001c37386e30dd2280480a89a0800f08f400381ef01ca0d8c49988d50bc234e448e400783de03941b18007004e026437385db1241026600380270bb6272a013c23d03de03941b18926800f0064011823d004e057c47880d503de03941b180af11fa24cc48789550266001c04c89a50c36170c0f780e5057a11640be402781ca3fa41de823d004600640b085a101ca0f2406a81ef06c602bc037806b004e23f4499890f139e25ac0b68d55199e33f401c885f01321e7c4d287f50946354c1a9c471091d009e11e80230032058407283c903de0d8c49385e307aa009a11ec37501ca01ac011801907a24684411823d06a6059a1bac0e500da01ac1e5822483df07bc072806d00d60f4416641ef86ea01bc03584d711fa07bc25389b883df17140f785df004d0dd62e2837501aa01bc03584d701ce11aa1bac353107a0dd22eac7811b85172e14883228b8b01bc03584d88b6f1e1c2018e8c888f04cc71c43d587aa03943c3802300324c6430c89fc87ab0394035824b03310ef607283bd1a210dd644588ed0ba623a21b6c6250ec10c7e3098ffc84b314ec25a41ef8aee44f2072c1ef01ce0354037806b09ae136425384a50afe0394694864681cb039450388fb136e3c3c2ea89ca83df07bc373825900de01ac26b84a50dce0c7c3728918863f01bc03584d7094e43e46ba888a84b3039446a8d4d11ed07be072806f00d623ec26b84a70bc226da0f6c40f2436369a0e6c1ef200a07aa072c1ed078e0734072825903da0f341ea8277063e0d4e037806b11a50c7e037806d136e26e449f92fb0d7a26bc3a08d14839b07b4036806b004600640e68353079a0b2484490fb094e0c7a1a9c1cd03da038c06a819104aa4c6410c80e504b207b4036806b136e0f544dc83530d7a0b244d7806721110d4e4dc8735105a26dc7f6874f081e23144b88845088e0d3c1a990b1136507360f683d501ca07342c189b8839b0db4072825901ce0354037806b039a0dd42db814f22ea064c11f857f09b116de39a893f136e16dc3a786bd00ce26ba2dbc82d00d622f44628755108a389422381311d2907360f690890399160e310814f1fd50d4e1a9891c86db0d3c0e6c06d00d60b220e3c409200d03960e681c7069e03942ee85d3004e08fc30e836d212226220e6c375038e07b41ea834f00da3c4c49982892599071e0f683cd038e096407281cd03da0f542d0924c839b08fc0358193026207b41ea81cc88ef1dfc3c641cd839a174c4aa41cd9c4a207443c858300de01ac2d3848b09ad071e0e381cd00de171c07380d500d618f426c84d708d712942bf41cda10a07b20e3c0e5114e272c0e389c1224e265a0e3c2590e6a20b435e874f118a211437386df1242110c4e3840f084a25d2072c25900de03942db85c5038e241c45085c6838f20b40f6806f0b96071c84490f9079a35d488f8942838f01ac037882d03da172c22384d9107e1f8c0bc81c7032611dc7af85c702760f344a141c782f201ac0988191038e07346a4846b19a5172e2d081ed00d6008c00c82190d76064a2e2c5d301c916de0f683cd01ca0d3c1b685a10032008c0b3806b032601bc26c8f5f0b8e174c4c4436d80da01ac14482c881cb09640f6836d07aa07b4416890f01ca16dc10c83cd223e25522dbc1ed0b6e0f344aa45b78b4201ac011801907120c7e0b3819281cb243c34b85a103da01ac0118019069e3c4c49983cd02ce255409d8e25103a1d543f3883f032620b448780e701ca038c06a821904aa07340e384450efe025c0cd840d081e25fc18f8c670e0e45ca1b6c36d13f616dc7898067126516de416825906da243c2d081ed00d6008c00c83cd02ce25540c9813b0432447223bc06f00d6347469e8ccb039a071c2de846b9ec6)) (q (ReplayFast.packedGroup 6 0x7e00f827d249d0a3e14781510019157693f91808983161447b447f8b2a181c8a085c688fb08e433842d38a960b4a1dbc05b00690ed61fb8884873b0854474438185160e72160c6e3163508be34186b480fb0e04146899d08fa19f4394807d04fe0ed4253822f0e8a249415a82c1076d11f6485807c876b19e426088a6870301f41b5c4a70d2901f63a2899d00fa19ec7f38f6521f245b4146836b00620e042ce83bb086638346938f290dfe129427f436b8cf611f21b2cde30ee501f603e8707045e24dc35e826f8ace244a093c61d08123ada03ec707045e1d144ce83c706d61dfc49c807d04fe020c36e859f087210cc311888d1c461a2c38f849b268e3de409388ed032501f61b5877f12720f1c383822f0e8a267404185c304de0b2c2cf8727055210cc4848623274a0d940cb8e230ea201f41e7855d06410dae23f828906d612944bc436b86d60e043a283c7076a10ec41b82a90e0e11fc1468289010608bc4bc899d1335167e3a289050eea0aa41a082cc88ff020c1e3822f0e8a26742e182cb05520a944d1826f0e4e0dac914842d087610cc9d2897900fa03bc23f81411276066223fc01d032a04bc4088f5504a90dae4ce83a884df020c1e382cb054a268c154895d133a43e4348872d095211fc137859b0b3e0dac0ca4365859e0dac0cc407d86ca01f4167470780ce1d9a344cd271e521bfc27f441b93021b944124237846e1904344422f8ff208bc20d828b1319106e3fc85c312e208bc2e187f9155e098a1c4c98312bd08be11784a71e9e3d944e7422f871245343fc822f0e0e08d616c86bd11a508be4ce83c7010624040cc91bf046a12a424d88bf11b61aec117895d26421a2c8f84235a37e020c1e38199120208d420d84db022e15fc2e189b312ca10ec12a47079ee63ae421c91bf0e0d27364ba89cd1981273e87d89789397406434a85910b2625aa4a5c4a70106252c49249c78dce2bca4e1c6e916f127063718af69373050c450499b8f22266a4dbc4a512e926ce1e392290d1926be59586e9189d269e30e87871c1d26962cd860693472674394838113431c7c348499b89aa49fc241932f0a5e036c05749978dbe32124c9c6df150d263e54586e10b86297a4c6c2630dbe36a24c4c6bd13071b7c3738b3c92ff2a2c3718a2892ef1af44bac6df0dca31824b8c34312f125be52f86e11515234e9738c810bc629aa3fcc74b133a19ec7f38f6512b643e48b6847d92d62344469847d06fa1fe24b5c28d04fe00d24b3c129244125964ce805b028225524afccc10dc62cfa1fad0771c3a15fa0a5c14b07e919c631d867092bb020c1e382ce92b719ec8f849598bba174c624495591421a32388c4a70e2125462ee85d318921b8464a40bf817e30942e98c1a929f2b5c5674949952a1ba45614711a45a267434687270cfe1c424a3c4ab201e390a4a1c49f0d191cde34a849f0e6d24fe91684ab03461a3433f88e49277036c075825492731d1421d86430eed24de49b8c6f0bb6299a49bc5e10ba629ca499c5e30bae29ca3d8c4990f6124be3088760924f007405944679a2e155c49041f183e202cc95142318462119a490c58f0c2618362c081250c192476910928109b524662c7872c914f17fc45346bf887203ba0a5c15d029512b630f84ad0b5a16ac24e88e4895b187c2c885ff11ca12b42d944c3898628cc2ed8b7c8987174c2f08a34883b085c077441b933a1afa11ac3c1133a020c20d841d033208d407784c30b8e1a0471149179236157c86b491398e6178453b49119222325c2ed8a829223178c2eb8a76921f052440646bf878e020c0cc8249237e1afa47ec63d0d11052e0a580348dbb0f0436e4369849a0f041b48462846f1dfc11b862311f9039e30880e68557108415546898efe1a22484c77f0c3a11ac11b86228e0b05643d844f98c6e181c27790d909f213ec8a347038e0a1c0c0774673849a19ca483c12502c1221621188728ceb3894131417b82f6464204cc24b013107ce30d867482b707cc0ad478b827638e237ec61b24891bd612284e30f161bd237dc6fb0dfa03ba11bc643046d17de44285f6920b4acc3ba4247848e170247ed2e301dd1a26344877291f7182440248f7833a36da478c35f06ca03ba476c779041e3e0241ac0db01d6093a337c64b01dd09d62f7827481bb10b406e8430877b100c1de460183764a8a0e3d1551c4a09dc0b9c1311a4245640e3415b8c42056c0b985ac839b188441a881b029e08fc8ce86750cde016429486010399222e1b4888a91d33e6c0da83851c21026e31c809a88d7187423547e9a25a14ba003c0070fd11c5e0038716897b001c25e47d1800e1f422e0c0070b811676003859c8b37001c2cd4689800e1a222cbc0070b2d1c460038710901b001c4064173800e05ca143c007050d2396003890891b7001c50446bf800e1afa376c0070dd9076e00381da8f17001c3c543f5800e0fd22fdc0070bf50e9e00383a6882b001c20a42bb800e0aea20fc007083d1a0e003868291ab001c73d48d3800e40ca468c00724cd05de003817680c3001c03048bf800e2a4a455c0072615229e00391f69143001c4e1489d800e448a445c0071df5222600392ae9103001c9464877800e49b2439c007234510c600384309087001c91d483d800e39e2416c00724e10e5e00383969047001c91c43a9800e) (ReplayFast.packedGroup 6 0x1d343718a2282b305640b5c157028e17840b582c10dc60cd4370861b161d0b062f085e3058105ae2f0816a866b247c416416b8bb61b8c58c4157828e055c4984159828e1b8c50e4157828e176c2f181570c324c6c0a385db0dc61b7c595415782d63d3c5884147828e1b843a386df14bd051e0ab8291066a05642f085db080a051c39a80e30e9e231442283a506e6111c00689bf0826242a223c6e10eda2f921d2c2910dc2170c607433582b221cc0ab415982ae0564370891312d905660ab814b8522052a0abc14701c605640ab8335074a1b843a38a30874b1cd43a788bd0eaa0dbc97d8e2504ee0e9437089bd0b86295a1d2ca0f1b1e168c33b8a12866b0e94370833514610e9639a80e305370dbc71c81312631055e0ac874d028e1cd4071874f117a1d5414d8a1902ae26f44ae429b92ae187c4af4159828e1cd407185e105361a443a788bd0eaa056430d86e1157a183c5b741598bb617840ac83a5128220b21d2c5db0bc2056439a836f1c7223ac41641598e6a2df40ac8aca8537178c2f081470e6a038c14d8acf02b22e0214dc5e3028e1cd4071874f117a1d54471861f0dc22dd43078ac082b30dbc2234147828e10240718159074a253c14d861d0f06258441684c292c3038c0ac83a50e6a1d3c45e8755118a21140e3895f8dbe258214dc29b146625762ee8a3885371cd43a788c5108a22f43aa874d038e1b8414d48fd8bfe1cac47e82e7052e44c41f6495792ae4c6c8bd49578e6a1d3c45e87551c4a04c47f543a58812056439a80e30e9e22f43aa88c5108a253c82b85e30bc22e040e386e112d90dce39a874f117620841b9840f074a060c7f6494f8e6a038c3a788bd0eaa1024310905711c523a6140869291c74c6c7f5916f22f505660ac88e30e9a23a45268a550bba24e452848e982b2294c6af86e5149505662f0911325b60a2498b84a711d105260ac81491141172e39190c6882704e436e8f730eda036c20683cf08860d3c2e5430b88260c2c53549438dbe29fa49dc6df0dc62c2a49cc61d105919be326866e92631b7c4bf49218dbe25ca489c28b0b85051e14588f3028d242e36f8c72828f20740a34909820605ea0abc6df14d5051e0ab814691b71b7c46d46d38aee40643ae8fcb26a21b4a47ec5ff05ce33fa474c2890e0b18843499251162a19f438248c1964e1b9c64e48b1944e1b9c54548ab94ba1b945454891a42e2c120a5c8f3245a488c34a84b1029521ce202901a8b9f03cc2e7447d8c2211f2416c74311f9037621380dc8d5f0414357480181e620022d4c55722c1131608184c4842716a44b340238426008a112c3fb04491f0e3a189308f3718544604117822e22c2383c77f12711b5e33e8942877f0efc36b46b38a724c8a135c6150d65014e07b826a807b014c01e464b9ffe20b2203c0e9080d173e0228f6e8b4f0814448444180763eaa0c5c18b0881002e0ff800a898b14ec7a6446783161f0a20ac8f308290fc61f888aa86bf46644394321929e17742eb8aca85f30c8c190835f05f105a6490850101d605a4233415d8b3240740ae872b00d61e6a017c3cd0f3600ba167c28906c60b3a218cf5d0c9610c21cbc2450c3a3e9c09292a2871301c416540e381c61af438389cd0e8e0e2218ec71f0829038e262831d0b06169c07187470b9d038e2c18574805f0e5c01780e2848f1e043a18246863b267426283990639236e3708c12911b055416a48798aee23a22d3c4c50b4e0c744ce882502820ea2412c23f21e5169e262899d07330a2c40e83cd0732050c1d444c58b4e131431084a72021131646985a704de1874242c4c509092076394837906f61c7c8dc4683862a40922d3c31d0516170c34185a70bc2106a341c4a71b9d169e18e828b131d135640e8bc2863b169c131831d0dbe169c26a8e2f170a178451d431d8b4e098c18e888d094a2aba2d3c4d51c5e1c1c2d386bd132e1af42f08993063a223435e89b68b4f169c86187470835169e2d386830bc21d1c4bf481d8bc22912341c5a70bc225ba2d3c4d50e0e0c74711888d11b61a0c2d38ae9094a255a341c31d111a129441245a7891604ec4de881d10f2169c2c284a522821a0c7ca88f798ae1b8465948db863a223403e8bdf094a25ca45fc78704961e323b3c74101cd135646d87670d7a0c7445f84d512e9236e3b386bd117e1b7c46d48e9894a223245fd1270ece1af445f897491b732142ee8cb8917f019c4bc4567917e159c5de48bf8bba175c5dc4767863a1d9c45f84d5894e3d3c30f91270f1214d493f84d50e8e1e5245fc767110b129c4e747678aea449c3a388be8aeb106c2ee8766898b15d426286dc863b22144a388850aee449c18e88bf9312173e2e788a7a186177459c4885863a25e23f0c5dd0ba62e2218ec7e1063920de5c685db14751fe65e685db14891f8687d868521ed1d9e62e86e119790c76348831c8ea32e6c2eb8b8c863b1d1c18e45cf9912177465e431d80fa1d344ce806721f643e4144868509921c8418e835f1f3e173c3bf8623120a085c3b945cfa0ee15442e789771b591b767b9897b1d71131626290868d6b2e6c2ee8b848d23129c87d431d863a36949664683883627342e986bd0cf3313c3708ca0866b128c30f8e43034640342c88593066a44d2338c6b70d6a13248eb459f8bba175c63845678ba62f2213ec7e10591))) (q (q (ReplayFast.packedGroup 6 0xc1c373814d1f8a2ba44de911718fd05360718b11222e2b120a1cb370bba0dec58f40ab961230c42ee8c1f1f8a4852017c40f1b4e0c04221400d828e00340558405005d02ae006814d05f602fc39a814701c6098c1b781cd028638e4055804706aa23d2023c7350e9e231442288bd10524bec1b78e39008e103c6d387cf088502ae39a80bf01c6050c3a788c5108a22f43f1826325f609dc1b78e39028e00340e68151027631fc7169117081a103c1a78bf307f60c8c04b80ab07323f520a8c0bf029a051c00681cd15a217745704143828e02fc0068263029a07341b7873501c62adc3c58c1e801b02fc39a814701c607243a788bd118a20a44228151080a23cc148914f02b22fac147800d0532050c173831c82b302fc39a81c901c61d3c45e81511052101446288450522453c3728c0b028e16c40a8406f8c2201ba0a8c0e3017e098c39a874f117a1d540ac8151137a106a0a8c0bf029a1cd4071874f117a1d54131815902a21b9457441598e6a038c3a788bd0eaa02fc1318e2502624bec13b837a82a32b144de8c42829b02fc39a814701c610240a8874f117a23143aa8845029a05640e3838104c505660938147017e0564714829318b617746214293817e1b9465e814702b21774714841a829b04c40a6867482b302fc0ac8c5b0bae31320acc6e50cf2175c65e4151817e1cd40a380e302a208fc0ac81c9817e30443728c3882a302fc0a381511c52307c2ee8c3082b30f2c0ac8d2082a302fc61385d7024e30c20a5cfc509564c0c1498716817f02fc0a8814b0392186c849882c8393052c05f8f4f114e05460a580bf028e04e401780e3017e0c840a5839b06ee3d3c09c81c90dbe054435a87350e9e231442288bd10521d5497d8e2504ee453c4a641518e6a1d3c462884502a22b4c14d8bf483931b7c0e48f4f0d6a1cd43a788bd0eaa26f42ee8ae283933d3c09c86df0e6a1d3c4628845117a1f8c6408ad3170a088c97d8e2d222e09dc206834f0646025c05581c90733066c63383990e7d0e6e05f81390296051c1cd814d07010e6e190814b017e3d3c09c80e30eda1cd43a788c5108a22f43aa81c722021b7c2ee8b9a8537088c46141518e6a1d3c4628845117a20a45c08bf105364bea017c8f3070205440a18415093e00ba1c0c29107360e041ccc729220d0e0614888f307360e9c394910c864324ec05f814b06420dde09c876c864302fc0a58f4f22261b7c2ee8c3285ab1634720414b92f202fc0a3814b0e6a038c09c88db0e9e22f4462882910ea211416a888d11e60a441cc914f0dbe1b8420d8c5717da0ddc147800d1372449216ac73501c61d3c45e8755017e052c20983210e6a038c3a788bd0eaa0e0416a43218dbe1b841908aae882702fc09c905702950e66308863508fd052e4bc81470732052c20943998732104e36f85748733038c39a874f117a1d5405f8ff7070304c47128aae817f051c05f84130732111c1c08378888f10143b643cb847e0f2a1ccc15513520e620aac1550345104e4bc8147017e23cc1cc41b1851606c214dc277229d02fe0a380bf0536104c223874706f1111e11f847688271b7c3a8429b955e02fe07180bf25f609dc2e140bf817e1cd4071874f117a1d5414d86df0dc20c8620d89bd158d0a6e07180bf06421cd414d43218e6a1d3c45e87551c4a04c497d827706f60c8437089bd079b31042eb8c3e86f7129c78a85ae817f038c97d82770b861cd405f80e30e9e22f43aa8e250262051c412897901c60dec1d2c6df1b590dee39a874f117a20a497d8277118a2114204914f0eaa3894098836f1176208440d919d115a12c447e894286f3449c1b9c4a50d9a15dc2ae82b286ab0fec3b6433587fa1db2160c6df1381086e07f807483eb1f845be85d71701073698e93030959064e98e893e82af12ac18f414b82aa0f342cc40bf817e051c0a5815713160e620abc93b11e60a440ab83550e520dec16041578286174c10d414b817e052c49d40bf817e038c0ab90fd0e6a1d3c45e87550dbe2ae44de8c2082af251c46d40bf828e0e0405f814701c6055c39a88250e9e04c445e87551c4a174c5b24157a226055c3ae83fd0399055e846861d047e206c0a781f5233a12c425581930bfe488c91740bf82ae02fa16bc381028d0b061bc89a08437261c1d441578b06051e0a381571486176c2f085e317962f043dd8bd682af051c0ab821b058229a42ee8a8111f220b430d88aa8583086c0a381571e9e22aa10dc14702ae29d48ec85d7150205ae455815b8efe128c3698f5882af051c07185e10bc6055c0ad816b183e2b4463f821b11ce3fb20b5c15b02ae178c0a387bb0e6a038c3a788bd0eaa2b843078f4f04c6052c588415b82ae178c2f0814702b626d449c8c7e82b7055c0a3873501c61634310815b0b5a056613181311ba9055e2f185e10bb6051c39a80e30e9a309c64a8c7106e618643a78bf9117a1d540ab8adb0c1e1154131415782b60f5c1318e2502fe356a0a3c14702d6051c0ac81571e9e1b8451f4157828e055a0acc14702b205ae36f84d482b3178c0a381570f763d3c3708bb282af1b7c3fc4147828e055c0b581590dc61cd4071874f117a1d545058a210dc226f450f8913143505660b58157028e056416082d70dc6235c49c42d78e6a038c3a788bd10521d34515877d05ae2922160c157028e) (ReplayFast.packedGroup 6 0x4e4205439b8e0e1d141ea87731016190435f423781aa08da1cac70d24c50dfe21683c105520ec21bdc6f91d710c062c7830086d71e1c23e435d8e4e16a214cc687053101ae2c8806a84171864105424787a2091a036c05500d90b4e19c82d2835f040c9c5419588e61aca013c055004d05b60ca816c82fb06bc0be403d893200f218dc61311f64002181c4e30c3a13e418d42f9872a175c2f18a74823715f403f811a84fb0d3423441a7a61a25120cac091012a182a033c02b00ce11da017c7e7134900ae017839b060611dc204802b094e22b4382402b88ee43ec0d3802f08ee102418180250e9a126c2548fe700561e641d4868f24461c9c17c819504fa0a720d3c477004a4c4c01784090752069c8c2427d9aea46fc6ee84cb0c9a09f20cac3c7028204bc0e88194860700bc30e877f1b8a11da015c02b011e0be213ec8f104f90b8e20285d3083509ce3998731138900be1b5802f1fce106a017c27308ee0094142844306f600bc3a283fb0866460c17189050efe17746d686df074d00be2e98951060600bc1bf8817103e3864462874f0e620d7464d8ad90982312a1bfc37f0dc22dc49238abe86ff098c9238ada86f709cc23b828508860b0c1bf848b0ba60dec45e874f0e62327424fc6e518950dee3aa887506f61b945b88e37157d101626184b086ff0eb4161437b971a2fec9238adc86072f9c3708bf884e711dc012837f06f609cc469841b0bc2127a139c1390d5218943b0852b21f64c5c09c849b09520c0c3cc90f1200610e4139437b82720884161867b12b60dec202437f88ee009428384fc86f7256c33d822106f60dfc38f450792b619ec161822102721d2c2988405880a1c7a27ec77f0dba18f43e185c682931c9c0a48f7a890b03bc0f8862321b218dc24244d58cf2130e37286df189912c620d85d30cf1127e36f86e514b9121690682c9924e0b220f8c2450c3a100c0f8439b804a219423b439788424812164c2450c3a0e5c30040ab890a0e6a012c02509620b247f380ab08ee127c35c883304e5009616484771fce02ac6f983632222079401244b188ee0b247f380ab0c2e37ca24fcfe70592269c0554497850a0d3e1a789c315ed121637386e515f111fe2e486f90e823ac4072897c869f1b943738aec86771b945ba4169867605a2164c34f08ee444435c806706c63e846d282c888ef3f9c4bc4465884e0fdc3c0867b1c0e4084234445d87f60bac1df42e989ee358406182e9006a166c7e4899102561e5a1d6d30700b20eb222ac8e52001111e62b86e916650bb617683b488873f9c071441584121172178cd2713620bc4076897c868b0d1458086e5160d104e4bf86df1161101617483be85ef03a417b43ff84420f521f8c5530aa21de21bbc3f1092e0dda1eac7010dfe03ba1e5c0570d050f261e48c450dd22c821e4c6e70dca2c3a1a2c6e90dce2fb2138c27106890ee63c0842f24950e6e57f86e9176d05be1cd8c5e82af088c0b740bf82ae02fa1d3d13b18fd0cd6037833501cd0e6e2e88c5087333d94071428f851e2c5c3728b46872b32542ed8a80870320cc82d437b8b2a44da1bbcfff21aa0fc46fa82e30f2220c20d6c649035a437a142c91305090dbe2ac877285171b6c36a870120b50a161458285072a31a21aac75705390d0e344847b1e5103a61788e0d01d203b4380870f0ef50a3e37486e718d50a161aa828f068600341428fe686ab244c4bc828b85163f9a1a7cfe700190b6e3b582da866b1c8c7c9927286471b9c5a0432180ba0154159431da0162a3218dc3b901dd0c1e1378c2880671a1c019829886074c1418d42d985b22a22180c0310c2613f42c042e78e861bfc8e3428f85160a3a16bc9a9137627bc2e889d08537119415883b0853313d436d408181020b32149c08109b50a466458a8f0bbe32fa147c3c91bfa0ffc477881c830b06146a7422d845a1a6c34e8d9e845b360c34c8d8c83db0d1c17841c99af2343c1818d7a838f00c4010816083630364074825082b303ec11641558f0e19ca0a8cd9f1b1a1a746d1414d8e9614c20a3c74501cd050e25389ca821b228c3a740bf9f8a4c74255861f243244d402b8717260602bc06d810d0a0e1e22017c7070e8a1844017863901ca0f4c2ac850107aa00c40d9402f8866087a006c00d028e21e405f400d817e00340178bd70bba2f042eb8f4f179502ae006802f01562f7c05f86f715f902fe017800d176902ae017800d17ae051c0558bcb1c5217745e040ab801a00bc2eb8bd6808f4c747e289f7028a054c450402f808e1d1c0174047801a4622017c921001b003401780ab008e186c2428378808f0b5c00680bf0e6a038c131836f008e02ac97d874f1c7209dc45e81311f8a1d540a186e7218626f45744143952e04ec58f4047817e098c006802f01c602ac8bf8047066a050a055c00d12f100be00680bf01561cd40a380e3029a05443a788bd118a20a4422815503620564600802f166d05662ee90c282a3003405f917e829b003405f814d0e6a038c0e4874f117a2314414884502a22244588840f1b4e1114221822306022a5a0a8c0ab0362051a0a6c2d7015702ac05f800d04c6038c8bf804702872c143738c0a808f1cd43a788bd0eaa45544628845105207b402340ab817e0034131873501c61d3c1b78e39026222f43aa915504ee1df405581430dd2)) (q (ReplayFast.packedGroup 6 0x35f408581150222343c1a1cd7719ae0cbe01c8f0c8047044c6c3832b064e35fc6bd832f1a1e008c6c0885f066f132c66b402389d23cdc2f685ef037a008c6b6432f820e042466b8181273d0b4615b8d80855b044c6c380f10ad2143c687810b055a35f2001c1131b0e362429e82d11a1e041c08581091afa0ab466b8d770226361c078818d00c621ac4338e9b0016000c03a432382260ab46c342d18226361c6c4853d01e2021c6a780650412227c3df8867113215a4284850f1b0a17342f685bb0c590ab69ad8d8a8557335c01c81131b0e14f4974429980ca353a111cd35043f36140f7c1bd038235b4092909882e743946b641199d663dfc17d82ff1af21ee46bd411382260464166415783f6353a0aac28900cd04be41a85050fa204ba0a5c43b0f3244a2099d12f043e147487d4047864604cc0238c0913fe331436f86e5198605f46324133808e302466286e716821b7c2128cc2808f0c8c0a58299186e011c5ee840f050a04cc5d0414b853230dc0238bdd081e0a145d08ae7029632ec1118157088a067441f8cb10eaa37dc098900108f9052e5738299186e011c5ee8cc5029626140cd819d196249cc39180e6808f0cbc0aa8047081a0c8c1428ba1053230dc099ccc502661b941688c651e7220ac4148e13107e0a240b98df682ab011c2068cc515ce0a145d08155029611dc6584047808e0aac0f782d11a4d0aae023880b0efe1d743ad87450ef60c8c2fa8cc513fe1b94632867b221a26c485a84f1093a1e6401a85970e5a37646d94047998a0c8c02381ef0dca04cc6328d33043f12948f441ef998a0a145d08ae702963f7c0ce8cb102ab0c8c1ec89ff0dca31943cd815482970a145d0882b1c261b946fb8ea518ca04c423e82771f89011e14c8c37198a0a145d082d1008e04cc573814b1976088c37286c718ca066c0ce86a11961052e3a2828517423dcc10f90c7193e32c43138587033a0dcc2f9404785a20f6c02381338646331437291e718c9011e14c8c370e8a33141428ba107b227fc57380471976088c4b48c87026607bc658413386ba0a145d08299186e088c91f8131064627fc30f814a808f2b9c6628323050a2e844ff82ab1ee6431c6588c9f0c4e161c14a847d02661b945448c65055a011a155c299186e1034207821f17b90a661a18337198a0aac604832313fe1b7c661867b221a3f8c175829907050cde155842718110aae662835f15ce0c8c20082850f022e8436f86e51986319433d8e210eda3d646588cbb190e067415583371fbe09dc16883bf05850dce70d896286bf33142ea835d8dca3192191c32319890d0e63286e519890cbe66186df19890c7e2dc831e8643122c7b2431f9076216442585e88627180c59642cf8aa21072045c08b1ec10ae637884ea856b1c242b540e990ca08841e0834301d10266216835b056a088404c42b587820a1400f8093012a48a436d41f38e8637020c4c781048a467a061c67b084a0bac161845d01860eb20b7c6190efe128c721857703e6056c0d1876105661cac33586ad06423f2c0ef840b02120c6418985ff06ba0bf40c4416d82de311a02fc05f20fa4544140816c856301a404685411d110aae1b8819d05560cdc26e83e305a23ca2156c2810c3e0f44472814a855704ec0ce838f222a3f4a130c67b1eca35347f3849b094a0a2c322837e82fb0fec0be867b04c20bac886829906be0e0c4eb89f31b5e478a154c231239e13a214dc057200a1972136c5171ba60e1a11dc0f7065d08c629c850b1c0108763e488530b7e151c50190728287147c3b0401f8782007c686402b8b8600aa00fc3c1055a050c15c82b50b8600ac11885b7003e0dca0a1c21d077a050c118c3c10475087615483c507820b3c18f842100fa34fc14e8787043a09141368dc3046211b41558484843b0f041e2807d053a1e1c15682a915220de401582b10536416c05b821c88430f0421083c505390c7e2538143063e0f0425844f99f8a00aa27ac81907210ef61de816289df360c2a38d8889cf1bd414e439789ce0e5c80c44e78cfe23a21cbc727221617fa1b1d2c5097e2392174c14104a9055633d910d05d1007e3c3840106c61ae487b8fdb02aa007c7e38629072d138e30e814f1fb112a6057801d00ae1cda1d9ca65124902a63bf85770d9a12941bc876d0dae0ecc0548f651daa46546f1892288431e1c27183730c3a16dc136846d1b8608c4273836109090dce1e28373051d0a6e21083f705350d0e7b28fe712b6126c4b540e98e8a3d947f3867b0952129413f85fb0b3a1cb41a1918d01d108ee3a290d7085a245c1d484b10bf645b400e823b0b3a19ec3c244e38e92331c6dc44c380ae458a260c04700cd12c648b891b085a10ac6ec922b24d1127633d8d6083df163c309867b12320c040f7879889332a44373830a88fb321c09d8ae688ef06744b1442b922e193c48d4231880610ac118407780ae01da234cb9d171e2e1a221ccff0b55106e1be84331fc50dfe2e6844f1c450da621689170e0e0da41bf80ee879b25641e64099885a245c383888b0131101630d882c87a3187c14c849d09ea0c4429943c78c3648d427780ee874f1ec443b41cb9c86072c0d1407b9d9201ea1b7c59f074d05b630b81a902d90b2615d836e83e307c416481ba844b211c76d417d89ee0314112872702f90e6e3bf839a8273) (ReplayFast.packedGroup 6 0x1ac42358053933a362a01ecd7d003636040bc8285059a0b1c6a7817f1a6a00f4028c4a702c500f60888d77003636040bf8d350996360c29d806902f2362c38a899d1a1e073c6b6820100a635ec132803d03c2077c3b0805111a61d5c14840518eb219942e38306804703e4754809c8037343c28b8045091615840118051013e028404a8d850a5e11cc24782850b4200a400d8179127a059409b8d348143335c28b80f9022235dc08582b70f3e1e9c3d58871019622a204fc02319ae343c42880d280a3008c66b8d7d1a1e0ab428b87ad10c621ac4548f7f115e0bec17f8d791b1a35ec13287b9068e0bcc6c286c32199008e6878517008a008c00d8051009e35e469a809f1afa3dfc78387ad002a176204fc517008a04446bb810b013e21342d28494813f145c07c81111aee05e43d6886b1e6e15a40de81c30ca20a9c6b640239a1e145c02280f91b16027c6c68709004621ac42688a5092a1784360409f822235dc6c5899d02f2042468782bf1af202841428517008a1584411809f0fee213485b8f8f092a11bc00a84711b0a168413c827b1b06072409b90711a6a3e2c48e409f8a2e011407c87ad0612027a085c53f0a7a36344118d888143362c4ce81111aee000c10680a10a6e14fc478888b1ed63632050c1111aee083428b804501f205e408580a11e6e19443d68e750fee21340e790b7092a34d400a813704f5042e0888d77041a0a14245856102f2000c0de82510ca2082c2b490ed10d634d44268135092904266c582851a1e145c24580f90ac204446bb8179000635f438a81091ada0834085856b10d21eac79b81bd04a2082c876830b1a69042e2b081111aee05e4001853b0a7214f46c18d851b12120418988b50a69042638a899d0a2e03e40888d7702f2000c084850d115e15bc2b58d851b1a194429b853d00c236246bf82bb03620d1c0de819f1af5042628b804510d621a442687ab1e6e06f40e18d3502c6168424a40f18a2e1a9206bc28502c5034e3d3885e8143145c8e48f3680170fa42f6860309d23612004c28502cd000e0048cd70016343c0848d77031a044c6c38659021635f40018d8b0e2a4e7c3d287a7102621c446586af0141002e07880d301b6000c06c80d71aee1b646be800919ae044c6c381811ec63acc3d382fb060a0bfc4388d791af63aec7ee8d8d0da2002c0c1c5391b0906060048107830a335a078c1130a32361a06bc00919ae00e400181131b0e1964786818d0f3e1e8c3d387ab0fe221c44038d6d020e360406b85090a1e06ba06bc1131b0e03c406b9009013a15a469a8539043d041e0048cd700723c343d388710f3e1eac0898d870cb2000c06b85171e6e08c480482228013000c0898d8701e2035c083810f1a1e35dc32c80091b02145c0c081bd038a070469a8d6d03de0fbc6c285ed0a7208942744181820e343c0898d870012360428b810f1aee19640788f370f5e1ecc3f888710ad203343c981118306353a004c00901a3132c6c14009820e343c043810f1aee04446be80030226361c07882a11b020024284850f1b0a11ec94d83130bda35b40e081f901a206840918d4e81a314ec03486590fbe1f6c3ea887101a21fac4638351045500260898d870a76043c6bb8003098a21ac4348e8710c21eac0c08009096a0aae2de8d4e8303041c687810f1aee402469a80f101ae02740c081bd038217b41f78d6c8543043c6bb81071a1e044c6c38517098a09b64358e8724b2353a11dcd6d035f4a7c6c2418181e2035c804809d112e088a065c6e70ad502866bf87711b19008e29f82b48007044c6c38d890ca6000a005c1131b0e03c46c5885f0e2a40f2001cd890006360c0658d0f004635dc087800b05563612005c10f19ae00e400581131b0e14f45d581151afa043c66b81131b0e14f41508d7b00d20ab4168823a8047021c03481131b0e14f407881ff004606bc744818119ae04446be87151b15008e00581131b0e14f41368cd7022235f419583271afe35ec191886b10d23a1c3d580a11b0a008c85d40a18226361c07880d90da20a847bf8d7904ca3f7431982fb07d60cbc05042a18a12145c288847b1b0109b60898d870a7a03c40c0886b0a3215a20c0c0391d363c32005c0690226361c29e80f11b1a0d0c6be81151aee002c6c284750a1e15a4150886b10d20d7443082b8801736341a18d7d0222335c08a8d7700d2044c6c3800b04da23344358e9b03023d8a136c3431afa04546bb81ff0226361c29e80f101b61bbc1368d8106ba21ac44985690c5e14242f6897c86bb3a1c4648d4e8017335c01c8d77010e044c6c3800b0f3a3c321a1c08700d2044c6c3853d01e20cb43578867113e0b461048d4e8197042c08382cc804716fc6a740038226361c6c4853d0006008c6c284810196343c083810b19ae35f41968327064636346bd886b0a223a6c29282d0819736240898d870a7a032c3d687b31d3621c41918d7d022a04441a140cb9b12000c0118d850902034c0658cd70222043c6be8d77065a0c9c6c68d7b0a221b442848dff1efe402430a8d791a6a182413283b68197044c6c3853d06ba35f408a80ca86bb0c8c43582ad9d36217a065c0231b0a032c0898d870a7a03c4156879d0f4e223c43885690a1217342f6862e865f07046b642ad865e35da011c1131b0e14f4156886b10d23a6c43087ab0046)))) (q (q (q (ReplayFast.packedGroup 6 0x4766c38019000206143ce887b0bd2047410d8cd6823b027c0058d81003600640c78d8b14e20a14109845b0469027e6bb809f023a353a0c2c8530f9212d40098170813f361c6bb800b1b02017466b81850396343c0cc809e8397040c00c8003079e072628485251b0a14e47a1418599ae361c6bb80c71b12002c6c081bd033e0614687419f8206006401c8f630f3e1e8c3d587f1013a41244038509047506160de8cd71b0e075c6b681f91e81031e6a780c7037a361c29e8653003208242dd819f19ae06143e481c902e235dc002844c833f16ec06381bd1b0e194c313800b1b0200642658d830b8e067c538818f1aed031e6c3853d0ca6189c0058d810032031c6bb8d4f0b7607240c28cd70996063c2e38a70830b00640c241c98b76082400c87c9111e10a43168d6d0bda0fa20c2c0ff0d4d031e00d80d70432117a04fc01b0032241c1978a108017361c0058d89013e35dc6a7853d0ca616ec0638103003221fc44c886d0fe615a40e4863e813f361c0058d890a7a194c00c80031a9e16ec04f82091ada073c1f4820d0bda0944316818f1126335c74d92ea813f002c6c48d871a9e16ec29e8653091600641028429035e1f4c6c188990c5a17b42f78d851eca37fa005cd870036006400181cb1aee08446a7800b031e4b4c12b8dd7037a07740e784e71a1e35b42da8f371f6a200a005c0030036122c0e58d771a9e08446c3801919ae134c0c292eb0ab609443ce87c9108e002c6b688030b6a1d5c14282d714ca027c7bc41cb9a9e072c66b811d810607ec6c3801b00320a140b19281037a04743c987ef0f9a1d5c0b885b50539072e6c386590206086400d801900e24bac0cc87a30fe218fc0de80d6839306f40c641af86ae21f20cfc1030cae08743f5863e831b000c2848517079e343a0c2c019037a07747b88d0e830319548298f0c82cb0064294851d1a1e041c6c2414f8cb2194c6bb8d890ab6376200dcd8b0e22006a04fc199042203bc1dc82548037006c4a384a71b0e00646c084db162613442e68d850a16296c32c86531aee3624108855b0c9e4704969401b813e36040b28d8508e6006c2d08019000606040a783cf1a1e0114289848f1092214442987a71ec6335c2668d8307be353a0c0c019003605946c2809f162606047b28185000615fc2a784111a9d06162728a6e8303360423985a1003216d47be81e91a1e0114289848f1092214442987a721763d8c6c1817f899a335a0bcc5b91b05059600d8135800604d204fc01b0006027c09ac54d0afd027e2678cd70036000c2648d830b42361404f8d890aa215fa04fc475003216e424381071aee0f946874027a5f2179a00dc01b013e360c251854f00d6187c6c08e4116261c9c2c684cd098e335c6c58671133a1c8c2c6872b0e4e04d40138d76826b000c6ed80610eed027e28485a10032027c6bb84ab1b02390458984710b1a121c6c485710c9e07dc10a8d6d1a9e048c2de81710f961fd42464113900635b204fc4ab013d04462de81079de63d8a04fc0191b023904589858d1bb60fa46c48d6d1a9e16ec1ab883a8037006c28485a10956360416a8b13013e133408340d381a61e7a083ccd7007e00646a781991bb60fa46c48d6d0b76200c3e580d38fea125204fc4ab1b02006c16a8b130a12168400c8d8308e2353c04f8d89043a2124246409f9bb6117a00dc01b1aee128c30f8d81246e390439187270e561634094802719ae013c4aa40278ae2187c28485a1007e3c343cf87f506a6123c6c184730906361433891390da24b7a00dc75d0c3e128c91b8f4f1a9e15c409880190006390c80687230f6a376c1f48d891ada16ec4018a4114ee1d5c2e082850f9629e41298a4f146a1f5c0de86e7071a40fa00cc1070032361c0bc84cf022235dc00d8667004e027c2d9804f050a042204fc0270032361c0888d770036198c6c484cf1b0213346c18471107621543fa828502f2058c01ec4931a69009e01e81bd0032361c0888d770036198c6c4866702f2133c6c0804f039e13342bb82851ada362c6c18205133a20ec0898855250244cc3eb811d0c12113c04f81a0803700646c38179099e36040138d0f022235dc00d8d35009e13341428d8b1b06267423880d3021206f40e78d6d02264a0408e81291a9e08042de81350bda06a40d081170d021f643ee843f06c23a1c4098d7d097222dc1168137868e35ea09ac0191b0e04446bb81350aa237b209ac5c70eae0aba089c1111aee073c6b68d8108e201a40138d0f008a021c00c8d87074e4704589825b1bb6362400bcd4f1076048c00b410982c6057c09485aa81a70a143ad875f03c2094c6f7816303960fd2065c3cb059502862ac8d84813f17bc6c240438fea124a00cc019004f04446bb8179050a009c01ecd35003705fc6a74019820e04446bb809f041e35fc1088d89041a35b40758d4f00ca00f400d8d811a1e03e40438179057e362c1428d79099605fc2dd8d83014234d4109801902c6128c68b897d1b0a143c13a4019808603ac07c81bd034a34bc00c8d851af611ec276409f9a9e00f400d8d811a1e15840888d7702f2000c0c28cd71b16132c065809f1afd032e6c185bd133a042c03280f9010e081c0658d8910463634116927d1d0e1c72065cd8301f2021c32980a107e6361428792f081433634116870905a5027e19f8451049e) (ReplayFast.packedGroup 6 0x14fc29c8d891b1a36148728095023235b46be8807021635da025c00b00321a146c384cb19ae03fc03d804a8037002c00286510006006c68783cf0d0a00a46c3404b80161a146c38003079e001432880ff00a500a600c84cb19ae03fc0e4401b9a9e04946b682010112019401480050ca2006400184cb0992335c6c58d8701e63d8c050879d03821f246bb8429100636242da82110ab63e2c0778d8d064a3d6a00bc00b000a194400c818d25d63b24700400b802e002c68781dd000a18748414017818236040058d0f03ba35dc0eb8d6d03f200140de86510032005c66b803f01f608a479d87ee802f13340028d830aee03046c0847100d2002c68781dd1aee075c6b681f90112079c02a81bd000a000c059801b062a41a432e8d791af63624025825f002d006e32880191afa040411487ef1d0e20ec00d40c18016343c0ee8d7703ae35b40fc81bd000a030426480f70227133c66b40f78ca2006407d82290fde1fc474d80f71d8635e207bcec70a52352c188829b1afa35ec27788b28183361c0608d830a76002c68781dd1aee00143288019037a040c07b40c1866e002c68781dd1aee075c6b681f9000a194400c81bd1b0e040c79f40538a1214940c18568801700140de8651001636040298cd7018235dc0898d8701e600647b1819f0f4636243f888d88227044c6b680c11aee014c66b8005012203cc0de86510032000c7b1879f0f461eac3f88229214207f46c48d7f0aa2076c32381239af620046be4113818235dc0298cd7000a194400c88070fde3a6c7b140c180a6002c6c081bd000a073c6b68d4f0032080406086631b1210a43e587d7254a17b42f78dcb1b09030666b86511b0e362c050c201007203cc00c80e11ec61424287879d0f4e36143ea8871254a17b44be825d0a6e3634384856c80a7002c6c081bd000a006402980c11b0e044c6bb81cf1ada132c6c58d83133a14ec6a785bd0402048c00780010e7a0c94697822d014208ca089c0c11b0e00140058d8100a606f432880190996360c29d80f79a9e033e0fd863f0b7a06143f540c18016133c6c0405381f200962678d86801700143288019001603e407980f701ea361c66b8d7d1aee198c15f8d890aee13346c58d83063e01f4012400b8016353a00dc65d1b11002e00585bd1b0601140de80050ca2006400d8509013a1ebc3f8863f1aee077c3b6401b800a011430e81bd0ca2006400d809d0f5e1fc431f889b1aed006e2898d8506424502005c0050dea01140de8019003621643d7800b1e6e02746c18d870a12144c6c285cd0bda014c6b682010259014e0de87fb039e36246bb88e102fd006e0de80050ca200646f487f1100618fc6b681cf1aed002e23880450ca2006492c883b097212d485d8d871b121a5c06685491b0a198c6c68d771e920bec4378d7d05fe34cc6bd40058032002c0298d81000a006c0de80cf0a121484687804501c2335c2668d8b1b06353c23885bd018202743d687a91d0e1f3410e902b100636246c68d6d03b21d940a140c18016006400d81bd019e142400285211a1e014c6c0804501c2335c2668d831a9e16f406080f51e9635dc42c81cf1bd2044a070cf6301e63db2067c00b026a0012051c1f508d1006e002800b0006006c29083ce8037006c0518cd7018f020c06b40a39a1e00647b1879d0f92002c002854d0006028c01881251a9e35b440185b50afe01c402991271249028e00d8389013f0a1486240059b0a014c6c0800500aa013c6878d3119ad00166c5899d1a9e014c005801b000a16d42dd85bd1b12360c2a884cd013e028c0cc86811ebe0a141dc83b28147071c14e873b098d027e66b8d8500a6360400d8019037a173c68781dd03320d52002cd4f1b0a014c6c0800b0032027c2668d832176215442c87ab1bd2200c6b68005037a073c0eb8d771a1e011407a8ff4800b006400584cd1b0642ec42c8de9100635b40298d810036241c0c78d7703f605c400280a30a12144c7d08d0e814742ec42a87f500a636042398490813f362c4ce8d4f1b0a014c6c0800b003600640018cd709ae00fc2a7809f00f21e743e488031ada241c8768199041a0fa47c990eb0c96108c2bf8377014501e666b801900f1027e0298d81007e00640de85cf1a1e07740eb8d771ada10f478640538016006426784c919ae360c6a785bd00a6361408390bb1a1e21643428de903ae044a029ccd71b06353c2de81650269002e0298d4f01c2360c2de8d870016360404f86591aee033c0638d890422006c00c80031b1613640c7825104ae0a146eb81dd039e139c1098d0f1ada116c07c8d3b05b20c94116811d8abe03ba070cd870016360404f86591aee033c0638d890422017400d80030ab6072c07785b51e4e1d5c3a087030772047414e40cf8032033c060853f0a7614e42b18565021636346c18d851afa132c66b939f0f3e1e943d5881302320d647248d0e813f002c6c08d87013e353c070853b0a72360c6c284cb012a042c16640e1818e362404f82110016360402e8019000603842da85bd1b0611e42ad8f791b161d044ce8a2501de1c0c1dc811d85d208ba070c09f018e362400181cb1b06047410382011afe35b40e790eb01c2112a0e5c0c71b1208440058d8100ba361c00c800308f2132c2ad8d8b19ae267407f80ef064a34ec6b68125039e3e4c87582ed0069)) (q (ReplayFast.packedGroup 6 0x4ba04bcf470422025433182a307aa065c2188116810f12040028d3503860282021c043099a010c2658d810aaa025c0028d350006361c0098517037a070c6b687d11a9e021c6c487fb1e8e180c1d082b31bca03541d1408781f214f42dd80868087035c2678d811a9e360c23880051a6a00642de80e11e96033490380430f9503862d2804110aa1fd428d848e81af360c0028d350032361c00980f9037a070c6b68d4f001e03846c4865301ad038630185571f3637b2007c5bd0a760064001865101ae362430182bb0cca197c1d18325001e081c3b083e71afd035e29d821d10ce3e1a065c0c7000a34d400c80f503fe071432a80130452133c3f78d811d0e20ec02740c799ae03cc04e40c18a42133466b80fd019635f204ec0051a6a335c01d801900ea1e7402fc7c9002d008e0098113000a34d4020801901c21ba445c4013800a34d4009811f1a9d004e6c380051a6a010400c801300be335a009c0130996361c28c8d871b0614ec06080f9000a34d402080190006027401187ad0f663a1c3e28871027e15a426286530ba235dc6c484bb0576362c38a822d068235f2060cd8701f2001469a804100323614287809d0f5a1f1409f80130032001469a80411b0e361428780e119ae03e404e87b310e214e42b485d11a5e0342009cd871b0200640028d351e6e1eb43e280f90b4a3cac00980f0814302540028d35008200647b180e10a12173418985ed012635b202fc51901c100de00185251f8e41f402f8617006d017e001852500be361c83e80a11b12194c29e80371b1216d40028d35003217b420a8d4e8143149423d8313202e4a6a01bcd4d006d017e292854d1b9645f47f3857f0536017a04fc25d05e1021e04380051a6a0064001811f0412215c90383250f961f443d590091aed024e0028d35038604843ce879f0faa1eac0d080051a6a070c0018205040636246bf85570e261aec091407b800a34d47d187cb0f5614548044079800a061c69a407180320d041a68d7d00aa35fa02ec1f9000a34d40908d4f00ba335c07d844103161f646c081a100db17b46e5405d800a353c69a81210032133c6c08f2b0f821f2495c804e80ab040477b4045800a34d40908547003216e42d385ed1b96360401fc83b236e3caa01cc0030126196c6c480051a6a006437685531aee076c08081ff1ada06fc2f782290fda20e200dc5bb1a9d005e42d8d4e8017001469a8019042208546a78d771ada06fc31f4009a5d63b2411840059a9e006c6c0800b000a194400c8003001204946b6803919ae00fc00b8d8700f21e743d187c90fe210a46c485770cc60f3c6bb88071a1d005e01c8cd7001204946b680451b06006c6c08019002e4bac29f879d1b1a1f247c585b5100500e60048005003604a480c8038809f13346c14009801600246b6805d00aa335c02782850106057a02acd770036360400580050ca200640018071009606643d187f1100e343c047805522ee0f3c0b0815d02bd017600d8d8100160014001805d1b12199410886630cbe361c0c6806519ae01ec00b8d0f0a7e45dc1e78d8d0dfa0c6425e9327088601b2032c04f031e0a140af405d801235b400580050ca200642dd84290fa637a444187a30bca168402e8cd7031e035a02ec01b1b02002c002801900064bac7b18d871a1e19a48bb83cf0dfa4c92004c0650036360400580091b1216ec104809f07d23e4c589805d031e335c0508d870a7a005a050c00b1f26006c1f48b1300ba063c66b800507b217b40228d830006153c3e880a102ce0fe433040a1864a0014328801900aa016c6878d79010e3d8c079879d23863a842a59031026e363204fc0091b1208242dd80451b06006c6c0800b000a194400c8d770cda133466b8199007e012c0c0879d0f461f243f8884b02ea05642f2839f087e1684006805d02c206e4135805b00cd002600d800b000a08548728f9b21720fbc6c290190bda017404f8199009e002204fc01b1b0200143288663031e361c1548cd680bb058c0b0805b1bcd012e01f8f0c808b006c00580050ca2006402285a10c3216ac0948d4f0b7a4a5443d88530f92087485d88031b1205cc6c240459a9e011400580050c36006c6c084b3003216f42bb8d870a5a134c0d780d71ada063c09290e50cd901166a7804b1b0a1504001800b079e343c00d8d810a26011423885bd1e9621543fa84908097000c00583cf1a1e012c6c384b3000a194400c8d4f0b7a017427786631aee027c96e8d6c813f2834403405d8016006c6c080050ca200642de8f4b10b237a442588030bd235b40338125013d012e00d8d8100160014328853b031a03e413685688037002c00c801b1b0602846c386851a1e01746c2804b19ae0aac083405d8142361c2678cd708f645f404a800b0d0a343c00d8d8300ba00647b1879d0f461f2442580c10b423f9c06381251a9e35b42de8802818f0a0c0b340c1800a194400c92951a9d028600d856109b2012e25380398016031a00dc337003613246c3401b8096343c01c8071003611e4002865100323d8c3d3887100f614242878d85012a15542e691410142425c0608d8d0e12362a060c56108f219440018d8b26b635f41a080ef06d63dac14382ca8143000c29e853f1b12363431a863b0df6131a03dc0191ec61e9c43887a30fe21e7c3d580f30016001432885690a7a) (ReplayFast.packedGroup 6 0x860028d35002a36040248d89042e000c00485510d9e35ec10c800f1b0a0ccc01086470122023c6b681eb11be343c46785130b1500866be8d7b0666003c6c286cb1b02362c385804f26561a648b240158012044c0028d35007636240048f0d002a343c0e28022802b1e7c72a879d1d423a6c07d80051a6a00ec0318217000615443678d7b081a003c6c28019011e3b1c342865b059e191c17d81bd1b1a23fc1928d7d1e0a022c16f902d002207e409e40099b12003c6c280051a6a00640018d870026040c32c8d0f011e196c6c6801519ae00ec0048f0d212e36043ce87a70e1a016475088711afa014c059906907960bec6bd8d7904be3c1200acd87000636240098d0f011e196c6c68103002a360c0078d8508ea362c384902b1d0e21ac46340158006023c32d8d8d042e003c6c2855b01de1b3c19f8d7b1afa1c340ca80148027001469a81c50025006e83985bf0fa621747a5400f804e00dc007801589963602007c00f037a00dc2408555002a35b40108d89040a001469a8121003201242d28f2b0f821f1c3ea8851034217b427f85090929003e0078d0f004e01340108d89000a34d400c8003016214842928d871b02194c2d2803f0036179201fc0051a6a017c43d4037801e343c013804d004236240028d350006360c2dc80370162142429085251b0e360443e92f31b3100de0108d891b0616e42778027000a34d400a8d6d0242003c6878019037a00fc6c080370a4a133c6c386530b4e17b46c5825d045a1adc53991eb1925009e0108d89002a35b40078d0f0006335c04e806d01fa361c6be854d0a4203041e58d83004e06f497a8044804f16e40028d3500321a140338d810b4a009c41d4021800a34d400a8d6d0242003c68780030042148429285271b0e360402180ad00ae335c07f8467037e35dc10881972151015e010800f1a1e149434a8021001e343c02180ad000a34d429380151ada000c7408057037e35dc10880832151015e6be800f1a1e00842908d871b161c5402180ad000a34d42928d810b4a4ab45694043800a34d40078d0f004214946c085a5009214846c38509002a35b409080190006010c05781bd1e61010e0028d350b4a012400c804d19ae034c97540218aae001469a80151ada04840078d0f0032000c0218d8100ae02d4059922f037a008466b8f2b031613fc3e080bd0bda3cf202bc0051a6a010c6c080490aae00546b681210112003c687801900060bec02e8021009a015c27f91b319ae35e42f686c300c618ac6bb82bb064a0b946bd825f05ba202474d878f25d601d42388d870182360a02ec0431b02155c0028d35002a35b4090800f1a1e006400180b1037a3cac3e087d500ba35dc0f280870a0617b40d082011a9d01760028d35002a35b409081f9089201746c340878d8610240de8d6d000a000c1b3876105760b946bd8f570ed235fa021c015001e343c04a8005000641f429192771f8e0d9c15d821107aa243200ec6630afd00560078d0f012a000c0218d87010e36242ab8603042a03bc1928015037a43940db801d006204ac05880af0ffe3f8c28482fb0cb60cfc6c68d7d0a7e0e5200ac0431b0e003c68780871b12155c30189f51b02001469a85a500920854001809501de00646a7811f1e561f043e38ea110a6214492c8d830b9a3d1c284848f002a024c1d181d11aee196448440938d860c941ec82ef05c235ea043c0431b0e003c68780051a6a00643298087012607446bb81ff020608a43f787cd002d024e043800f1a1e010c6c3806d000a34d400c8fa10a4a360495685a50106283a043c00f1a1e010c6c3806d0ca614f40028d35037a3e8428485251b0201242d280870ad221ac4268494810f010c6c3800f1a1e06f426e806d1f4214946c080051a6a012428487950ca614f40cd8019017602e408181051afa0c347408d4f1af635e42dd825f082a16242fb406d99ae03fc04e4043801e343c00185210086362403685fd010e06f47d090cb19ae027407e80fb1afa35dc22c83170cc243aa043c06d0c0a000c0078d0f008636242908087034a08347d086851aee335c4708d80810f01b42fe80052002000c0078d0f00863624290854d1a6a23540438fa10162432c342915119ae027400e8d8100ce03f40d985a515aa35f41fd904120ed021e0368003001e343c0218d890a42153404a81d1035235dc0ff80870a02024c66b80fb0139024e3618325009a48bc01a82fb05ca096c2fa8d7b05ba479403840878caa001469a801908de11ec2408d811b0616942dc84b680db000c0078d0f00863624290854d000a34d400c8d7313ea173427f81d11b02360c2378d770b4a121a021c521012a180c10a831305ea00c40108687037602cc1ea8ff0801f001469a80190082003c6bb80f5038a032c0098d890a9a010c6b686031b9636042d28d4f023e05ec69b86510a120a8c3a18a608087003c6bb80051a6a071402e8012801f02540028d350032010c66b80f31ec6003c6b681c30316024c009806d1b01003e0218cd70032021c6c18f630f3e1fd40638d89000a34d4301800f1b9636042388492801f010c0638d890c06335c0438d830422155c0798d87002606f46d78ded001e353a043c043018e362410880030576155c66b8095000a12040438d6d0c063d1c04b8013037a36bc0da81b7003a04ac1778197076a))) (q (q (ReplayFast.packedGroup 6 0x22f441488871fa617cc36486c50c4e0f84355840d22862d4a00ec0a50039006e010801b04c60a24061402387ba019a010c011170a178451d801d10f20d3a00dc01b003b004435a401b85820fec3b68aae802f006c00b80668037006c27b80110d9a1ad200dc011170a1ad42f085d314762e3445f814d0019005e144834e802300441a78155002300440098953095605244fb8133002e2e6c00a80730066175c5c6858d1ac61d0c487401780223d3c27188368023006c00882630c3e0b0449480168037006c008c0111735006e25580a7172a0b0c1cc8a9f0c3e3d3c00b8b8d014a1e1c49a85870e9e1d845ae88bd122a06744439192802f005c5b5401988fe3d9200bc0170e46390a00bc01117361eec30f843f002a254c41b815b046e05ba00ac77f173600443bf86b48027098c09982c08023175c7a78b8c801f1cc408686a280171b9c64040098466001631c80e5069a431a001c43103e500060008d9d02a1000600084cb0006361c000800f1b0a001469a80191b020124239850b0b4a123c5728849109e17b4423884b112a1b0c6c580e30bd6179c32885b5029d000e26680019b06353c2de80011a9e003c6c28d832176001469a811f001e361423a8541001235dc00c800310aa21644308de909d64bf4839880325da1b0c1cf8d891ada35fc048865b11fe0ebc81483eb08a61dbc1384001800a34d46a7811f001e36146c18541001235dc00c80030a1200046c3800b1b02006c6c485510039002e6a780011b0e360c0058d0f0226003c6c280190221002e6a780011b0e14240078d851b0615040048d77000a34d400c868503a235b4100800b1afa133c66b803b01fa16f403a81850f39002e34281e303ca116433091bb099e065a000c509000a34d408f800f1b0a360c23a8069001235dc04680190006143c2858d0f1b02016440a907d102206f46b68201001604146be830d062a35ec6bc85bd0002097c2f8400b8402001469a811f1b0600246bb800f1b0a002c3e587cd0fae0ac40d083250bde3624108869f0abe363419683331afa0c346bd400b8402001469a8d83003216f490340098012002c6c386570206003c6c28543000a34d40088d81009211cc285856910d621346ca4011802e360c00580131a1e00246c3865703fe001469a80030996335c00880290029005e00580131a1e00246c38657020607fc0078d850032000c23a80171b0216e412c88591d0e1fc443580230f25005e0078d8508ea00240058d870cae040c2a1850b0ad221ac0138e8704b100560de8fc68017003c6c2808d00163604004854303fe005c00a8cd7000a34d42d28473003213342438d82802f002401280170042335a013c5b9001100862668178802f00240108005002e34d2012cd4f01920c940078d850016360423980051a6a0124004854303fe023400c811f1f4617c43e588610042335c03d8d0f004e00946be4027809a096c0078d85057e35e412f8d7b061a41a417985090d8613aa012c009001e36141958327065a35fc6bd8d8d0caa00e2010cde90f4601e2005c00b001207fc0028d350caa044c008c03b1e1a3a743d0400b800a34d40de81c50d0a343a004c00f1b0a00242a085391b06361c00584c91b01002e6c4800f1b0a002429c8d870a8a36340028d350016335c01d8f0d0f461fc43cf87f50f3a3a84066853700061694239848f0a12144c27084df1a1e18ac0478d6d042a12f407781771af601c46be81bd205a45446bc400b801e361400485411b0614e42668d86801300446c680091afe07f46c4800f1b0a02340028d350006008466b803b01f63c34013879f0f460cac19887ab0fe235f425e80250016085468786591ada0c346c381bf03163b1c6c04021802236340048d7f1b12003c6c280051a6a000c01b829900420cc425e82151ada04840df803d099e36042398631092621443e3403d800a34d46c480111b1a000c0048d7f006e0a640108331097a08546b681bf0242353c0fe80191b0e196422480cf01a2360201bc1030202361c6be82bf099e1a52010cd89002236342af80091afe07f40078d85011a001469a80030f6e1ef444f87ab10261fac0128d0f011e013401081bd037e02bc6b682fb042a03bc1a0880f1af900860fe800f1b0a023444f87eb1d12213400c87931b0e133c0108d80804b07f40028d35003207140098fb300aa089c17d8d7d087e21ba008c0091afe07f40078d85011a001469a8339002236040128d0f008203d40098113004f018c0134025801235fc19c81fd001e361404680051a6a009466b8063007603ec013ce4b1e1900960088d81001235fc19c84cb1b0601a401281fd001e361404680190006040c32c92b51cbe21c4011c1bd00a63f1a008c299001e361404680091afe07f419c801519ae122c00881011afa0afc34a4021801e36142398005007900460078d85011a07f419c801519ae11cc0028d350b4a012400c8e890f6e3f3c3e2884d1d1e1fac24785090a26343c0268fa1245e06f417d80551e5635f400890691e0a35ea00ac06301f6392c02540099b12003c6c280051a6a000c10b80090aa21b3c6bd80151b0201242d284730042335c03180fb00961e7c74d87f5091e144c687808f0cb636340ab808a8043001469a80151b0216946c4800f1b0a006400180211b1a378432d8d0f0122144c69b81211ad9) (ReplayFast.packedGroup 6 0x1e3228001000e1d340188f65094a00fe1e686e50bf1001e003900d00cd001e3098781126a45ac01f86131206163c0008781050a40045898e4309421a2c00389990ec218340af81690636010c0d684fb0ed61dbc4458d2708c606c4187403f8082184c6f9819312f21e044d583010982240c13f845480672304144803f18963f9c019403f8e8e2302019c6e11935007e752834480230044002837500921dfc0198011003e0014398873304e60e6c01f893704921e3424f403f802200cc139801f0e621ccc3738b270dca00fc7218c4a809300cc00887310e66012464985dd1266252c6374049802200861ba8004803f00143a680a5108217e2008c0110f760072008c0130022007c1bd9093080a25e200fc0110e9a007c37383291455007e008832911a5004600e80330e621cbc32880a5000217143bf833d00221b9c58e8b03125a008449c8a9480230a140198731138d002600880091a5232da004c01f001100e61fb84270311007e4ef80390092007c65485dd0bc631e453e8f4f03460f0c256806b0856054c152814a803f0124142803913be22fc00f4049850a2e5401c89df17aa449c252839900a232a430d8049105a3242028c5dd25f6377c63c8277026213e2024c5b5000a174c4208c788013002401ccc570dd2019c1448b32801300241428b9517fa0dc489384a5195e0e643988e390e9e04c445e87551d4a09dc01180451f8a00346598c79003a474433b400980721d1c0044039801240545984009888e00e4033828104ee0a14006800907322e5497d8bd48073106c47b40118022004c01c40458efe008c02280670e521c8433e86cd225a0d9201cc0111a9a34a401c401180220122025c67b1eca404c4be40499a520122008c6e70096004402880e30d7a0e6459784a505790146015827725f62bec027c74506fa10cc1dd404b9a52012c0158048809b4b842138781108219ec49a90130c4a197c12683ff0ef1012e0238b3080931b9c59a404784fe19ec7b2828b2026027a00fc35b003d00461428d2900221b947b284a516e501168878066806f34a401b40438726010c0b189471eca2212021c39300a101061fb878124a900465428010803b007411089ad04424c543af90930512429200ec041003a1a52020c27f1a52007402280411202010c3464041808a010421d8439086610b400e8745050a016c20f804712564b0c322866f097e01fc406814109b61e443b4813906d9011e022801d1a520a1402191f1208d011600e8745050a3d3c7fb858d00b609a41b18bdb12b6273a021c67b21f6391c86185e10825010602087290e8a0eea00ec0411a52129433d868b003901068f883a8807b084408e402f88ae3732002c0050062056c4d6802f12f100c6002803d10f20b8a002c005074a0dba002c28501c601040988043008a001413b8030808b00f40a289c90751010e01e804102620a14071803104ee001436f86e3008500162eb873309ea0012021c4d5039a2caa020c0430062010405f82891621010e2eb81a309a901062c1803c807f164c2c88287006100f601f803d0dbe244201ec03d02b61dfc30c82850062005c6e28978807f0be401e803f0bb605aa01fc9c9194200bc594403da3b21b7c137403b9082003201cc6df196900de14283d6806701f43a740318e32019a017c4a7072d00ae6c7802a802300445d34029873a0e8a013c72105b5008609d8585033a0a544ca89f0803b019c634401385121d1c03340098cf60884062842511a205f498440059736002487d80048013129419d400595e21b9c5cd40018ece01bc46e86390efe184400080130486073c939860b0e46001416480088027000419a8001050a184431c860900ca23743bf882701ce1c8c3039273100a19ac4cf8191107a10d43bc801307aa0bf437990c5058900060a380008027045431c877f0c22431c3bc87230682181c2ac80268003004c31c877f0c2200043058607041a1c8c3bb846107ce24ba000c0130c721dfc010915701ca1de4391820f24e640a4693800d0002092400e83c718d1007611f828501da10d493280310a0200743b640018c7200848ab80130efe1de4072872324e640a4693800d008e3ae493f828507ae00a4017810f0fa20d24000402f802618e43bf80210ef20394391927322ae0a141eb90291a4e003414f831c805303b441a81ab11d9008631c877f0c221564010899f004f237431c87d100c2172c93940219a6615643bf8611000a1c041a687230e4a49cc0108dc507da499401887470a0100862ac80050e4649cc38087210e4a0d2c69980210a022374012c03107510086142801311ba18e430884f30eda074c205914b004a00848be896b0d25009626183ab0d25008646e86390c222f8c257802f04fe465a009c6390efe184433580130c7201bc1228611013608e41e9877f11ba210c3bc824d01de1c04863872324e6499401885770a01004e01086391236026c3bf861101da036c0758025232a15342b983f10aa6004c1e940258efe03ac31c809b0c2209141e9855908961de2010c77f0c2237c200ec7470815006e24d889c802f129c30c931900b6042200ad2130d1d004e3b181f10e460c0a008c01b002600445c280151476174c1308b8c802b00442f08b848027038c131801b16ba00445c28017172a16145578013002a2a7c0ce801d0e9e)) (q (ReplayFast.packedGroup 5 0x3e03382770026006400888bd0eaa0e44007813b0791003e142801300ce09dc00c8011117a1d541c5871b0722001c3bf802508661dd4375837d0b8a01f401084991292003c14b8eee8033004c00680270052174c0158019118100a600983c8804f004c033800d04421dfc012800701aa02dc0018f730c7a3ae41bd82e7086e1d4c07790c1023600dc0404025802600040338025008e038a012c06704ee0a1400588bd00220092005c06704ee1d5400f40078052004c0038285004e0d3a003c00b0efe1c84003876d0f1a12948878ed90565009697d80aa800f00a401280070e8a1d043a185d300663534015c06704ee02ac97d86bd135d00a60128fe70e72015c144828e804b1d14012800d80060032012c7390e4200940138c6b21f21ba45a3402780161d0c3a380a8804b1b9c01286df0e721d1c5a24007800e015c1e4400780261ce46458747000d009639c8c688017002c14487210d1d002e00587390e42404c147400b8e861ce42fc828501461d143a080050ace008c13b92fb0d7a004c01987e50ba6175c0054017879a05b2003c6e5188d000e00980270006245c21690d707821e141d84003804a00ac00184a50525000e0158025005a00a40428007004e175400b8003094a404c39484a90fd100ae012802d005202142ea8017000e1e0401a80030aa6037444492cf094a00ac337817700ee10643af87fd0086091c01740358af20092016c027000900a601380250baa005c003878107ee109c8c7882f00521dd2013c67b2026009600b80070f020a140338025004e25e433d828b047a069c2e682690e5a1a245968f1d05ed009e013835b004210b400b87810082037c1b4402792f2001c03380250702005c142867b05161a2407481a6804b019c00b8781084e4c3c8c78775004a009c3be80d508ca090401e402780ce009400b8781084e1dd48c7930f07ee001c0148e05105e099c1c289350c4a22047b24025802e1e0421387750092463c98783f7000e00e43218407005203bc417824d08c9005e00b802d0049005e00b805700ce1d0c0038035004e1a24002402780ae019c003878120b6484413281ed085e009a01ac78107ee109c8cf401780ae019c146827f00a2092c3a28239049a09143908725000e1e04142868d002e126c0b1803507ee109c20b804d1b9a47341794035810a06dc918803480a3014c028872100ae001c02a806680af1c84809405380a2014c003804d08c9014e02985d500ce0144390800700ab0a2c1c084890d11014e3c0805108061d843928e0503aa1192028c743000901263bb855f0ee9009e013877880870d0413e40418132241200fc01f069d) (q (ReplayFast.packedGroup 3 0x260278066800f008c14480070cf600043a69013008e191401f4007a2da19ec00382210012349c79486ff002a12241c1859d0095002600482eb0e9a000433d90130fca1ba400b4009844219ec003801500361a32000c00f024e002400680010016011c0008044801747540074009801e1dfc0008011117a221c00585c5228a0ff48c286270336007c37380090be638ac2c28c7280130004004401f801245a42f9400b850a003c30e800b003e424c4168030803f08841cd80d90af611aa005c011001622f200cc06704ee007a007c77f0032000c0098285001e36f42058001009e011200cc00d202a003e0078013092d) (ReplayFast.packedGroup 2 0xd2900021d1c001400180024054002400380023534001400180020a3a002c0011c8d000e6348001800e0014004800300760002002c003000200ec0008947002222f43aa80130009001e4a38000800b0a1400c4001800e0034000801d0009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31189 : (runProg 6 (evenMask 217) (s31189,get4 s31189 0) p31189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h75 h84 h100 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u50 := (R u114 Z2560 114)
  have u116 := (R u114 (R u100 (R u84 Z2708 84) 100) 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z716 7),(R Z4710 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),Z5568,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2334⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3730,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u114 Z897 114),Z4885,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u65 Z1698 65),(R Z5771 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2544 121)⟩,⟨⟨(R u7 Z342 7),Z4056,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u54 Z1080 54),Z5224,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1920,Z6918,Z1920,Z1920⟩,(R u127 Z2866 127)⟩,⟨⟨Z551,Z4416,Z551,Z551⟩,⟨(R u121 Z1277 121),Z5375,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R Z7589 u28 28),Z2083,Z2083⟩,(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z773,Z4774,Z773,Z773⟩,⟨Z1580,(R Z5614 u120 120),Z1580,Z1580⟩,(R u126 Z2393 126)⟩,⟨⟨Z271,Z3764,Z271,Z271⟩,⟨(R Z942 u20 20),Z4950,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u114 Z1746 114),(R Z5811 u120 120),(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2632⟩,⟨⟨(R u1 Z392 1),Z4218,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u118 118),(R Z5274 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1954,(R Z7044 u75 75),Z1954,Z1954⟩,(R u121 Z2955 121)⟩,⟨⟨Z621,(R Z4542 u120 120),Z621,Z621⟩,⟨Z1358,Z5410,Z1358,Z1358⟩,⟨Z2136,(R Z7762 u28 28),Z2136,Z2136⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z798,Z4804,Z798,Z798⟩,⟨Z1614,Z5710,Z1614,Z1614⟩,(R u127 Z2435 127)⟩,⟨⟨(R u7 Z306 7),Z3861,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1010 84),Z5005,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1794 100),(R Z5863 u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R (R Z2692 u20 20) u36 36) u50 50)⟩,⟨⟨Z467,Z4276,Z467,Z467⟩,⟨(R u71 Z1165 71),Z5305,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z7158,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z654,Z4602,Z654,Z654⟩,⟨(R u84 Z1425 84),Z5469,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2226,Z3412⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,⟨(R u1 Z823 1),Z4857,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1652,Z5743,Z1652,Z1652⟩,Z2488⟩,⟨⟨(R u71 Z326 71),Z3996,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1049,Z5038,Z1049,Z1049⟩,⟨Z1874,Z6887,Z1874,Z1874⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨Z488,Z4340,Z488,Z488⟩,⟨(R u84 Z1213 84),Z5341,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,Z7295,Z2030,Z2030⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z691,Z4642,Z691,Z691⟩,⟨(R (R Z1471 u30 30) u61 61),Z5511,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u44 Z2258 44),Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z723 7),(R Z4724 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1546 126),Z5579,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2344 u125 125)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3737,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4896,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u65 Z1704 65),(R Z5783 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 Z362 71),Z4088,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u54 Z1095 54),Z5243,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1924,Z6934,Z1924,Z1924⟩,Z2884⟩,⟨⟨(R u44 Z559 44),Z4434,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1288,Z5383,Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z7594 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z780,(R Z4781 u120 120),Z780,Z780⟩,⟨Z1584,Z5623,Z1584,Z1584⟩,Z2403⟩,⟨⟨Z291,Z3800,Z291,Z291⟩,⟨(R u84 Z948 84),Z4966,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u114 (R u100 Z1754 100) 114),(R Z5820 u120 120),(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,Z2655⟩,⟨⟨(R u65 Z422 65),Z4228,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),Z5281,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,(R Z7058 u28 28),Z1963,Z1963⟩,(R u121 Z2962 121)⟩,⟨⟨Z632,Z4556,Z632,Z632⟩,⟨Z1372,Z5421,Z1372,Z1372⟩,Z2171,Z3372⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z802,Z4819,Z802,Z802⟩,⟨Z1633,Z5718,Z1633,Z1633⟩,(R u127 Z2443 127)⟩,⟨⟨(R u7 Z312 7),Z3868,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5010,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u100 Z1845 100),Z6713,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u54 Z2729 54)⟩,⟨⟨Z473,Z4288,Z473,Z473⟩,⟨(R u71 Z1172 71),Z5313,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R Z7191 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4608,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1431 84),Z5474,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2238 u75 75) u108 108),Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z847 65),Z4864,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1656,Z5748,Z1656,Z1656⟩,Z2500⟩,⟨⟨(R u71 Z330 71),Z4010,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1056,(R Z5051 u120 120),Z1056,Z1056⟩,⟨Z1893,(R Z6891 u28 28),Z1893,Z1893⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨Z492,(R Z4360 u120 120),Z492,Z492⟩,⟨(R u84 Z1225 84),Z5348,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2052 u36 36),Z7309,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u127 Z3247 127)⟩,⟨⟨Z696,Z4660,Z696,Z696⟩,⟨Z1484,Z5535,Z1484,Z1484⟩,(R u44 (R Z2267 u36 36) 44),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z740 71),Z4744,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1555,Z5604,Z1555,Z1555⟩,(R u126 Z2377 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3752,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u114 Z908 114),Z4921,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z5793 u120 120),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R (R (R u114 Z2610 114) u116 116) u122 122)⟩,⟨⟨(R u71 Z366 71),Z4116,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,Z5261,Z1108,Z1108⟩,⟨(R u54 Z1930 54),Z6971,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u54 Z2891 54)⟩,⟨⟨Z584,Z4451,Z584,Z584⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5390,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z787,Z4788,Z787,Z787⟩,⟨(R u127 Z1589 127),Z5634,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2426 u63 63)⟩,⟨⟨Z295,Z3824,Z295,Z295⟩,⟨(R u84 Z997 84),(R Z4976 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u114 Z1758 114),Z5830,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2659⟩,⟨⟨Z440,(R Z4244 u120 120),Z440,Z440⟩,⟨(R u7 Z1143 7),Z5288,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u118 118),Z7083,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨Z644,Z4571,Z644,Z644⟩,⟨(R Z1388 u75 75),Z5436,(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R Z2187 u122 122),Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z806,Z4831,Z806,Z806⟩,⟨Z1640,Z5723,Z1640,Z1640⟩,Z2454⟩,⟨⟨(R u7 Z317 7),Z3955,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1023,Z5017,Z1023,Z1023⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z6769 u28 28),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,Z2761⟩,⟨⟨Z480,(R Z4301 u120 120),Z480,Z480⟩,⟨Z1191,Z5323,Z1191,Z1191⟩,⟨(R u71 Z2012 71),(R (R Z7248 u28 28) u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,⟨⟨Z680,Z4616,Z680,Z680⟩,⟨(R u84 Z1437 84),Z5483,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u44 Z2243 44),Z3428⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨(R u65 Z854 65),Z4869,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z5757,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2504⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,⟨Z1070,Z5201,Z1070,Z1070⟩,⟨Z1900,Z6895,Z1900,Z1900⟩,Z2838⟩,⟨⟨Z515,Z4382,Z515,Z515⟩,⟨(R u57 Z1242 57),Z5364,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2057 100),Z7334,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u127 Z3257 127)⟩,⟨⟨Z702,Z4695,Z702,Z702⟩,⟨(R Z1497 u125 125),Z5544,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2316 u46 46) u61 61),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,Z4749,Z758,Z758⟩,⟨Z1574,Z5609,Z1574,Z1574⟩,(R u126 Z2386 126)⟩,⟨⟨Z267,Z3757,Z267,Z267⟩,⟨Z935,Z4942,Z935,Z935⟩,⟨(R u100 Z1740 100),Z5800,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2619⟩,⟨⟨(R u71 Z370 71),Z4210,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1119,Z5268,Z1119,Z1119⟩,⟨(R u54 Z1940 54),(R Z7038 u75 75),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z4526,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R Z1338 u122 122),Z5399,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2125 121),(R Z7749 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z794,Z4792,Z794,Z794⟩,⟨(R u127 Z1597 127),(R Z5647 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u127 Z2430 127)⟩,⟨⟨(R u7 Z302 7),Z3854,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1002 84),(R Z4988 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1789 u36 36),Z5843,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2663 u116 116)⟩,⟨⟨Z457,Z4262,Z457,Z457⟩,⟨(R u7 Z1149 7),(R Z5295 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z7109,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z650,Z4582,Z650,Z650⟩,⟨(R Z1392 u75 75),Z5464,(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u44 Z2194 44),Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z810,Z4850,Z810,Z810⟩,⟨Z1646,Z5730,Z1646,Z1646⟩,(R u44 Z2472 44)⟩,⟨⟨(R u71 Z321 71),Z3985,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1038,Z5024,Z1038,Z1038⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z6839 u28 28),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z484,Z4326,Z484,Z484⟩,⟨(R Z1205 u20 20),Z5333,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z7254 u28 28) u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,⟨⟨Z684,Z4632,Z684,Z684⟩,⟨Z1447,Z5492,Z1447,Z1447⟩,(R u44 Z2249 44),Z3445⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3713,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z887 u20 20) u50 50),Z4874,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u65 Z1689 65),(R Z5765 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u114 Z2535 114) 121)⟩,⟨⟨(R u7 Z338 7),Z4036,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1075,Z5211,Z1075,Z1075⟩,⟨Z1908,Z6900,Z1908,Z1908⟩,(R u127 Z2862 127)⟩,⟨⟨Z546,Z4396,Z546,Z546⟩,⟨(R u121 Z1270 121),(R Z5370 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2069 100),(R Z7491 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 Z707 7),(R Z4700 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1533 126),Z5555,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2323,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z719 7),(R Z4712 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1542 126),(R Z5569 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2336⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3732,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u114 Z899 114),(R Z4886 u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u65 Z1700 65),Z5772,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 Z343 7),Z4060,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1082,Z5230,Z1082,Z1082⟩,⟨Z1921,Z6920,Z1921,Z1921⟩,(R u127 Z2868 127)⟩,⟨⟨(R u44 Z553 44),Z4426,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u121 Z1279 121),Z5378,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R Z7590 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,Z4775,Z774,Z774⟩,⟨Z1581,Z5615,Z1581,Z1581⟩,(R u126 Z2394 126)⟩,⟨⟨Z287,Z3784,Z287,Z287⟩,⟨Z943,Z4952,Z943,Z943⟩,⟨(R u100 Z1749 100),(R Z5814 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2635⟩,⟨⟨(R u1 Z398 1),Z4220,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u118 118),Z5275,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1955,Z7054,Z1955,Z1955⟩,(R u121 Z2956 121)⟩,⟨⟨Z625,(R Z4544 u120 120),Z625,Z625⟩,⟨(R Z1363 u28 28),(R Z5412 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2140 44),(R (R Z7768 u28 28) u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z799,Z4809,Z799,Z799⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5713,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u127 Z2437 127)⟩,⟨⟨(R u7 Z308 7),Z3863,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1013 84),Z5007,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z1796 100),Z5864,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2719⟩,⟨⟨Z469,Z4278,Z469,Z469⟩,⟨(R u71 Z1167 71),(R Z5307 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R Z7176 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z657,Z4603,Z657,Z657⟩,⟨Z1426,(R Z5470 u120 120),Z1426,Z1426⟩,Z2232,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z840 65),Z4859,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1653,(R Z5744 u120 120),Z1653,Z1653⟩,Z2489⟩,⟨⟨(R u71 Z327 71),Z4000,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1051,(R Z5039 u120 120),Z1051,Z1051⟩,⟨Z1876,Z6888,Z1876,Z1876⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨Z489,Z4342,Z489,Z489⟩,⟨(R u84 Z1219 84),Z5342,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2032,Z7296,Z2032,Z2032⟩,(R u127 Z3243 127)⟩,⟨⟨Z692,Z4644,Z692,Z692⟩,⟨(R (R Z1472 u30 30) u61 61),Z5519,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u44 Z2261 44),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z725 7),Z4734,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1547,(R Z5581 u120 120),Z1547,Z1547⟩,(R Z2345 u125 125)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3739,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z4898 u120 120),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1712,(R Z5786 u120 120),Z1712,Z1712⟩,(R u114 Z2596 114)⟩,⟨⟨(R u71 Z363 71),Z4103,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,(R Z5244 u120 120),Z1103,Z1103⟩,⟨Z1925,(R Z6936 u28 28),Z1925,Z1925⟩,Z2885⟩,⟨⟨(R u44 Z561 44),Z4436,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5386,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2102 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z782,Z4782,Z782,Z782⟩,⟨Z1585,Z5625,Z1585,Z1585⟩,Z2412⟩,⟨⟨Z292,Z3818,Z292,Z292⟩,⟨(R u84 Z950 84),Z4969,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u114 Z1755 114),Z5821,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2656⟩,⟨⟨(R u65 Z430 65),Z4235,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),(R Z5282 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1965,Z7070,Z1965,Z1965⟩,(R u121 Z2963 121)⟩,⟨⟨Z635,Z4562,Z635,Z635⟩,⟨Z1376,(R Z5428 u120 120),Z1376,Z1376⟩,(R (R Z2183 u108 108) u122 122),Z3373⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z803,Z4827,Z803,Z803⟩,⟨Z1635,Z5720,Z1635,Z1635⟩,(R u127 Z2444 127)⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5012,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u100 Z1848 100),Z6737,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2735⟩,⟨⟨Z476,Z4295,Z476,Z476⟩,⟨(R u71 Z1174 71),Z5314,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R (R Z7192 u28 28) u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4610 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1432,Z5477,Z1432,Z1432⟩,(R (R Z2239 u75 75) u108 108),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z849 65),(R Z4865 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1657,(R Z5750 u120 120),Z1657,Z1657⟩,(R Z2501 u108 108)⟩,⟨⟨(R u71 Z331 71),Z4012,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1058,(R Z5054 u120 120),Z1058,Z1058⟩,⟨Z1894,Z6892,Z1894,Z1894⟩,Z2825⟩,⟨⟨Z499,Z4362,Z499,Z499⟩,⟨(R Z1232 u120 120),(R Z5349 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2053 u36 36),Z7320,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u127 Z3254 127)⟩,⟨⟨Z699,(R Z4662 u120 120),Z699,Z699⟩,⟨Z1487,Z5538,Z1487,Z1487⟩,(R u44 (R Z2268 u36 36) 44),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z745 71),Z4746,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1556,(R Z5605 u120 120),Z1556,Z1556⟩,(R u126 Z2380 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3753,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u114 Z909 114),Z4927,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1736 u36 36) u50 50),Z5797,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨⟨(R u71 Z367 71),Z4192,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1110,Z5264,Z1110,Z1110⟩,⟨Z1931,(R Z6992 u28 28),Z1931,Z1931⟩,(R u54 Z2894 54)⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z4458 u120 120),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1328,Z5393,Z1328,Z1328⟩,⟨(R u121 Z2119 121),(R Z7734 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3608,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z788,Z4789,Z788,Z788⟩,⟨(R u127 Z1592 127),(R Z5635 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2427 u63 63)⟩,⟨⟨Z296,Z3825,Z296,Z296⟩,⟨(R u84 Z998 84),Z4981,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,(R Z5832 u120 120),Z1765,Z1765⟩,(R Z2660 u116 116)⟩,⟨⟨Z452,Z4246,Z452,Z452⟩,⟨(R u7 Z1145 7),(R Z5289 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1975 u118 118),Z7095,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨Z646,Z4574,Z646,Z646⟩,⟨Z1389,Z5457,Z1389,Z1389⟩,(R (R Z2188 u108 108) u122 122),Z3380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z807,(R Z4835 u120 120),Z807,Z807⟩,⟨Z1642,Z5727,Z1642,Z1642⟩,(R u44 Z2459 44)⟩,⟨⟨(R u71 Z318 71),Z3976,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1025,(R Z5018 u120 120),Z1025,Z1025⟩,⟨(R (R u100 Z1866 100) u108 108),Z6782,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2764⟩,⟨⟨Z481,(R Z4304 u120 120),Z481,Z481⟩,⟨Z1197,(R Z5324 u120 120),Z1197,Z1197⟩,⟨(R u71 Z2013 71),(R (R Z7249 u28 28) u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z681,Z4624,Z681,Z681⟩,⟨(R u84 Z1438 84),Z5484,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u44 Z2245 44),Z3430⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3707,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z856 65),Z4871,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R Z5758 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2505 u108 108)⟩,⟨⟨(R u7 Z335 7),Z4024,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1072,Z5203,Z1072,Z1072⟩,⟨Z1902,Z6896,Z1902,Z1902⟩,(R Z2847 u63 63)⟩,⟨⟨Z517,Z4384,Z517,Z517⟩,⟨(R u57 Z1248 57),Z5365,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,(R Z7356 u28 28),Z2058,Z2058⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z703,Z4696,Z703,Z703⟩,⟨(R Z1498 u125 125),Z5547,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2318 u46 46) u61 61),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z770,Z4768,Z770,Z770⟩,⟨(R Z1577 u63 63),Z5610,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u126 Z2388 126)⟩,⟨⟨Z268,Z3759,Z268,Z268⟩,⟨(R Z938 u20 20),Z4945,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u114 (R u100 Z1741 100) 114),Z5807,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,Z2620⟩,⟨⟨Z386,Z4212,Z386,Z386⟩,⟨(R Z1124 u118 118),Z5270,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u54 Z1943 54),(R Z7041 u75 75),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u57 Z2946 57)⟩,⟨⟨Z599,Z4535,Z599,Z599⟩,⟨(R Z1339 u122 122),(R Z5400 u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2126 121),(R Z7751 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z795,(R Z4796 u120 120),Z795,Z795⟩,⟨(R u127 Z1598 127),Z5648,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2431⟩,⟨⟨(R u7 Z303 7),Z3858,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1004 84),Z4989,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1790 u36 36),Z5845,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2664 u116 116)⟩,⟨⟨Z459,Z4264,Z459,Z459⟩,⟨(R u71 Z1158 71),Z5296,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z7119,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z651,Z4584,Z651,Z651⟩,⟨(R Z1393 u75 75),Z5465,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u44 Z2196 44),Z3386⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z811,Z4852,Z811,Z811⟩,⟨Z1649,Z5734,Z1649,Z1649⟩,(R (R Z2478 u46 46) u64 64)⟩,⟨⟨(R u71 Z322 71),Z3987,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,Z5025,Z1044,Z1044⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z6884 u75 75),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z485,Z4329,Z485,Z485⟩,⟨(R Z1207 u20 20),Z5336,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2021 71),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3202 126)⟩,⟨⟨Z685,Z4634,Z685,Z685⟩,⟨Z1461,(R Z5500 u120 120),Z1461,Z1461⟩,(R u44 Z2252 44),Z3446⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3725,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z888 u20 20) u50 50),Z4876,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u65 Z1692 65),Z5766,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u114 Z2538 114) 121)⟩,⟨⟨(R u7 Z339 7),(R Z4038 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,Z5214,Z1076,Z1076⟩,⟨Z1911,(R Z6901 u75 75),Z1911,Z1911⟩,Z2863⟩,⟨⟨Z547,Z4403,Z547,Z547⟩,⟨(R u121 Z1271 121),Z5371,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,(R Z7568 u28 28),Z2071,Z2071⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z710 7),Z4702,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1535 126),(R Z5556 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2325,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z720 7),Z4716,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1544 126),Z5570,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2339⟩,⟨⟨Z194,Z3733,Z194,Z194⟩,⟨(R u84 Z901 84),Z4887,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1701 65),Z5779,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z344 7),Z4084,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,Z5231,Z1088,Z1088⟩,⟨Z1922,(R Z6922 u28 28),Z1922,Z1922⟩,(R u127 Z2869 127)⟩,⟨⟨(R u44 Z555 44),Z4430,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u121 Z1280 121),(R Z5379 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z7591 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z777,Z4777,Z777,Z777⟩,⟨Z1582,Z5618,Z1582,Z1582⟩,Z2396⟩,⟨⟨Z288,Z3795,Z288,Z288⟩,⟨(R u84 Z945 84),Z4956,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z5818,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,Z2651⟩,⟨⟨(R u65 Z418 65),Z4224,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,Z5278,Z1129,Z1129⟩,⟨Z1957,Z7056,Z1957,Z1957⟩,(R u121 Z2957 121)⟩,⟨⟨Z629,Z4546,Z629,Z629⟩,⟨(R Z1364 u28 28),Z5413,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u44 Z2151 44),Z3357⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z800,(R Z4810 u120 120),Z800,Z800⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5714 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u127 Z2439 127)⟩,⟨⟨(R u7 Z309 7),Z3864,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),Z5008,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z1799 100),(R Z5866 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u54 Z2725 54)⟩,⟨⟨Z470,Z4284,Z470,Z470⟩,⟨(R u71 Z1169 71),Z5308,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),(R (R Z7178 u28 28) u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z663,Z4604,Z663,Z663⟩,⟨Z1427,Z5471,Z1427,Z1427⟩,(R Z2236 u108 108),Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z843 65),Z4861,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1654,Z5745,Z1654,Z1654⟩,Z2490⟩,⟨⟨(R u71 Z328 71),Z4006,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1053,(R Z5048 u120 120),Z1053,Z1053⟩,⟨Z1879,Z6889,Z1879,Z1879⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨Z490,Z4350,Z490,Z490⟩,⟨(R u84 Z1220 84),Z5343,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2038,(R Z7297 u28 28),Z2038,Z2038⟩,(R u127 Z3245 127)⟩,⟨⟨Z693,Z4654,Z693,Z693⟩,⟨Z1475,Z5532,Z1475,Z1475⟩,(R u44 (R Z2264 u36 36) 44),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z733 71),Z4737,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,Z5582,Z1553,Z1553⟩,(R Z2346 u125 125)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3741,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4899,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R (R Z1733 u36 36) u50 50),Z5791,(R (R Z1733 u36 36) u50 50),(R (R Z1733 u36 36) u50 50)⟩,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z364 71),Z4108,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1105,Z5245,Z1105,Z1105⟩,⟨(R u54 Z1927 54),Z6937,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2888⟩,⟨⟨(R u44 Z564 44),Z4441,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5387 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),(R Z7596 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z783,Z4785,Z783,Z783⟩,⟨(R u127 Z1586 127),Z5630,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2423⟩,⟨⟨Z293,Z3821,Z293,Z293⟩,⟨(R u84 Z952 84),Z4972,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1756,Z5828,Z1756,Z1756⟩,Z2657⟩,⟨⟨(R u65 Z431 65),Z4236,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z5283,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1971 u118 118),(R Z7072 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z638,Z4564,Z638,Z638⟩,⟨Z1378,Z5429,Z1378,Z1378⟩,(R (R Z2185 u108 108) u122 122),Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z804,Z4828,Z804,Z804⟩,⟨Z1637,Z5721,Z1637,Z1637⟩,(R u127 Z2446 127)⟩,⟨⟨(R u7 Z315 7),Z3881,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5013,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u100 Z1851 100),(R Z6738 u28 28),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2757⟩,⟨⟨Z478,Z4298,Z478,Z478⟩,⟨(R u71 Z1175 71),Z5317,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),(R Z7195 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3071⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4612 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1434 84),(R Z5478 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2240 u75 75) u108 108),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3692,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),Z4866,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1658,Z5754,Z1658,Z1658⟩,(R Z2502 u108 108)⟩,⟨⟨(R u71 Z332 71),Z4014,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1060,Z5197,Z1060,Z1060⟩,⟨Z1897,Z6893,Z1897,Z1897⟩,Z2828⟩,⟨⟨Z503,Z4364,Z503,Z503⟩,⟨Z1235,Z5350,Z1235,Z1235⟩,⟨(R Z2055 u36 36),(R Z7322 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z3255 127)⟩,⟨⟨Z700,Z4666,Z700,Z700⟩,⟨(R Z1495 u125 125),(R Z5539 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2295,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3551,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z746 71),Z4747,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1558,Z5606,Z1558,Z1558⟩,(R u126 Z2382 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3754,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u114 Z910 114),Z4932,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R (R Z1738 u36 36) u50 50),Z5798,(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z368 71),Z4196,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5265 u120 120),Z1114,Z1114⟩,⟨(R u54 Z1934 54),(R (R Z6999 u28 28) u116 116),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2897⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4462,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R Z1336 u122 122),(R Z5394 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2121 121),(R Z7736 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3609,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z790,Z4790,Z790,Z790⟩,⟨(R u127 Z1594 127),Z5636,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2428⟩,⟨⟨Z297,Z3833,Z297,Z297⟩,⟨(R u84 Z999 84),Z4984,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1787 u36 36),Z5833,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2661 u116 116)⟩,⟨⟨Z453,Z4248,Z453,Z453⟩,⟨(R u7 Z1146 7),Z5290,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u118 118),(R Z7097 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨Z647,Z4576,Z647,Z647⟩,⟨(R Z1390 u75 75),Z5460,(R Z1390 u75 75),(R Z1390 u75 75)⟩,Z2189,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z808,Z4836,Z808,Z808⟩,⟨Z1643,Z5728,Z1643,Z1643⟩,(R u44 Z2461 44)⟩,⟨⟨(R u71 Z319 71),Z3982,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1028,Z5019,Z1028,Z1028⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6783 u28 28),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z482,Z4306,Z482,Z482⟩,⟨Z1198,Z5327,Z1198,Z1198⟩,⟨(R u71 Z2016 71),(R (R Z7250 u28 28) u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨Z682,Z4630,Z682,Z682⟩,⟨(R u84 Z1440 84),(R Z5485 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u44 Z2246 44),Z3441⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3708,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z859,Z4872,Z859,Z859⟩,⟨(R u1 Z1672 1),Z5759,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2506 u108 108)⟩,⟨⟨(R u7 Z336 7),Z4031,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1073,Z5204,Z1073,Z1073⟩,⟨Z1903,Z6898,Z1903,Z1903⟩,Z2848⟩,⟨⟨Z518,Z4386,Z518,Z518⟩,⟨(R u121 Z1265 121),Z5366,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z2061 100),(R Z7357 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z704,(R Z4698 u120 120),Z704,Z704⟩,⟨(R Z1499 u125 125),(R Z5548 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2319 u46 46) u61 61),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,Z4771,Z771,Z771⟩,⟨(R Z1578 u63 63),Z5612,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u126 Z2390 126)⟩,⟨⟨Z269,Z3762,Z269,Z269⟩,⟨(R Z940 u20 20),Z4948,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1743,(R Z5808 u120 120),Z1743,Z1743⟩,Z2623⟩,⟨⟨Z387,Z4214,Z387,Z387⟩,⟨(R Z1125 u118 118),Z5272,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1951,(R Z7042 u75 75),Z1951,Z1951⟩,(R u57 Z2947 57)⟩,⟨⟨Z609,Z4536,Z609,Z609⟩,⟨(R Z1340 u122 122),Z5401,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2128 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z796,Z4797,Z796,Z796⟩,⟨Z1600,(R Z5650 u120 120),Z1600,Z1600⟩,(R u127 Z2433 127)⟩,⟨⟨(R u7 Z304 7),Z3859,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1007 84),Z5002,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1791,(R Z5847 u120 120),Z1791,Z1791⟩,Z2671⟩,⟨⟨Z461,Z4272,Z461,Z461⟩,⟨(R u71 Z1161 71),Z5303,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z7121,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3047 121)⟩,⟨⟨Z652,Z4594,Z652,Z652⟩,⟨Z1421,Z5466,Z1421,Z1421⟩,(R u44 Z2198 44),Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z814 1),Z4855,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,(R Z5735 u120 120),Z1650,Z1650⟩,Z2482⟩,⟨⟨(R u71 Z324 71),Z3988,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,(R Z5026 u120 120),Z1046,Z1046⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,(R Z2771 u125 125)⟩,⟨⟨Z486,Z4330,Z486,Z486⟩,⟨(R Z1208 u20 20),(R Z5337 u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2022 71),(R Z7258 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z689,Z4636,Z689,Z689⟩,⟨(R (R Z1469 u30 30) u61 61),Z5501,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u44 Z2254 44),Z3447⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3727,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z891 84),(R Z4880 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1694 65),Z5769,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 (R u114 Z2541 114) 121)⟩,⟨⟨(R u7 Z340 7),Z4042,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,Z5218,Z1077,Z1077⟩,⟨Z1914,(R (R Z6907 u28 28) u75 75),Z1914,Z1914⟩,Z2864⟩,⟨⟨Z548,(R Z4412 u120 120),Z548,Z548⟩,⟨(R u121 Z1274 121),Z5373,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2074 100),(R Z7578 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z713 7),Z4703,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1536 126),(R Z5563 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2330,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z722 7),(R Z4722 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1545 126),(R Z5578 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2342 u125 125)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3735,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z902 84),Z4894,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),Z5781,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 Z361 71),Z4086,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u54 Z1089 54),(R Z5232 u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1923,Z6926,Z1923,Z1923⟩,(R Z2874 u120 120)⟩,⟨⟨Z557,Z4432,Z557,Z557⟩,⟨Z1282,Z5380,Z1282,Z1282⟩,⟨(R u57 Z2095 57),(R Z7592 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z779,Z4780,Z779,Z779⟩,⟨(R u127 Z1583 127),Z5621,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2401⟩,⟨⟨Z289,Z3799,Z289,Z289⟩,⟨(R u84 Z947 84),Z4959,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z5819,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,Z2652⟩,⟨⟨(R u65 Z421 65),Z4226,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),Z5280,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1959,Z7057,Z1959,Z1959⟩,(R u121 Z2961 121)⟩,⟨⟨Z631,Z4554,Z631,Z631⟩,⟨Z1369,(R Z5415 u120 120),Z1369,Z1369⟩,(R (R Z2161 u46 46) u58 58),Z3359⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z801,Z4816,Z801,Z801⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5715,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2440⟩,⟨⟨(R u7 Z310 7),Z3866,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5009 u120 120),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1817,(R Z5869 u120 120),Z1817,Z1817⟩,(R u54 Z2726 54)⟩,⟨⟨Z472,Z4286,Z472,Z472⟩,⟨(R u71 Z1171 71),(R Z5310 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R Z7190 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4606,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1428 84),Z5473,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R Z2237 u75 75) u108 108),Z3420⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z845 65),Z4863,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1655,(R Z5747 u120 120),Z1655,Z1655⟩,Z2495⟩,⟨⟨(R u71 Z329 71),Z4008,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1054,Z5049,Z1054,Z1054⟩,⟨Z1885,Z6890,Z1885,Z1885⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨Z491,(R Z4358 u120 120),Z491,Z491⟩,⟨Z1222,Z5345,Z1222,Z1222⟩,⟨Z2044,Z7308,Z2044,Z2044⟩,(R u127 Z3246 127)⟩,⟨⟨Z695,Z4655,Z695,Z695⟩,⟨Z1476,Z5533,Z1476,Z1476⟩,(R u44 (R Z2266 u36 36) 44),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z739 71),Z4741,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,Z5598,Z1554,Z1554⟩,(R Z2347 u125 125)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3750,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z907,(R Z4901 u120 120),Z907,Z907⟩,⟨(R Z1734 u36 36),Z5792,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z365 71),Z4114,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1107,Z5258,Z1107,Z1107⟩,⟨Z1928,(R Z6961 u28 28),Z1928,Z1928⟩,(R u54 Z2890 54)⟩,⟨⟨Z583,Z4444,Z583,Z583⟩,⟨(R (R Z1312 u28 28) u58 58),Z5388,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2115 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z785,Z4786,Z785,Z785⟩,⟨(R u127 Z1588 127),Z5633,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2425 u63 63)⟩,⟨⟨Z294,Z3823,Z294,Z294⟩,⟨Z969,Z4975,Z969,Z969⟩,⟨(R u114 Z1757 114),(R Z5829 u120 120),(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2658⟩,⟨⟨(R Z436 u75 75),Z4240,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u7 Z1141 7),Z5287,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u118 118),Z7073,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3018⟩,⟨⟨Z641,Z4570,Z641,Z641⟩,⟨Z1385,Z5433,Z1385,Z1385⟩,(R (R Z2186 u108 108) u122 122),Z3376⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z805,Z4829,Z805,Z805⟩,⟨Z1638,(R Z5722 u120 120),Z1638,Z1638⟩,Z2449⟩,⟨⟨(R u7 Z316 7),Z3898,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5014,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u100 Z1857 100),(R (R Z6754 u28 28) u75 75),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2758⟩,⟨⟨Z479,Z4300,Z479,Z479⟩,⟨Z1182,Z5320,Z1182,Z1182⟩,⟨(R u71 Z2010 71),(R (R Z7217 u28 28) u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z679,Z4614,Z679,Z679⟩,⟨(R u84 Z1435 84),Z5481,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2241 u75 75),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3694,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),Z4868,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,Z5756,Z1659,Z1659⟩,(R Z2503 u108 108)⟩,⟨⟨(R u71 Z333 71),Z4020,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1064,Z5198,Z1064,Z1064⟩,⟨Z1899,Z6894,Z1899,Z1899⟩,Z2832⟩,⟨⟨Z514,Z4372,Z514,Z514⟩,⟨(R u57 Z1239 57),Z5363,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2056 u36 36),Z7332,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u127 Z3256 127)⟩,⟨⟨Z701,Z4668,Z701,Z701⟩,⟨(R Z1496 u125 125),Z5540,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2310,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z4748 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1564,Z5608,Z1564,Z1564⟩,(R u126 Z2384 126)⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z917,Z4933,Z917,Z917⟩,⟨(R u100 Z1739 100),(R Z5799 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2613⟩,⟨⟨(R u71 Z369 71),Z4200,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1116,Z5266,Z1116,Z1116⟩,⟨Z1937,(R Z7037 u75 75),Z1937,Z1937⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4518,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R Z1337 u122 122),Z5395,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2123 121),(R Z7738 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3327⟩⟩,⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨Z791,Z4791,Z791,Z791⟩,⟨(R u127 Z1595 127),Z5645,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2429⟩,⟨⟨Z298,Z3835,Z298,Z298⟩,⟨(R u84 Z1001 84),Z4987,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1788 u36 36),(R Z5835 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2662 u116 116)⟩,⟨⟨Z456,Z4256,Z456,Z456⟩,⟨(R u7 Z1148 7),Z5294,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z7107,Z1977,Z1977⟩,(R u57 Z3034 57)⟩,⟨⟨Z649,(R Z4578 u120 120),Z649,Z649⟩,⟨(R Z1391 u75 75),(R Z5461 u120 120),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u44 Z2191 44),Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z809,Z4849,Z809,Z809⟩,⟨Z1644,(R Z5729 u120 120),Z1644,Z1644⟩,Z2463⟩,⟨⟨(R u71 Z320 71),Z3984,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,Z5022,Z1032,Z1032⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6808 u28 28),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z483,Z4308,Z483,Z483⟩,⟨(R Z1203 u20 20),Z5330,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),(R (R Z7252 u28 28) u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨Z683,Z4631,Z683,Z683⟩,⟨Z1443,Z5490,Z1443,Z1443⟩,(R u44 Z2248 44),Z3443⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3710,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z864,(R Z4873 u120 120),Z864,Z864⟩,⟨(R u1 Z1675 1),Z5761,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 Z337 7),Z4034,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1074,(R Z5205 u120 120),Z1074,Z1074⟩,⟨Z1905,(R Z6899 u116 116),Z1905,Z1905⟩,(R Z2850 u63 63)⟩,⟨⟨Z519,Z4388,Z519,Z519⟩,⟨(R u121 Z1268 121),Z5369,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2067 100),(R Z7413 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z705,(R Z4699 u120 120),Z705,Z705⟩,⟨(R u126 Z1530 126),Z5549,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2320 u46 46) u61 61),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z772,Z4773,Z772,Z772⟩,⟨(R Z1579 u63 63),Z5613,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u126 Z2391 126)⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨(R Z941 u20 20),(R Z4949 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u114 Z1744 114),Z5809,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2629⟩,⟨⟨(R u1 Z389 1),Z4216,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u118 118),Z5273,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1952,(R (R Z7043 u28 28) u75 75),Z1952,Z1952⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z620,Z4540,Z620,Z620⟩,⟨Z1341,Z5408,Z1341,Z1341⟩,⟨Z2131,(R Z7753 u28 28),Z2131,Z2131⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,Z4802,Z797,Z797⟩,⟨Z1606,Z5708,Z1606,Z1606⟩,Z2434⟩,⟨⟨(R u7 Z305 7),Z3860,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1008 84),Z5003,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1793 100),(R Z5850 u120 120),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R (R Z2689 u20 20) u36 36) u50 50)⟩,⟨⟨Z462,Z4274,Z462,Z462⟩,⟨(R u71 Z1163 71),(R Z5304 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),(R (R Z7135 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z653,Z4596,Z653,Z653⟩,⟨(R u84 Z1422 84),Z5468,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2207,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z817 1),(R Z4856 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1651,Z5736,Z1651,Z1651⟩,Z2484⟩,⟨⟨(R u71 Z325 71),Z3992,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1047,Z5029,Z1047,Z1047⟩,⟨Z1873,Z6886,Z1873,Z1873⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨Z487,Z4334,Z487,Z487⟩,⟨(R u84 Z1209 84),Z5338,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2023 71),Z7293,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z690,(R Z4640 u120 120),Z690,Z690⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5503 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u44 Z2255 44),Z3449⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3729,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4884,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u65 Z1695 65),Z5770,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 (R u114 Z2542 114) 121)⟩,⟨⟨(R u7 Z341 7),Z4044,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1079,(R Z5219 u120 120),Z1079,Z1079⟩,⟨Z1919,Z6917,Z1919,Z1919⟩,(R u127 Z2865 127)⟩,⟨⟨(R u44 Z550 44),Z4414,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u121 Z1276 121),Z5374,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2080 u120 120),(R Z7588 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z714 7),Z4704,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1539 126),Z5564,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2332,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31189 ok31189)
