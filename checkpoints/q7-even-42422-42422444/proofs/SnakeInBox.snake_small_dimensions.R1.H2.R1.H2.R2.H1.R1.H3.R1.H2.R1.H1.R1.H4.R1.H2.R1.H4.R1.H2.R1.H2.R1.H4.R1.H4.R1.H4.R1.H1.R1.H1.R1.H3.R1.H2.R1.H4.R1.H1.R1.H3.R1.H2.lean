import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s37985 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457353) (lf 101165808386068) (lf 90117)) (node (lf 11208532131) (lf 1008922874092453972) (lf 108863999754288) (lf 11208532131)) (node (lf 44535120453641) (lf 9371900847131911159852) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273252903) (lf 1103492969312894996) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9740205143286557491204) (lf 3416479) (lf 7674539171474529533974) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 94562832187416) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 9371972909123995729972) (lf 13893198023) (lf 13893198023)) (node (lf 1958063) (lf 5534689829625983565832) (lf 1958063) (lf 1958063))) (node (node (lf 14027071633) (lf 954848888546885643) (lf 6272640667264605274138) (lf 14027071633)) (node (lf 65425170161703) (lf 1117015860944044056) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577650887) (lf 1008922871206674490) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 909801896485978120) (lf 16712130793) (lf 16712130793))) (node (node (lf 120407060603027) (lf 100059450884107) (lf 828755800930730020) (lf 120407060603027)) (node (lf 12752224416) (lf 8412697168098940895260) (lf 12752224416) (lf 12752224416)) (node (lf 123710025195679) (lf 9150611993433217990732) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522841) (lf 855771899526365196) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1138823) (lf 3539285) (lf 7231871355800711905300) (lf 1138823)) (node (lf 12148121765) (lf 1035945568885194763) (lf 909831590682116158) (lf 12148121765)) (node (lf 13758980291) (lf 7527091336166825705524) (lf 13758980291) (lf 13758980291)) (node (lf 127008828350631) (lf 134705073881182) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000833945388945089052676) (lf 94567328481304) (lf 828753600967917590) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 981883680853491736) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 1026920777310076982) (lf 14027448525) (lf 14027448525)) (node (lf 974947) (lf 5682272789415183171592) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 810742494416699403) (lf 855774099891798052) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 8486276978811053899804) (lf 135802505322647) (lf 135802505322647)) (node (lf 16644833494) (lf 1117019159478976570) (lf 16644833494) (lf 16644833494)) (node (lf 140204310388927) (lf 7674728314962298044424) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 121506840682651) (lf 9060286522) (lf 765703199339659302) (lf 121506840682651)) (node (lf 14161633475) (lf 7527082324569524437036) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 8412697199984778100822) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 765688905688498188) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 936830091722620948) (lf 1409392645)) (node (lf 15503581351) (lf 1035951068658057312) (lf 999913478834339920) (lf 15503581351)) (node (lf 5167947789) (lf 981883680853655604) (lf 5167947789) (lf 5167947789)) (node (lf 1621361843598311524) (lf 134703462531120) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 385035) (lf 117653515730955) (lf 909828289865531414) (lf 385035)) (node (lf 1071961176664260774) (lf 119852807700504) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698602707) (lf 9150548930943806783542) (lf 14698602707) (lf 14698602707)) (node (lf 1108019663920054450) (lf 7305604282303086018568) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954862087519248530) (lf 1026915282100977708) (lf 108862389141552) (lf 954862087519248530)) (node (lf 34638576115739) (lf 9371765730346996776988) (lf 34638576115739) (lf 34638576115739)) (node (lf 999920078253867162) (lf 1008923970718318664) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3514795) (lf 720657313635139596) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 136348770959418) (lf 8191210143922015158310) (lf 1302559)) (node (lf 125908377182341) (lf 9150404810258172526636) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 9371981942711529554020) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 1044936278015803404) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 8560172037099036901396) (lf 7231862348606289805445)) (node (lf 1044936279761125512) (lf 1144040757645852683) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 990906280989720716) (lf 9150539922645040398388) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 15973761226) (lf 1103503967784779846) (lf 15973761226) (lf 15973761226))) (node (node (lf 1433759) (lf 139646432641035) (lf 7674755344256643710998) (lf 1433759)) (node (lf 1482805) (lf 1008918473160097816) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 112155286896698) (lf 14295802005) (lf 14295802005)) (node (lf 17114800375) (lf 7305649318299359805448) (lf 17114800375) (lf 17114800375))) (node (node (lf 963857191810515078) (lf 954862086377865268) (lf 1044942876427747396) (lf 963857191810515078)) (node (lf 11732696719070832476190) (lf 1144000075715379228) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690034767) (lf 1144040757645852744) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 6272568601973985820684) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 136347495497739) (lf 1044928579018031146) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 1116987273641525292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 1103496267042521096) (lf 7047258181) (lf 7047258181)) (node (lf 3211583) (lf 720658413683654676) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 909815095591780372) (lf 155659)) (node (lf 11476983971) (lf 1117009264881107028) (lf 127555697705008) (lf 11476983971)) (node (lf 57729259970569) (lf 8412697176895033917484) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798918) (lf 134700241125398) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1138699) (lf 3441023) (lf 101165808402454) (lf 1138699)) (node (lf 3288703013) (lf 981879282806915096) (lf 3288703013) (lf 3288703013)) (node (lf 16040714439) (lf 100060390441014) (lf 16040714439) (lf 16040714439)) (node (lf 17114718383) (lf 6124985639985762959368) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 981870486713761803) (lf 828755800259641370) (lf 1812111379)) (node (lf 105015777091763) (lf 1117019159478976536) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976533143) (lf 1008923970718318650) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007261) (lf 891813890416492552) (lf 2007261) (lf 2007261))) (node (node (lf 981871590655615114) (lf 954863182198259723) (lf 8560054952304818077732) (lf 981871590655615114)) (node (lf 4765294659) (lf 8412724189696705167388) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612375) (lf 8043744303011894837332) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277083) (lf 936836692819181580) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3490135) (lf 8191102047635353419796) (lf 1204363)) (node (lf 15369281669) (lf 1144031962157006934) (lf 909834889216999492) (lf 15369281669)) (node (lf 14698504387) (lf 9371765743541136310324) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 1103489671851704356) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293082253) (lf 100059182202891) (lf 765694403246637078) (lf 95118293082253)) (node (lf 7449485359) (lf 1116991671687872536) (lf 7449485359) (lf 7449485359)) (node (lf 14027432081) (lf 8043699250522946633782) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 675614714117668872) (lf 811059) (lf 811059))) (node (node (lf 29138736029701) (lf 94567328596012) (lf 101166211137574) (lf 29138736029701)) (node (lf 9076626847213796245654) (lf 7527082315773431414812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905947) (lf 981896874993221704) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204243271870) (lf 7453376393276635529224) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 103914654638229) (lf 116553870163979) (lf 891803990382477350) (lf 103914654638229)) (node (lf 46734143692867) (lf 8264952087519248678956) (lf 46734143692867) (lf 46734143692867)) (node (lf 23623114832) (lf 9372062999808240975958) (lf 23623114832) (lf 23623114832)) (node (lf 3326247) (lf 7453250294686092181516) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3424615) (lf 909828289731313684) (lf 4630683653)) (node (lf 11208532105) (lf 1144037459715145824) (lf 7453367415764194721854) (lf 11208532105)) (node (lf 114912724082829) (lf 1144013269854912564) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257893) (lf 134703329247300) (lf 15638257893) (lf 15638257893))) (node (node (lf 81605370723245044590002182) (lf 123154362794008) (lf 7305766419586253045782) (lf 81605370723245044590002182)) (node (lf 167129056133136) (lf 136347495383064) (lf 167129056133136) (lf 167129056133136)) (node (lf 14698569875) (lf 9150566945342316298294) (lf 14698569875) (lf 14698569875)) (node (lf 2007221) (lf 87970057420808) (lf 2007221) (lf 2007221))) (node (node (lf 1237015) (lf 1116987273641295883) (lf 107764488863812) (lf 1237015)) (node (lf 1414164371814563866) (lf 981870486714007580) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305051) (lf 1144031961552699464) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 666609713886167052) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 116557292929096) (lf 7453376409769309945894) (lf 4228112407)) (node (lf 1026937276495052932) (lf 954857684640153644) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789635) (lf 1103463281693196296) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 8560145011103226118156) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3506547) (lf 8191246162823429537812) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1144050654123114616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 8412679166894570913844) (lf 6376005711) (lf 6376005711)) (node (lf 827469) (lf 1103503968455868496) (lf 827469) (lf 827469))) (node (node (lf 1187857) (lf 810733703893778460) (lf 738678310154043418) (lf 1187857)) (node (lf 169328347742228) (lf 1144026463994478616) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641372183) (lf 123151745351738) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 7305658325498614562824) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 981883684142137396) (lf 999907979665588294) (lf 13745439023113)) (node (lf 17114325175) (lf 8486421093999130017820) (lf 17114325175) (lf 17114325175)) (node (lf 53332690001951) (lf 8486457149184428113996) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195157) (lf 7305586270103599759372) (lf 3195157) (lf 3195157))) (node (node (lf 15100813471) (lf 981896878281670732) (lf 936849888971980842) (lf 15100813471)) (node (lf 118211393151171) (lf 8043699245025388494892) (lf 118211393151171) (lf 118211393151171)) (node (lf 13134550210374361710628) (lf 1103463281961631756) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3350935) (lf 7305586274501646270484) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 6272631656766815633428) (lf 548883)) (node (lf 15235113123) (lf 1144030862041055243) (lf 1044939574134423600) (lf 15235113123)) (node (lf 12101532530700077006856) (lf 9150593961442522431532) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108608643271) (lf 1103509462121775126) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 614411) (lf 112159246352395) (lf 909815095725998102) (lf 614411)) (node (lf 95119232770189) (lf 1116987273641295896) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 1026920777309962294) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718383) (lf 7010429355525432049672) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 1026906483658555403) (lf 891813891624452122) (lf 10134659219)) (node (lf 105015777091735) (lf 6715389547731715719196) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101255893) (lf 1026940568519524410) (lf 15101255893) (lf 15101255893)) (node (lf 2089087) (lf 1044936277747367944) (lf 2089087) (lf 2089087))) (node (node (lf 15944730714125) (lf 1008906381149601846) (lf 882806693040783396) (lf 15944730714125)) (node (lf 6644359235) (lf 9150611967044938924060) (lf 6644359235) (lf 6644359235)) (node (lf 140202699579599) (lf 8412724220483030745172) (lf 140202699579599) (lf 140202699579599)) (node (lf 3440925) (lf 7010501415318493364236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3490139) (lf 7010528441314304147476) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1008926172627337306) (lf 909835988728627270) (lf 10846928735012479320070)) (node (lf 5436448843) (lf 981883680853540916) (lf 5436448843) (lf 5436448843)) (node (lf 9076843046387410583718) (lf 134702523793446) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6346382602072256233604) (lf 9328607256) (lf 8191120063133374562326) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 981884780365135896) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 9371864823832450269238) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 7305586267904576503816) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 918828891312324652) (lf 936839992696242214) (lf 83418980732527781374738436)) (node (lf 136901614297269) (lf 9150395794262824747036) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224209946) (lf 1117004865827602504) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3187075) (lf 7674755336560062316552) (lf 3187075) (lf 3187075))) (node (node (lf 103914386137229) (lf 119852807700491) (lf 891813892429758502) (lf 103914386137229)) (node (lf 55531042086981) (lf 9371756731943835041836) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321377) (lf 9371972930014716657754) (lf 15101321377) (lf 15101321377)) (node (lf 3260715) (lf 855760899175481356) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 1071957876316946452) (lf 11074084997)) (node (lf 15637733513) (lf 1035953267949748324) (lf 8191264200311683235902) (lf 15637733513)) (node (lf 121510062301381) (lf 8265060178308352278580) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016101) (lf 134706147819630) (lf 16712016101) (lf 16712016101))) (node (node (lf 1433745) (lf 125353654517784) (lf 7453367393773962166294) (lf 1433745)) (node (lf 3557187619) (lf 119852807815192) (lf 3557187619) (lf 3557187619)) (node (lf 186922681647124) (lf 9150593966940080570422) (lf 186922681647124) (lf 186922681647124)) (node (lf 8121147479) (lf 891800696276959240) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447000599) (lf 98959939239947) (lf 122058140024926) (lf 47832447000599)) (node (lf 1548445) (lf 1144000075715264540) (lf 1548445) (lf 1548445)) (node (lf 15101305045) (lf 1144034160575987784) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 7305577262904345001996) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 119856096297032) (lf 8191264187117543702566) (lf 10805829783)) (node (lf 47833655337027) (lf 1116987273641410604) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504007331) (lf 1103473177297993736) (lf 15504007331) (lf 15504007331)) (node (lf 3506487) (lf 8560181039900245147660) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1368199) (lf 3408249) (lf 8560226080294565445652) (lf 1368199)) (node (lf 11745468587) (lf 918820090991050776) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 8412697181293080428596) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 819740897712504843) (lf 101165808435226) (lf 3288473609)) (node (lf 101716973625493) (lf 1144030862041055256) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 954875276826345530) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781943) (lf 8560036922513145774088) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1035926879402246196) (lf 1044946174962630730) (lf 1269787)) (node (lf 140200551833759) (lf 8412670146501176623132) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451415) (lf 8412679180088710447180) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 6051225687487578062860) (lf 3211543) (lf 3211543))) (node (node (lf 15100813457) (lf 1035940071326973963) (lf 8560145027595900534826) (lf 15100813457)) (node (lf 1035941177349128326) (lf 9150503889449974857772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1099005867797004484) (lf 1103509461450686476) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3342661) (lf 6272586620770541846548) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 7674584206371291693076) (lf 1138821)) (node (lf 10773132750418740527108) (lf 1008923973335646294) (lf 936857579513495600) (lf 10773132750418740527108)) (node (lf 12175256455500821782538) (lf 9371972904725949218860) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135805324288199) (lf 16443179168) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1663115) (lf 85763786211339) (lf 6272631657866327261206) (lf 1663115)) (node (lf 95119165653132) (lf 98960878764056) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396576851988690042896) (lf 954863182198407222) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1949928) (lf 7674512142180183867400) (lf 1949928) (lf 1949928))) (node (node (lf 12013723795) (lf 1035913685531148316) (lf 7453340374375221149722) (lf 12013723795)) (node (lf 105015642841255) (lf 7822194192156302082076) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354475983060) (lf 1117015860944044090) (lf 136354475983060) (lf 136354475983060)) (node (lf 1720444884563640382) (lf 7453340364479616499720) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 156132597465100) (lf 1116992772206690358) (lf 7453340379872779288612) (lf 156132597465100)) (node (lf 15235326147) (lf 9372062967922403770396) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161194654) (lf 8486529211176512684116) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3195173) (lf 7305658327697637818380) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3342687) (lf 855765297221992468) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1117012563684425818) (lf 1071965575314260038) (lf 88859811120685952352403462)) (node (lf 5167996941) (lf 1144013269854797876) (lf 5167996941) (lf 5167996941)) (node (lf 66527500755045) (lf 1103509463195516966) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046286980775231620) (lf 116557292929048) (lf 999881586956959766) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 4832313368) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 9150539923744552026166) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 8559964864919107715080) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 963864887317676076) (lf 909820593955225642) (lf 117108525670533)) (node (lf 1515701) (lf 8043600157037493141532) (lf 1515701) (lf 1515701)) (node (lf 122610245066955) (lf 1026937269984591944) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 8560289124092278980616) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939732) (lf 125353654517818) (lf 1044936279760633894) (lf 8117414157133615939732)) (node (lf 117111747289283) (lf 7822239236948668891180) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890896033) (lf 9150612004428334268512) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211569) (lf 891813890684928012) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3260783) (lf 8191210134026410508308) (lf 13221601413)) (node (lf 15637880969) (lf 1144039659006836836) (lf 8191291225207982391364) (lf 15637880969)) (node (lf 990906280989769924) (lf 9371864822732938641460) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040878283) (lf 1103490773510832196) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695883) (lf 136348502523928) (lf 7453376400973216923670) (lf 1695883)) (node (lf 12148170899) (lf 139646433034264) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 9371972910223507357750) (lf 14295916741) (lf 14295916741)) (node (lf 8523800631) (lf 1044923083607834632) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279781031942) (lf 918833285130780683) (lf 1044939577892864062) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 1008892084880998428) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1035953265466703944) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 8559955859918876213260) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 125353654517832) (lf 101166478655530) (lf 12819095707)) (node (lf 56630687899719) (lf 963864884029227052) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258211) (lf 1103486371437723656) (lf 7047258211) (lf 7047258211)) (node (lf 3440955) (lf 8560199054298754662412) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 828747003898052630) (lf 40133852274697)) (node (lf 1417261) (lf 1144000075715018776) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 9150593965840568942644) (lf 14027448523) (lf 14027448523)) (node (lf 13503584176538181550126) (lf 7231754255613330292744) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805715085) (lf 85770967253020) (lf 909815095994433562) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 1035947767908483096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134423) (lf 1026932871938015290) (lf 14430134423) (lf 14430134423)) (node (lf 206716307161192) (lf 8560054936911655288840) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590831888008332066826) (lf 1116991671687872523) (lf 828753601907441700) (lf 85232590831888008332066826)) (node (lf 12819308705) (lf 8265105201110486532124) (lf 12819308705) (lf 12819308705)) (node (lf 105785658223678075989245982) (lf 9371927886321861476428) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 828747003226963980) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 981901276059746388) (lf 8191264189316566958122) (lf 2885984291)) (node (lf 44535120453701) (lf 8265096202707324796972) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099005867796758692) (lf 1103475377126588436) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3260743) (lf 738678309751390228) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 855771900063236116) (lf 155653)) (node (lf 11476967587) (lf 1026937272601968724) (lf 111063023042608) (lf 11476967587)) (node (lf 57729259986953) (lf 8043744281021662281772) (lf 57729259986953) (lf 57729259986953)) (node (lf 56631493189671) (lf 1103496267847827476) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9740205143287027277830) (lf 3359103) (lf 738678309885607958) (lf 9740205143287027277830)) (node (lf 3020251173) (lf 918828887084204056) (lf 3020251173) (lf 3020251173)) (node (lf 14966972619) (lf 9150620987438333214772) (lf 14966972619) (lf 14966972619)) (node (lf 17114718439) (lf 5682263782215928414216) (lf 17114718439) (lf 17114718439))) (node (node (lf 936836693155217544) (lf 954848892238331932) (lf 828753601236353050) (lf 936836693155217544)) (node (lf 65424633159703) (lf 1144037459110920216) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430036119) (lf 1026937269984591930) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 936823494652854280) (lf 16712130745) (lf 16712130745))) (node (node (lf 120407194820755) (lf 100064886734902) (lf 7010528450110397169700) (lf 120407194820755)) (node (lf 12752191648) (lf 8486484144393913319452) (lf 12752191648) (lf 12752191648)) (node (lf 140202833862871) (lf 9371972922318135263308) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162395) (lf 882793497290637324) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3359063) (lf 7305658332095684329492) (lf 1204359)) (node (lf 11611185285) (lf 1117010364392734806) (lf 936853188446388286) (lf 11611185285)) (node (lf 14698520779) (lf 8043600170231632674868) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941383) (lf 134705744969832) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000834017446539126980612) (lf 98965106622488) (lf 7231871356900223533078) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 1008905279020367896) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 1116992771199664182) (lf 15101206735) (lf 15101206735)) (node (lf 974931) (lf 720658412878348296) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 810742500255236140) (lf 891802896910827556) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9150359765465805717532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644833492) (lf 1144040757645852730) (lf 16644833492) (lf 16644833492)) (node (lf 140204310257855) (lf 8191237149027105013768) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86322065875085) (lf 4832313355) (lf 828755801064947750) (lf 86322065875085)) (node (lf 15235375299) (lf 7822230229749414133804) (lf 15235375299) (lf 15235375299)) (node (lf 193520556818512) (lf 9150611998930776129622) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227943) (lf 828755799320117260) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 855785094202769428) (lf 2483134469)) (node (lf 15503646887) (lf 1035951066443415563) (lf 1044949475108126800) (lf 15503646887)) (node (lf 12248998395249496195084) (lf 1008905279020531764) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1621353597059760200) (lf 134703730999344) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 385055) (lf 119855827861528) (lf 936849887629803542) (lf 385055)) (node (lf 1369121227842879504) (lf 123151745237016) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 9371909859828724056118) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 7453178234893030866952) (lf 2040053) (lf 2040053))) (node (node (lf 954862087049461892) (lf 1026915282369413164) (lf 111061412429872) (lf 954862087049461892)) (node (lf 34638576050203) (lf 85766739279900) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 1026938369496236104) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 6051198665889813790732) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 139646432919563) (lf 7305793449980110340134) (lf 2080595991)) (node (lf 1026937276964839618) (lf 9371765739143089799212) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6778806339) (lf 9372063007504822370404) (lf 6778806339) (lf 6778806339)) (node (lf 3424565) (lf 7231979437793722482700) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3359091) (lf 8781532965983954173972) (lf 1105927)) (node (lf 127555698213000) (lf 1144040758518464614) (lf 127555698213000) (lf 127555698213000)) (node (lf 1695823) (lf 9371900851529957670964) (lf 1695823) (lf 1695823)) (node (lf 15973761194) (lf 1103509465343000646) (lf 15973761194) (lf 15973761194))) (node (node (lf 1695903) (lf 774704906874748956) (lf 8191264178321450680342) (lf 1695903)) (node (lf 169328347856932) (lf 1026932871938015256) (lf 169328347856932) (lf 169328347856932)) (node (lf 9003002017000365523092) (lf 116553870278714) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 747672308155727880) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 963869282075574283) (lf 1071964474192019524) (lf 963870385950048390)) (node (lf 11732696719070564040734) (lf 8043699236229295472668) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701915) (lf 1144050653250650184) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 675616913140924428) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140627843104918) (lf 139647037456456) (lf 1071950177184907306) (lf 8191210140627843104918)) (node (lf 98531217821732469624815622) (lf 1144008871808401452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 1103503963624030216) (lf 7047258149) (lf 7047258149)) (node (lf 3244351) (lf 6272568606372032331796) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 936836693356052500) (lf 286731)) (node (lf 12013854883) (lf 1117009263874179083) (lf 891817184522125360) (lf 12013854883)) (node (lf 57729796874249) (lf 9150566939844758159404) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798886) (lf 134702523662358) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 106507) (lf 3506559) (lf 855771900197453846) (lf 106507)) (node (lf 3288702989) (lf 1008900880973791256) (lf 3288702989) (lf 3288702989)) (node (lf 16040845519) (lf 918834384642457654) (lf 16040845519) (lf 16040845519)) (node (lf 17114718439) (lf 6272559592575707807752) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812127763) (lf 981870490002604060) (lf 7010528444612839030810) (lf 1812127763)) (node (lf 101717107957927) (lf 1144040757645852696) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068439) (lf 1026938369496236090) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007229) (lf 909828288926007304) (lf 2007229) (lf 2007229))) (node (node (lf 981870491076804746) (lf 963870384875814966) (lf 8781415881189735350308) (lf 981870491076804746)) (node (lf 5033730115) (lf 8486511165991677591580) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099679) (lf 8412697198885266473044) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293467) (lf 999887087602483212) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335435) (lf 3359067) (lf 8781397857995132813332) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1144031961552699403) (lf 936856486981271620) (lf 8412526040113556504708)) (node (lf 8043708269824413548682) (lf 98960878813236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394310) (lf 1103496268921569316) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112710479126669) (lf 100064886702104) (lf 828755799991205910) (lf 112710479126669)) (node (lf 3154468903) (lf 1144013269854748696) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 8412634131997808754742) (lf 15101206673) (lf 15101206673)) (node (lf 679987) (lf 828744803935240200) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 94567060275244) (lf 882796797167697958) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 8043591149838238384156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 1008918473160097864) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243140798) (lf 7674737322161552801800) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 121506840682645) (lf 116557561364538) (lf 909818389160394790) (lf 121506840682645)) (node (lf 46734412161093) (lf 8412526040109193527340) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321437) (lf 8412724223781565628506) (lf 15101321437) (lf 15101321437)) (node (lf 3162411) (lf 8560054939110678544396) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3457383) (lf 936849887495585812) (lf 4630814725)) (node (lf 15637733541) (lf 1144037459983581280) (lf 7453376422963449479230) (lf 15637733541)) (node (lf 121509793849541) (lf 7822338320538517733428) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712016103) (lf 134703463465030) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187979) (lf 123151744958475) (lf 7453340372176197894166) (lf 1187979)) (node (lf 1466419) (lf 139646432919576) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9371927874227233570870) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 101165808287752) (lf 2023543) (lf 2023543))) (node (node (lf 30238247673875) (lf 1116987274916986924) (lf 108864000491590) (lf 30238247673875)) (node (lf 1414162721943142426) (lf 1008892084880883740) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853205) (lf 1008926169741606984) (lf 14832853205) (lf 14832853205)) (node (lf 3227913) (lf 828743704692031500) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 117656804573256) (lf 7674737338654227218470) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 981879282807029804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 1103464381204840456) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 7453367388276404027404) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3539315) (lf 8560181044298291658772) (lf 581639)) (node (lf 10994466657705893576714) (lf 774704900767711256) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 9150548929844295155764) (lf 7449747535) (lf 7449747535)) (node (lf 827437) (lf 5460866824533992112136) (lf 827437) (lf 827437))) (node (node (lf 1140957193) (lf 810733698323546123) (lf 747685509408800794) (lf 1140957193)) (node (lf 103916265447603) (lf 981901273039798296) (lf 103916265447603) (lf 103916265447603)) (node (lf 65426780905495) (lf 125351037042746) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 7453232278088559411208) (lf 17114783959) (lf 17114783959))) (node (node (lf 153933305790484) (lf 1008905281906409524) (lf 1044943975939375174) (lf 153933305790484)) (node (lf 17114325167) (lf 9150503880653881835548) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701903) (lf 9150539935839179931724) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 7453160222693544607756) (lf 3277077) (lf 3277077))) (node (node (lf 10805813393) (lf 1008918476045942860) (lf 999900283755282474) (lf 10805813393)) (node (lf 127008023044291) (lf 8265060173910305767468) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474425541) (lf 1103473177566429196) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 7453160227091591118868) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 738671705970737172) (lf 548899)) (node (lf 8338730055520019054755) (lf 981902375571374166) (lf 936856480001851440) (lf 8338730055520019054755)) (node (lf 1663051) (lf 9371954890327439704108) (lf 1663051) (lf 1663051)) (node (lf 128108608643239) (lf 1103492969715548186) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155211) (lf 117656804573195) (lf 936836693490270230) (lf 1155211)) (node (lf 103915460059277) (lf 1144008871808172056) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 1116992771199549494) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 7231790284410349322248) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 1026906486276390940) (lf 909828290133966874) (lf 10403094675)) (node (lf 101717107859607) (lf 774704901707366428) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711868629) (lf 1144034160575987770) (lf 16711868629) (lf 16711868629)) (node (lf 69826975096895) (lf 1071957875511640072) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 156132597514260) (lf 1026920777309929483) (lf 891813892295540772) (lf 156132597514260)) (node (lf 13356277955) (lf 9371972895929856196636) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579551) (lf 8486511196778003169364) (lf 140202699579551) (lf 140202699579551)) (node (lf 3490077) (lf 7453223273088327909388) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3539291) (lf 7231889370199221420052) (lf 1597603)) (node (lf 10847144907794593103878) (lf 1026940571136852058) (lf 936857586492899398) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 1008905279020417076) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 1103489671985922086) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7526974222789667537028) (lf 9060286488) (lf 101165136478230) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 1026920777309929496) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 8043735279319965663286) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 7453160220494521352200) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 954857688062918700) (lf 999890387479543846) (lf 83418980840614172431630340)) (node (lf 1515703) (lf 9371756723147742019612) (lf 1515703) (lf 1515703)) (node (lf 1558295504352788506) (lf 1144026463994478664) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195139) (lf 8560199052099731406856) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 119856096297018) (lf 909828290939273254) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 819749694074175532) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025113761) (lf 9150621008329054142554) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 909804095509233676) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 7305766418486741418004) (lf 13221568645)) (node (lf 12416491657) (lf 1117018060974129252) (lf 7674737355146901635140) (lf 12416491657)) (node (lf 114912724033677) (lf 8412634130898297126964) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908965) (lf 1103490773108179006) (lf 1908965) (lf 1908965))) (node (node (lf 1695889) (lf 126452897726488) (lf 7674728322658879438870) (lf 1695889)) (node (lf 3959873587) (lf 123151745351704) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 9371954895824997842998) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 909815094786473992) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 98965375107124) (lf 127555698163816) (lf 84022336846697872777953286)) (node (lf 12685058221) (lf 918820090991411228) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1026943867054456904) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 7453151215494289850380) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 123154362794056) (lf 8191291208715307974694) (lf 12819112095)) (node (lf 56629748359235) (lf 1144008871808286764) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859779) (lf 1103475376321282056) (lf 1859779) (lf 1859779)) (node (lf 3522871) (lf 8781541968785162420236) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3424633) (lf 8560289130689348747284) (lf 1630343)) (node (lf 11611234467) (lf 981870486713761816) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 9150566944242804670516) (lf 6375989319) (lf 6375989319)) (node (lf 1648378493358686254) (lf 6272523563778688778248) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5435957257) (lf 819740903416971292) (lf 855771900465889306) (lf 5435957257)) (node (lf 9002857885867424759972) (lf 981902372551442456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248573974) (lf 963882476215304250) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 765686706665242632) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738724379) (lf 1035926877187244043) (lf 1044949473497514064) (lf 50031738724379)) (node (lf 1144019320927797406) (lf 9150539909450900865052) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825364451407) (lf 8265123241897275113548) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 6125012663782550487052) (lf 3227927) (lf 3227927))) (node (node (lf 1008894837821505680) (lf 1117004865827602443) (lf 7453367404769078444074) (lf 1008894837821505680)) (node (lf 1035945575395639430) (lf 9371864818334892130348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099005867797004452) (lf 134700913033236) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162439) (lf 693635709696950292) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 6272640663966070390804) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1008923970718318603) (lf 1044943972181000240) (lf 10773348923200854310916)) (node (lf 12175256455500754599946) (lf 9150620983040286703660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608413863) (lf 134703329050692) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 85771235328024) (lf 738672805482364950) (lf 1155085)) (node (lf 103365704237196) (lf 918833285130780696) (lf 103365704237196) (lf 103365704237196)) (node (lf 12396644407632502292496) (lf 963870381587365942) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15973810384) (lf 8191020976244990836744) (lf 15973810384) (lf 15973810384))) (node (node (lf 14161207443) (lf 1116978477548142603) (lf 7305793443383040573466) (lf 14161207443)) (node (lf 105015642841239) (lf 8043555121041219354652) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034138836) (lf 1144037459110920250) (lf 15034138836) (lf 15034138836)) (node (lf 1720444884563509310) (lf 8191210127429340741640) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88521223397525) (lf 1116992771199516683) (lf 7674728330355460833316) (lf 88521223397525)) (node (lf 13624729795) (lf 6715425585324827770924) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161129118) (lf 9150611997831264501844) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227941) (lf 7453232280287582666764) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 882786895388868628) (lf 1409359877)) (node (lf 12282290339) (lf 1144034161180262490) (lf 936859785516154954) (lf 12282290339)) (node (lf 5436448837) (lf 918833285130944564) (lf 5436448837) (lf 5436448837)) (node (lf 57731273498697) (lf 1103492970789290026) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253969) (lf 116553869885451) (lf 855785094336987158) (lf 253969)) (node (lf 12819226791) (lf 112155286781976) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 9371900852629469298742) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 720660611901636616) (lf 1859795) (lf 1859795))) (node (node (lf 117110136348821) (lf 963864887586111532) (lf 1044928582776586282) (lf 117110136348821)) (node (lf 16711622837) (lf 8264961085922410414108) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 1117009263874179144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 8781695088973470040072) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 126450682773515) (lf 1071957877524906022) (lf 8117414157133615939724)) (node (lf 125908377182403) (lf 8043600165833586163756) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101206689) (lf 9371972933313251541088) (lf 15101206689) (lf 15101206689)) (node (lf 3244337) (lf 909828289194442764) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 7305793440084505690132) (lf 11074183301)) (node (lf 101166211170440) (lf 1117019160485757030) (lf 8560226106682844512324) (lf 101166211170440)) (node (lf 936861435992506508) (lf 8043735278220454035508) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040878251) (lf 1103496271069052996) (lf 16040878251) (lf 16040878251))) (node (node (lf 1302663) (lf 136347495104523) (lf 7674737329858134196246) (lf 1302663)) (node (lf 12282388643) (lf 954875276826345496) (lf 12282388643) (lf 12282388643)) (node (lf 14295916693) (lf 9150620988537844842550) (lf 14295916693) (lf 14295916693)) (node (lf 7986798679) (lf 6272631650169745866760) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 918833289358835764) (lf 891820489096872004) (lf 118209782145171)) (node (lf 34638576148527) (lf 1026906483658915868) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832738461) (lf 1117018059967332424) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 8781316788803793485836) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 126452897726536) (lf 855777391849898026) (lf 14966579355)) (node (lf 56630151012419) (lf 981879282807144492) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731139264581) (lf 1103489669972656136) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506491) (lf 8781559983183671934988) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 7231817313704694988822) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 810742494416699416) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 9371954894725486215220) (lf 14027448519) (lf 14027448519)) (node (lf 1958119) (lf 7305541231908302716936) (lf 1958119) (lf 1958119))) (node (node (lf 14026940557) (lf 85771235688476) (lf 6272631660065350516762) (lf 14026940557)) (node (lf 1499191) (lf 1117012562409111576) (lf 1499191) (lf 1499191)) (node (lf 14967038151) (lf 1117004865827602490) (lf 14967038151) (lf 14967038151)) (node (lf 206716307161192) (lf 101164196954120) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897477251082) (lf 1116991672963498036) (lf 7305658340891777351716) (lf 85232590957989897477251082)) (node (lf 12685090977) (lf 9150548916650155622428) (lf 12685090977) (lf 12685090977)) (node (lf 123710025195735) (lf 8412724216084984234060) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408153) (lf 7453178237092054122508) (lf 3408153) (lf 3408153))) (node (node (lf 2886000675) (lf 981901273039798283) (lf 8560199070791429079082) (lf 2886000675)) (node (lf 57729259987013) (lf 8412670155297269645356) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 134700106907668) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 747685509006147604) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 882793497827508244) (lf 286725)) (node (lf 12013838499) (lf 1035944471588290644) (lf 114361557975088) (lf 12013838499)) (node (lf 57729796874309) (lf 8412679162496524402732) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 1103509461987557396) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731907717) (lf 3383707) (lf 747685509140365334) (lf 9731907717)) (node (lf 3020251149) (lf 954857684640038936) (lf 3020251149) (lf 3020251149)) (node (lf 16040714443) (lf 9371981916323250487348) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 720657313366704136) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 963856087935844363) (lf 7453232287984164061210) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1117018059967332376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577650839) (lf 1144030862041055290) (lf 16577650839) (lf 16577650839)) (node (lf 16712016057) (lf 855785093397463048) (lf 16712016057) (lf 16712016057))) (node (node (lf 711654513434574986) (lf 100064618414134) (lf 7305676355290286866468) (lf 711654513434574986)) (node (lf 12617973920) (lf 9150566931048665137180) (lf 12617973920) (lf 12617973920)) (node (lf 140202833862863) (lf 9150621000632472748108) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195163) (lf 891800696545394700) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3408215) (lf 7453232284685629177876) (lf 1335431)) (node (lf 15369347237) (lf 1117010363385823243) (lf 999903583229689918) (lf 15369347237)) (node (lf 13893198019) (lf 8412535051706494795828) (lf 13893198019) (lf 13893198019)) (node (lf 135805726941351) (lf 134706147623022) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 95117487743109) (lf 98965375057944) (lf 7305658333195195957270) (lf 95117487743109)) (node (lf 3288719399) (lf 1026919677798285336) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 1144014369366540342) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 6051207670890045292552) (lf 974899) (lf 974899))) (node (node (lf 29139004497941) (lf 819749699509993516) (lf 909817295420342308) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 9371720694350722990108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1144050653250650170) (lf 1794139) (lf 1794139)) (node (lf 140203773386943) (lf 8560172030501967134728) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 103914386186389) (lf 9328721978) (lf 7453250308979743342630) (lf 103914386186389)) (node (lf 8338874188302428700867) (lf 7896017206044386557996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 23623114846) (lf 9150621006130030886998) (lf 23623114846) (lf 23623114846)) (node (lf 3260711) (lf 7010528436916257636364) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 882806691967041556) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1117015861950873696) (lf 1044957171689521246) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 1026919677798449204) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257893) (lf 134704133701680) (lf 15638257893) (lf 15638257893))) (node (node (lf 647199) (lf 119852807421963) (lf 999900282413105174) (lf 647199)) (node (lf 1369121227842879504) (lf 125351036928024) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134419) (lf 8265123229802647207990) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 738678308946083848) (lf 2007269) (lf 2007269))) (node (node (lf 7822230220957683957892) (lf 1035922479140667403) (lf 114359947362352) (lf 7822230220957683957892)) (node (lf 1414164371814629418) (lf 918820090991296540) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 990912328639266970) (lf 1035945568885194824) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 6124985642184786214924) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 112159246352456) (lf 7674728331454972461094) (lf 4228112411)) (node (lf 954875284410613892) (lf 94562832302124) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504023779) (lf 9372063008604333998182) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 7453340366678639755276) (lf 3473717) (lf 3473717)))) (node (node (node (lf 73735) (lf 3391859) (lf 7453376399873705295892) (lf 73735)) (node (lf 127555698196616) (lf 1144050653854679160) (lf 127555698196616) (lf 127555698196616)) (node (lf 5436465227) (lf 8043744285419708792884) (lf 5436465227) (lf 5436465227)) (node (lf 15973564586) (lf 1103496271471706186) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695919) (lf 774704900767711243) (lf 8560199059796312801302) (lf 1695919)) (node (lf 169328347856916) (lf 1035940071326973976) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761367) (lf 117653516124218) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 828753600028393480) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870386419851398) (lf 981883683873701940) (lf 909835987118014534) (lf 963870386419851398)) (node (lf 12819292335) (lf 8265060165114212745244) (lf 12819292335) (lf 12819292335)) (node (lf 53332690034719) (lf 8265096220299510841420) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293455) (lf 828744804203675660) (lf 3293455) (lf 3293455))) (node (node (lf 10805829789) (lf 963882479503720524) (lf 891813892698193962) (lf 10805829789)) (node (lf 98531217821735768226848774) (lf 7822338316140471222316) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 1103509461182251016) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 828744804740546580) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 999887088139354132) (lf 548875)) (node (lf 15235080355) (lf 1117009265149542484) (lf 909831583300042800) (lf 15235080355)) (node (lf 12101532530700077023300) (lf 9371927868729675431980) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108203214782563297027211302) (lf 1103489670912180246) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 221195) (lf 9059893259) (lf 882793497961725974) (lf 221195)) (node (lf 3020201997) (lf 1026915279751708696) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 981884780365168694) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 666607514862911496) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422740499) (lf 1008892087766876188) (lf 7453250302382673575962) (lf 3422740499)) (node (lf 101717107957911) (lf 1144050653250650136) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 1117010363385823290) (lf 135804116066455) (lf 135804116066455)) (node (lf 1810621) (lf 936849886690279432) (lf 1810621) (lf 1810621))) (node (node (lf 981871590588432522) (lf 963870381587218443) (lf 101166076002340) (lf 981871590588432522)) (node (lf 5033746499) (lf 9150593952646429409308) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612367) (lf 9150566961834990714964) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375389) (lf 6272631652368769122316) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3391835) (lf 765693303735009300) (lf 1597579)) (node (lf 1368103) (lf 1144031962425442390) (lf 1044942878038360132) (lf 1368103)) (node (lf 1679437) (lf 918833285130829876) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 1103509463061299236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552868493) (lf 9060171800) (lf 7305676347593705472022) (lf 112711552868493)) (node (lf 4228243499) (lf 100059450884120) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 8486421108292781178934) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1666396739890462770) (lf 7010438362724686807048) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46731190509573) (lf 94567328710700) (lf 891803996422455334) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 8264952078723155656732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1026932871938015304) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140203706269886) (lf 8191246156226359771144) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 103914654638221) (lf 117653516009483) (lf 855785095410728998) (lf 103914654638221)) (node (lf 55530505183301) (lf 8486313016404165951532) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025212065) (lf 9150593986731289870426) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195179) (lf 8781415867995595816972) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 999900282278887444) (lf 9463472261)) (node (lf 12416508041) (lf 1035953267681312868) (lf 7674737351848366751806) (lf 12416508041)) (node (lf 112713566560397) (lf 7896125296833490157620) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908967) (lf 134704134553680) (lf 1908967) (lf 1908967))) (node (node (lf 1187975) (lf 125353386082328) (lf 8191210135125922136086) (lf 1187975)) (node (lf 3691421747) (lf 112155286896664) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 8412724203990356328502) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 855771899257929736) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238650343447) (lf 819754091852234763) (lf 111063023747146) (lf 30238650343447)) (node (lf 1548469) (lf 1026906483658801180) (lf 1548469) (lf 1548469)) (node (lf 14832853197) (lf 1026940568519524424) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 7010429357724455305228) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 117657073008712) (lf 8191246172719034187814) (lf 6375858207)) (node (lf 1026937276964839556) (lf 1008900880973905964) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892579) (lf 134700912934920) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 7674728317161321299980) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122439) (lf 3252619) (lf 7674755343157132083220) (lf 1122439)) (node (lf 10994520702001000833034) (lf 85765799510040) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5302214727) (lf 9371909858729212428340) (lf 5302214727) (lf 5302214727)) (node (lf 630829) (lf 5534653800828964536328) (lf 630829) (lf 630829))) (node (node (lf 3288473613) (lf 810733704162213916) (lf 765699907918315546) (lf 3288473613)) (node (lf 103916265447589) (lf 1026937269984591896) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672326) (lf 136347495497786) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783927) (lf 7674593206973476683784) (lf 17114783927) (lf 17114783927))) (node (node (lf 153933305790472) (lf 1026919677798285323) (lf 936859783905542218) (lf 153933305790472)) (node (lf 17114325151) (lf 9371864809538799108124) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701855) (lf 9371900864724097204300) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293461) (lf 7674521151578461880332) (lf 3293461) (lf 3293461))) (node (node (lf 123705863938193) (lf 1026932874287022156) (lf 1044936280029069354) (lf 123705863938193)) (node (lf 127008023109831) (lf 8412634126500250615852) (lf 127008023109831) (lf 127008023109831)) (node (lf 125909316706469) (lf 134702523580428) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 7674521155976508391444) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 828752501322055700) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 981902372551442443) (lf 1044942872669356080) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 8486529189186280128556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777095) (lf 134701181567012) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1269899) (lf 123154362793995) (lf 999887088273571862) (lf 1269899)) (node (lf 103915460010125) (lf 819754091852234776) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750363153) (lf 1144014369366425654) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040927441) (lf 7305577260705321746440) (lf 16040927441) (lf 16040927441))) (node (node (lf 12013707411) (lf 1035913685262712860) (lf 936849887898239002) (lf 12013707411)) (node (lf 135802102669479) (lf 774704902646890524) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950551) (lf 1026943867054456890) (lf 16711950551) (lf 16711950551)) (node (lf 69826438225983) (lf 7231979435594699227144) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 156132597514252) (lf 1026920779927552054) (lf 936849888569327652) (lf 156132597514252)) (node (lf 13624713411) (lf 9150620974244193681436) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161194702) (lf 9150593983432754987092) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3522845) (lf 6272640659568023879692) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7453250299084138692628) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 1035947767908483083) (lf 999907981276201030) (lf 10847144912192639614982)) (node (lf 5167996997) (lf 1026919677798334516) (lf 5167996997) (lf 5167996997)) (node (lf 9076870067985174806694) (lf 1103492970520854566) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 112159246352408) (lf 891795194289455126) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1116992771199516696) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 8265096208204882935862) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 7674521149379438624776) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626131) (lf 954857684640038923) (lf 1044926383753330726) (lf 99516339626131)) (node (lf 16711622839) (lf 819740898920677404) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350219) (lf 981901273039798344) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 8191291192222633558024) (lf 3227907) (lf 3227907))) (node (node (lf 6936696433977169445004) (lf 123154631229498) (lf 936849888703545382) (lf 6936696433977169445004)) (node (lf 97926681079912863791333380) (lf 819749695013699628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 9371981937213971415130) (lf 15101305041) (lf 15101305041)) (node (lf 3326251) (lf 936825693676109836) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 7453340371076686266388) (lf 10000375941)) (node (lf 15637880997) (lf 1117018059967332363) (lf 8191246189211708604484) (lf 15637880997)) (node (lf 121510062301325) (lf 8486421107193269551156) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016101) (lf 1103492972131467326) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302667) (lf 126450682494987) (lf 8560172038198548529174) (lf 1302667)) (node (lf 12282405043) (lf 125351037042712) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 8486529194683838267446) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800679) (lf 936836692550746120) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517438318590189256710) (lf 98965106786356) (lf 891817190561988670) (lf 84023517438318590189256710)) (node (lf 12685058205) (lf 963856087936204828) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 1117015860944044104) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7674512144379207122956) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 123154631229512) (lf 8560226090190170095654) (lf 14966595743)) (node (lf 47834058006599) (lf 918828887084433452) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859747) (lf 134699301601288) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 7674755338759085572108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3449251) (lf 720660612841160726) (lf 1122313)) (node (lf 11745452195) (lf 1026906483658555416) (lf 11745452195) (lf 11745452195)) (node (lf 7449731143) (lf 9371927873127721943092) (lf 7449731143) (lf 7449731143)) (node (lf 1648386740299874350) (lf 630578717843881992) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5436219409) (lf 85765799510027) (lf 882793498230161434) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 1008926169741606936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038163) (lf 981896874993221690) (lf 14967038163) (lf 14967038163)) (node (lf 9372063017957162926262) (lf 828755799051681800) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50031738740763) (lf 1035926879670681652) (lf 1044957170078908510) (lf 50031738740763)) (node (lf 12819341497) (lf 9371900838335818137628) (lf 12819341497) (lf 12819341497)) (node (lf 105784551419033653416149022) (lf 8412697194487219961932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 6272586616372495335436) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 1117004867103031372) (lf 7453376411968333201450) (lf 1335331)) (node (lf 1035945575865442438) (lf 7896161321232462676012) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9003056068993060733092) (lf 1103472078591655956) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211591) (lf 7305604288900155785236) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 828753600833699860) (lf 1335429)) (node (lf 11611185315) (lf 1008923973604081750) (lf 999913472794427440) (lf 11611185315)) (node (lf 13893214411) (lf 9372062976718496792620) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526599) (lf 134703463268422) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42334217805837) (lf 94567060045848) (lf 7305649325995941199894) (lf 42334217805837)) (node (lf 846771849111306380) (lf 954862082686615576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502259728) (lf 981884780365283382) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1949904) (lf 8559955857719852957704) (lf 1949904) (lf 1949904))) (node (node (lf 12013756563) (lf 1116978478823964700) (lf 7674728324857902694426) (lf 12013756563)) (node (lf 105015642742935) (lf 8264916049926136627228) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354475983060) (lf 1117018059967332410) (lf 136354475983060) (lf 136354475983060)) (node (lf 14093884494345342271550) (lf 7305793433487435923464) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88521223397517) (lf 1116992772475125814) (lf 7674737337554715590692) (lf 88521223397517)) (node (lf 14161600707) (lf 810742494819418156) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918370892693662) (lf 9371972926716181774420) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3309861) (lf 8560036924712169029644) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 891794094777827348) (lf 2483101701)) (node (lf 15503515811) (lf 1144034161448697946) (lf 1044946176573243466) (lf 15503515811)) (node (lf 44535388872717) (lf 954862082686779444) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755017) (lf 16443179056) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647185) (lf 116557561364504) (lf 882806692101259286) (lf 647185)) (node (lf 16040452263) (lf 116553870163992) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 8043744286519220420662) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 828747002958528520) (lf 1859763) (lf 1859763))) (node (node (lf 810733704834072708) (lf 981879286095626284) (lf 12349341744) (lf 810733704834072708)) (node (lf 16711622837) (lf 8412535038512355262492) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 1144030862041055304) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 5534689831825006821388) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 136348502523962) (lf 7305766428382346068006) (lf 8117414155484147122316)) (node (lf 125908377247941) (lf 8264961094718503436332) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714698912) (lf 9150621011627589025888) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309873) (lf 936849886958714892) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 7453367392674450538516) (lf 13221666949)) (node (lf 127555698213028) (lf 1117019159478976523) (lf 8191291226307494019142) (lf 127555698213028)) (node (lf 990906280989769868) (lf 8265096207105371308084) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040681643) (lf 1103503967650562116) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433735) (lf 136348770959384) (lf 8191246163922941165590) (lf 1433735)) (node (lf 12282388627) (lf 963882476215304216) (lf 12282388627) (lf 12282388627)) (node (lf 14832804037) (lf 9371981917422762115126) (lf 14832804037) (lf 14832804037)) (node (lf 7986798647) (lf 738665108900970504) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782210711) (lf 954862086109429812) (lf 936856485370658884) (lf 118209782210711)) (node (lf 69823216705591) (lf 1035913683047874588) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 1144039658134208584) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 720658413146783756) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 126450682888203) (lf 891806189405732906) (lf 12819095703)) (node (lf 56630687883331) (lf 1008900880974020652) (lf 56630687883331) (lf 56630687883331)) (node (lf 6778806341) (lf 1103490769484300296) (lf 6778806341) (lf 6778806341)) (node (lf 3522875) (lf 8781695091172493295628) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 7305604289999667413014) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 819749693805658136) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 8486529193584326639668) (lf 14966989007) (lf 14966989007)) (node (lf 2089199) (lf 7453115184498247565320) (lf 2089199) (lf 2089199))) (node (node (lf 10805715081) (lf 918820094950866972) (lf 738675004505620506) (lf 10805715081)) (node (lf 30239992635415) (lf 1144034160575987736) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577716439) (lf 1144026463994478650) (lf 16577716439) (lf 16577716439)) (node (lf 25233924214) (lf 882780298319101960) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590957989897410068490) (lf 1144013270459334708) (lf 7453232293481722200100) (lf 85232590957989897410068490)) (node (lf 12752224440) (lf 9371909845535072895004) (lf 12752224440) (lf 12752224440)) (node (lf 123710025195727) (lf 9371954907919625748556) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424537) (lf 747685508469276684) (lf 3424537) (lf 3424537))) (node (node (lf 3422871587) (lf 981901276328181844) (lf 8781559999676346351658) (lf 3422871587)) (node (lf 40136939708425) (lf 8486457131592242069548) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616135) (lf 1103489670777962516) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 765699907515662356) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 891800697082265620) (lf 548869)) (node (lf 15235063971) (lf 1035944469373550603) (lf 122058139484208) (lf 15235063971)) (node (lf 44535120437257) (lf 8265123224305089069100) (lf 44535120437257) (lf 44535120437257)) (node (lf 65427854647335) (lf 134700913049622) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 79174032212100) (lf 3408255) (lf 87970996944918) (lf 79174032212100)) (node (lf 26941055082509) (lf 963864884028997656) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 9372062981116543303732) (lf 14966972615) (lf 14966972615)) (node (lf 17114718415) (lf 6051198663690790535176) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 963856091493089308) (lf 765696602269892634) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 1144039658134208536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976631495) (lf 981902372551442490) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521933496) (lf 882806691161735176) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043492070650799079562) (lf 954863185621057590) (lf 7453250307880231714852) (lf 8043492070650799079562)) (node (lf 1597507) (lf 9371927859933582409756) (lf 1597507) (lf 1597507)) (node (lf 140202833862815) (lf 9372062994310682837068) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244315) (lf 909815095054909452) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3424599) (lf 7674593213570546450452) (lf 1597575)) (node (lf 15369412773) (lf 1117010364661170262) (lf 891820490707484740) (lf 15369412773)) (node (lf 14698537163) (lf 9150404814656219037748) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 134702523777060) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112709673787525) (lf 100064618266648) (lf 7453232285785140805654) (lf 112709673787525)) (node (lf 4228259887) (lf 1035926877187244056) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 7822338321638029361206) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 6124994647185017716744) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 94561892663307) (lf 936838893184614436) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 810733699665920028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905995) (lf 954875276826345544) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204243271902) (lf 8781532959386884407304) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88521223348365) (lf 112155286781963) (lf 101166210220070) (lf 88521223348365)) (node (lf 1613893) (lf 8043591158634331406380) (lf 1613893) (lf 1613893)) (node (lf 193520556818512) (lf 9371981935014948159574) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 7305676342096147333132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 891813891221798932) (lf 2483200005)) (node (lf 12416508069) (lf 1117015860944044043) (lf 7305793463174249873470) (lf 12416508069)) (node (lf 121510062301387) (lf 1116991671688036404) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835916005) (lf 134705744511024) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647215) (lf 119856096296984) (lf 1071957876451164182) (lf 647215)) (node (lf 1369121227842879504) (lf 126450682773528) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569923) (lf 8412697182392592056374) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 747685508200841224) (lf 2007253) (lf 2007253))) (node (node (lf 954862087519248516) (lf 1116987274648551468) (lf 122056528871472) (lf 954862087519248516)) (node (lf 1414164371814629402) (lf 954848888547131420) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999919527894007962) (lf 1117010363385823304) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 6272559594774731063308) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 112159514787912) (lf 8560172046994641551398) (lf 6375596059)) (node (lf 1026932878448541828) (lf 918828887084318764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876195) (lf 1103458883646619656) (lf 1876195) (lf 1876195)) (node (lf 3506485) (lf 8191210129628363997196) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 3424627) (lf 7674737328758622568468) (lf 188423)) (node (lf 1400875) (lf 1144050653250650123) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 8265105214304626065460) (lf 5436465223) (lf 5436465223)) (node (lf 15168258218) (lf 1103503968053215306) (lf 15168258218) (lf 15168258218))) (node (node (lf 7600842271574581133446) (lf 774704907143184412) (lf 8781559988681230073878) (lf 7600842271574581133446)) (node (lf 1387137825643986964) (lf 1117004865827602456) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470487) (lf 119852807815226) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130743) (lf 7231871349203642138632) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026205551422750854) (lf 981883680853491723) (lf 936857584882286662) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 8412634117704157593628) (lf 12819292319) (lf 12819292319)) (node (lf 69825498701911) (lf 8412670172889455689804) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 7231799293808627335180) (lf 3326223) (lf 3326223))) (node (node (lf 123705863954589) (lf 963882479772155980) (lf 909828291207708714) (lf 123705863954589)) (node (lf 98531217821735768159698950) (lf 7896125292435443646508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 1103512759717183496) (lf 6778560549) (lf 6778560549)) (node (lf 3309887) (lf 7010438369321756573716) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 1044923084413141012) (lf 286739)) (node (lf 12013887651) (lf 1144030862645379156) (lf 999903577189630000) (lf 12013887651)) (node (lf 12101424440460528091144) (lf 8412724198492798189612) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 131407277777123) (lf 1103496267982045206) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 352267) (lf 9060286475) (lf 891800697216483350) (lf 352267)) (node (lf 103915460059301) (lf 1035922479140667416) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523156041) (lf 1008906378532044854) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 828743704423596040) (lf 17114718415) (lf 17114718415))) (node (node (lf 5570224147) (lf 1026906486007955484) (lf 909811792090628122) (lf 5570224147)) (node (lf 105015777091751) (lf 6641602571436743295004) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 1008926169741606970) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16376365244) (lf 999900281473581064) (lf 16376365244) (lf 16376365244))) (node (node (lf 1286173) (lf 981884783653765174) (lf 855774093315014692) (lf 1286173)) (node (lf 5570617411) (lf 9371954881531346681884) (lf 5570617411) (lf 5570617411)) (node (lf 140202699612319) (lf 9371927890719907987540) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391773) (lf 828752500785184780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3440987) (lf 828755799856988180) (lf 1335443)) (node (lf 56628540137507) (lf 1008926169741606923) (lf 1071964475802632260) (lf 56628540137507)) (node (lf 44535388921925) (lf 954862082686664756) (lf 44535388921925) (lf 44535388921925)) (node (lf 8781695141208057757862) (lf 134701314867238) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552966797) (lf 3892510731) (lf 7453250300183650320406) (lf 112711552966797)) (node (lf 4228243495) (lf 100060390408216) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 9150503894947532996662) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7231799291609604079624) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 918828891043889196) (lf 909818394931970086) (lf 46732801187861)) (node (lf 12416639157) (lf 8412526031313100505116) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 1035940071326974024) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162371) (lf 8560181037701221892104) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 119855827861562) (lf 882806693175001126) (lf 121506840682637)) (node (lf 55531042054213) (lf 9150395803058917769260) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321425) (lf 9150612001129799385178) (lf 15101321425) (lf 15101321425)) (node (lf 3244331) (lf 101164465389580) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 1044936278552674324) (lf 10000343173)) (node (lf 15637880999) (lf 1035953265466703883) (lf 8560181067388035842110) (lf 15637880999)) (node (lf 121509793849485) (lf 8043699249423435006004) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712016103) (lf 134705745166440) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302673) (lf 125351036649483) (lf 7305793441184017317910) (lf 1302673)) (node (lf 3959857203) (lf 117653516124184) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647172) (lf 8486511180285328752694) (lf 186922681647172) (lf 186922681647172)) (node (lf 8121147495) (lf 882793497022201864) (lf 8121147495) (lf 8121147495))) (node (node (lf 47830836387863) (lf 819754097556504628) (lf 114361558630480) (lf 47830836387863)) (node (lf 1548461) (lf 1116978477548388380) (lf 1548461) (lf 1548461)) (node (lf 14832853149) (lf 1117012562409111624) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 7231790286609372577804) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 119855827861576) (lf 8560181054193896308774) (lf 10805829787)) (node (lf 1630279) (lf 1026915279751823404) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 1103472077786349576) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 7453376395475658784780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3375481) (lf 8191291198819703324692) (lf 1237127)) (node (lf 10994520702000933650442) (lf 85766739034136) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 8265123228703135580212) (lf 6375989323) (lf 6375989323)) (node (lf 200117827764268) (lf 720652915320127496) (lf 200117827764268) (lf 200117827764268))) (node (node (lf 5435957261) (lf 819740903148535836) (lf 87971265380378) (lf 5435957261)) (node (lf 103916265447573) (lf 1117009263874179096) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 139646433034298) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 8191102041038283653128) (lf 16577781975) (lf 16577781975))) (node (node (lf 153933305774088) (lf 1026919680415924276) (lf 999910178688843850) (lf 153933305774088)) (node (lf 140200551833775) (lf 8043735265026314502172) (lf 140200551833775) (lf 140200551833775)) (node (lf 52232909938767) (lf 8043744298613848326220) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 720660612170072076) (lf 3162391) (lf 3162391))) (node (node (lf 15100813469) (lf 1026932874555457612) (lf 7453340383171314171946) (lf 15100813469)) (node (lf 963883583311200390) (lf 8486421102795223040044) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108474179749) (lf 1103492968776024076) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 8559964871516177481748) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 7305649324896429572116) (lf 1106053)) (node (lf 55528894341157) (lf 981902375839809622) (lf 909835981346619440) (lf 55528894341157)) (node (lf 12175202411205714526218) (lf 9150611975841031946284) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407277777063) (lf 16442982448) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1400971) (lf 85770966892568) (lf 1044923084547358742) (lf 1400971)) (node (lf 103365704237220) (lf 98959939239960) (lf 103365704237220) (lf 103365704237220)) (node (lf 101553310987325458780586000) (lf 918834384642572342) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15973810384) (lf 7453151213295266594824) (lf 15973810384) (lf 15973810384))) (node (node (lf 10403111059) (lf 1035913683047514123) (lf 999900282681540634) (lf 10403111059)) (node (lf 135802102669463) (lf 7527046286976412385308) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950549) (lf 1035951066443415610) (lf 16711950549) (lf 16711950549)) (node (lf 1720444884563640414) (lf 7305766411889671651336) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1279038238836817932) (lf 1035927976698888203) (lf 1044936279626416164) (lf 1279038238836817932)) (node (lf 14161584323) (lf 9371981903129110954012) (lf 14161584323) (lf 14161584323)) (node (lf 8265145767599913156766) (lf 9371954912317672259668) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178789) (lf 828753600296828940) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3318163) (lf 101165002260500) (lf 1089541)) (node (lf 10847144912193109417990) (lf 1117012562409111563) (lf 1044943977549987910) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 1116991671687921716) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 1103496269055787046) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 112159514787864) (lf 909809593067372566) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 1144014369366392856) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 8412670160794827784246) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 8191029983444245594120) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283283) (lf 954857688331354156) (lf 891806195445710890) (lf 117110136283283)) (node (lf 16711622839) (lf 7527091322972686172188) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 1008922871206674504) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 8560226073697495678984) (lf 3252619) (lf 3252619))) (node (node (lf 8117288054694580748428) (lf 125351036928011) (lf 999900283486847014) (lf 8117288054694580748428)) (node (lf 97926681115943860034904068) (lf 7527091331768779194412) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101304993) (lf 9372063002007264231514) (lf 15101304993) (lf 15101304993)) (node (lf 3178801) (lf 882806691430170636) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 7674701299961603538964) (lf 11074117765)) (node (lf 15637717129) (lf 1117018061242564708) (lf 8560181070686570725444) (lf 15637717129)) (node (lf 121509793800333) (lf 9150503893848021368884) (lf 121509793800333) (lf 121509793800333)) (node (lf 2040041) (lf 1103496270666399806) (lf 2040041) (lf 2040041))) (node (node (lf 1433739) (lf 126453166161944) (lf 8781532967083465801750) (lf 1433739)) (node (lf 12148170915) (lf 136347495497752) (lf 12148170915) (lf 12148170915)) (node (lf 186922681532436) (lf 9150611981338590085174) (lf 186922681532436) (lf 186922681532436)) (node (lf 8523800663) (lf 999887087334047752) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546404981246148614) (lf 98960878764043) (lf 909831589071503422) (lf 84023517546404981246148614)) (node (lf 12684992669) (lf 981870486714122268) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 1144037459110920264) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 8191020978444014092300) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 125353386082376) (lf 8560289140584953397286) (lf 10671579287)) (node (lf 56630151028807) (lf 954857684640268332) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 134702523547656) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 8191264172823892541452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852209157) (lf 3473785) (lf 6272586621870053474326) (lf 40133852209157)) (node (lf 783720904639398026) (lf 1116978477548142616) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 8412724202890844700724) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538181550126) (lf 828739306377019400) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9731940489) (lf 85771235573788) (lf 891800697484918810) (lf 9731940489)) (node (lf 9002857884217955877012) (lf 1026940568519524376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 1008918473160097850) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 7453250292487068925960) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 1116991672695062580) (lf 6272640672762163413028) (lf 85231410240267290920763402)) (node (lf 12819341473) (lf 8043744272225569259548) (lf 12819341473) (lf 12819341473)) (node (lf 105785658228184424664121374) (lf 9150566957436944203852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 693631311650439180) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 963886877818667092) (lf 7674755355251759988778) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 8043735273822407524396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099004218327990436) (lf 1103473178103300116) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227975) (lf 7453178241490100633620) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 7010510426915794632724) (lf 1597573)) (node (lf 15369281699) (lf 1035945571099918422) (lf 891817192172601406) (lf 15369281699)) (node (lf 120410282221763) (lf 819754093060210740) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526567) (lf 134704134357072) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 80999653353768227677749252) (lf 94560952975371) (lf 7453223278585886048278) (lf 80999653353768227677749252)) (node (lf 103365704188044) (lf 963869282075574296) (lf 103365704188044) (lf 103365704188044)) (node (lf 123709085573325) (lf 1008906378532159542) (lf 123709085573325) (lf 123709085573325)) (node (lf 1900752) (lf 8781316786604770230280) (lf 1900752) (lf 1900752))) (node (node (lf 14161240211) (lf 1144000076588236828) (lf 8781559990880253329434) (lf 14161240211)) (node (lf 135802505322663) (lf 8412490002516081475612) (lf 135802505322663) (lf 135802505322663)) (node (lf 16644751572) (lf 1144039658134208570) (lf 16644751572) (lf 16644751572)) (node (lf 140204310388959) (lf 7453367386077380771848) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 103914654638235) (lf 1144014369970962486) (lf 8191291207615796346916) (lf 103914654638235)) (node (lf 15235342531) (lf 810742495758942252) (lf 15235342531) (lf 15235342531)) (node (lf 9371950412022486253726) (lf 9150621005030519259220) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162407) (lf 8781397853597086302220) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 909808493555744788) (lf 4630585349)) (node (lf 12282355879) (lf 1026943869403299936) (lf 1071967774337515594) (lf 12282355879)) (node (lf 5436448781) (lf 963869282075738164) (lf 5436448781) (lf 5436448781)) (node (lf 66527500738633) (lf 134703328297008) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253963) (lf 117656804573208) (lf 891813891356016662) (lf 253963)) (node (lf 16040583343) (lf 117653516009496) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 8412679167994082541622) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 7231817306008113594376) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 1008900883591462956) (lf 107762877497392) (lf 954848892909928580)) (node (lf 2039993) (lf 9150404801462079504412) (lf 2039993) (lf 2039993)) (node (lf 999920078253867210) (lf 981902372551442504) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 5682263784414951669772) (lf 3449251) (lf 3449251))) (node (node (lf 8117414157133615890572) (lf 136347495383051) (lf 7453340380972290916390) (lf 8117414157133615890572)) (node (lf 117111747289221) (lf 8412535047308448284716) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 9150621013826612281444) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 999900281742016524) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 7674728321559367811092) (lf 13221798021)) (node (lf 127554490237064) (lf 1117019160754192486) (lf 8560226107782356140102) (lf 127554490237064)) (node (lf 990904631520952460) (lf 8412670159695316156468) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15235375275) (lf 1103496271203270726) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695879) (lf 139647037456408) (lf 8560181045397803286550) (lf 1695879)) (node (lf 819754100241744018) (lf 981896874993221656) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832803989) (lf 9372062982216054931510) (lf 14832803989) (lf 14832803989)) (node (lf 7986667575) (lf 828752500516749320) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 954862082686615563) (lf 999906880153960516) (lf 819742003734659206)) (node (lf 11732412989545260630046) (lf 1116978477548503068) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034775) (lf 1117019159478976584) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 6051207673089068548108) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 136348502523976) (lf 909820588183650346) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 1026915279751938092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806309) (lf 1103492968507588616) (lf 6778806309) (lf 6778806309)) (node (lf 3162431) (lf 5682272796012252938260) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 7453178242589612261398) (lf 9740205138888510980100)) (node (lf 3288703019) (lf 94561892663320) (lf 3288703019) (lf 3288703019)) (node (lf 16040730831) (lf 9150611980239078457396) (lf 16040730831) (lf 16040730831)) (node (lf 1958095) (lf 7674476113383164837896) (lf 1958095) (lf 1958095))) (node (node (lf 14026940553) (lf 954848891969896476) (lf 7453223280784909303834) (lf 14026940553)) (node (lf 34638307581975) (lf 1026943867054456856) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038103) (lf 981901273039798330) (lf 14967038103) (lf 14967038103)) (node (lf 25233924200) (lf 891787497708060680) (lf 25233924200) (lf 25233924200))) (node (node (lf 120407194837147) (lf 1144013269854748683) (lf 765702099828031524) (lf 120407194837147)) (node (lf 104466222612640) (lf 8265123215508996046876) (lf 104466222612640) (lf 104466222612640)) (node (lf 140202833862875) (lf 8486529206778466173004) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490073) (lf 765699906978791436) (lf 3490073) (lf 3490073))) (node (node (lf 6644097059) (lf 1008922873824018516) (lf 107764488110128) (lf 6644097059)) (node (lf 57729796874311) (lf 9150539918246993887276) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616103) (lf 1103490770289606676) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424585) (lf 87970862727188) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p37985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50a6064875d10fa1d1c03f542789c2148aa12d3c11025508e201938780ca4e1aa10c75d0191507e13c82c4a68b4d1411948659102219435653efa7de1e9aa0ec05b2559504e0329412a8370d0c1af5419a7821eeaa0bc39307dd50560328082a82700f403d541180ca4cfa9bbc065007e102403e535180ca4ddc41b87a70462003c0029350a6ef01943a7877726ed4d969b28236a81f1c541b147e590b61f929aac01501924d54399540d906e1ecaa05c06f03be13fc0b05409838a0234a0447ef90da1fba3fec7e90ff950261af8177280f1f9ca02c8370f154e3e9c780c8a8071d7c064540182e62bda9ffc06501d6027c03e93fda7821d5a9fdc4b50abe14ba134c08f04d14fe644387d791021f5a9fbc85b0f614fd640b87e90eb54fce135809f27e31ecc9f7c8370eb11cee41b873aa66f12cc99b47418e82207a9f6d2d30b494fae36686faa7d3221c416c881105921ce43a8872a7cf1d94064481b9102206a9f2c2cf05c94f8e0fd9399a7324d0a9f0d32105c54f7e252869ca7bb1b5c2b3871aa7b70b3c17153d983b20dca9ebc7c90fd64f5643d9266a7a71f243f5887b0df94f46169835d068d4f3e07c935e9107221444193248fab0b3c1a387d5110a21bc37d53cd88fe039a9e5c48b0b354e2e07b938aa67b033c06a933ca79301bc0ee831102bd4ee616793b8a78f03249aa87ac8f5721f43d553c583c2039a9e1c86d0f454f06436874aa74b01a49d253bf80ce03249b38158a77b03243ae87318e624eee3db82c8a7730b8c1068346a76f22143ea53b586660dca39bc7a30e6e4ece42b8672a763038c1b953af85c64eb699086faa75709ac9d4c7ad26de0b129d3c04f25354e9601d807aa6470b3c99186fa8eab21fc3aa53a38cae1a629d0c75d0f5603240ba826ea73f015c058539d85524d029cdc08f00d207ec9be939984d64e5e3d0939590fe1eb29b2d3650f454e4e0f78384a72301a49be538f8eba21f43a9538d81da0a1c162538b812601340585361809a013c0de473d8f3e1e9c398873d0e8e1fec9b053898ec203229c3c0c90eba1d8439887370e8e1fdc9b0d36100fd4e1643687f6a7071e7c9be53818f7a0b129bfc4830b3d4df60fd8232a6f70e3427483e6a6f316c42cd537780f6000c0a95375813e4dce16193718eaa4dbe43f87b8a6db02649b5c47901cd4d8e9b180c8a6d321b43b953678ee64d964368760a6c71d8c95a81528f7b1cf43de5361800e0f829afc093034e4cf29aec87d0edd4cfe03d80c9267e1d1a9adc85b0f114d369a6879ea6b321f43cf47f390fa1fca9abc0c90f0a4d5643f875ea6934d243b24189812a06229a9c11102bd1dd63ba885b0f494d460a9807b269f1dbc9a6c87d0e8d1da643f8768a6970134954534984624d1e39e87a6a68b1e9c064873d0ec9063604a818ca68707ec118418d822e06329a0c2c301921edc99fc87d0eb94cf602a80b0a677033c99cc0d106e549be93786f8a593089c96452fb812a0632939c6cd24e51f4e34187288e871d0c3e9420da5f61f52105c20b041a1b02973c3510ab64b9a99bc4d1266b207c37e87418e8221e2999c74526054cc636693250e8b1d14441532f868e4cb6355852ea6571b3c31e86f8a65305cc0c95327903e0b3c3a087c705c94c96366871a8f9f1f3c3ea532385ca4c8643887c191021f0298fc8710df94c5636493148e8b1d1443786fca63b1cc44078498a63712c4268531986aa1c3a98bc6db07b213b298ac2d505e94c4e36186570e0d4c4644187450f7e0b92987c6ab05c94c3636686fca617081c01a53098b4a12c441f9307903a1342982c4b30a5d4c0e36c871a8f9722143e553018b464bfe40d888110794bf625a852ea5f722143df52f9859a0b9297bc54d0e1d4bd60a8830690cf219c35652f389521a72978c791103b21d440e477f8e821dfa977c8191057221441547cf910a21ba39fc73f0f9e0c1a976c4ed25d72064411c88510454ba63c887c390ea1f0a973c1eb015606ea972c6df25c7054427752e18d6249f296fc3510e1d4b7615b8276a5b7155c1de8458a5b315342118458a5af1be496ac5a325a721cc43a883e8be31b142f852d18962133a967c01b00620f12147c203051e09da283c5090a0e0482965c70d0aa24b2a966c70d0aa64b2e0f981d306f94a461cd9290a5931b2419c834d05e54b1e088813ca58b0b14961c79f10fa1eda960c87d0fbd4afe1a7870ea57b034c07181f2a57701cc1f886ef07dd4ae607e8086a56f1fe495ac85b0ee9184630886190d814ace06c80df0069081e10282070d814ac6039848107dd4abe37086e50b294ab6178813ca5571c1429152a980da040404352a78916039a952c55308b94a8e23e92a183aa165a94fc46509354a7607e81d103e54a6e07e929980da021a94bc111027d4a562a98460a527125c3f9887d101d4a4604c848108554a3e2dc870e8b5b07540f985ad0e1d4a1e04c8395250d4a3623d859980e60e4c1f845958b32038c2ca528b83aa16cc23e859aa51301b407f8086a50f111423c842aa50b11ec1f752838ab64a061ab870ea4ff1acc93ec35124f7156c3875279841209da423c881108d49de2a9870ea4eb189c93152738df649c638c926f90de49b64428882a4d71b4437e5269823e061a933c6d30df9499625e84bf0069498e10482b5048949862af84b50a59) (ReplayFast.packedGroup 6 0x147615382330a3a15cc8578fa905fe1cc43b7d18704a6479a398c0ed0e2701a40fb8287258a08c22b9c2a7011e07ec2b9907f1ed60d0c13787ad10fe1ee413e85ad81da0b122b9c2ff03f6023c03482a70ae63dec13e93988ae70bfc0fd808f00d20a9c1a187e28a3b0a9c8d29105214e3e6c04781c50686042c13e826d0f6620dc3c58177032244bc9d3902486c301340434233809a03dc94c417b8b664a8a041c73102f646fc906911923de3c6486582a5011a48840fd80f1010605a48ab905501f20d82041c0830216070c07881fb011a0a94034823320aa15cc8ab8e5501f24d7c13c826b0a3a49441a785ac8ae708cc82a81a722ad0fde2f783c68467042c0e180f103f60234152806900764e943a3887d0e5e1dbc3cf93a1002a05541198463070e0f6c272924b00e60fda041c08322ad0fde034857307ee1d1c2fd887d270515ce03d803f282e49221eac80f0935020e07881fb011a0a9407c808302d241541b0d35f04f24eaa041c10b038603c40fd808d054a01a41b0939b04d617ec3d787ad0f6621b443f88370e961dcc3af878b274a504c03d808302aa03240bc9055233200dc1ea8463031e4ab4925802300620fc21b0c0f901e20234049827904f64f3c8cc905500ae4e940588747031e21f43c1817882f71cc40bd91ab234a3bac88290a7011e0d0c0e2810b06c205f40bb912f031e023c15380f90ade15cc3b291d08ae71eb443f87e10ebe15ca2b7c08f012609bc13681f904f24e7c8be451d8f5e1eb4436887f0ee61d7c2b7815486c303c41a1808f054e1e1c3c4886d10b61d2c3d8826f04da001413c912f00ca4f3ca2c902482f71cc403482af0a3a51dc17f907f216e3acc857808d038a03c41a181fb04de1ebc3d687b310da21fc41b874b0f361e8c3af87e10f1608cc06485fb08c605ec292871321c642440e281d5055e0d8438893788e2703c4064946508e611dc87090d921ce4a34868803f00fe102434a90e482f702340be817b020a000c084818f1fd6015409e82e105e2427c13d82188a3b0abc034851d1d86443c886907f01e2023c0fd81c926864d4487c87a302d221b47fb87af279e09e4135451d855e01a404687e7038a0abc8ef90af1dee03c489c935101f2479c0b49035034e1d94389851c8ecb07542d881f28e634f8c39887652356469477591051f360a9c047834301e209f413687ad10fe1ee415382c68ae703c403282a7019215cc1b0476585fe51e483f4731a7c61e9c9f18731011a07143b291ab234a3e6c153834304fa09b4780c7ad10fe1f84a0d4765838a023403482af0eca3c048ef90b71f660d0c0fd810b01d600e413787af0f5a21b443f87350ee61e8c3af801502b208e4064838707b613942fd8463242e38ee03983f68ecb0abc034808d0eca1f9e1a181fb0fc709bc3d7886d0f464d0a3b2c2af038a42bc77b80f122724d448f38169206a1c4e08582af00d20714046852506f61d948fc81d50b6238ec38985970e2213941b1815926d21f8a3b2c10b055e01a40e2808d280e0d8c3f187e710da20dc3b9876502b215be2b780c8a80f0abc2b9857128814f8e8df920d223247bc78c8fc5054a02348fec1fb01e209f49d54731a8fe1cc43d3d105221e3dec8868069055e022c13e93e28e6351fc3d3808d038a51f40e2808d055e1cc48ef90b7068607ec085817d0fbf4fdc1374731855e0714046940701e24304a419351227205a41bd90350a3a38ec389871106c61cc43ef47138b62075438994869c7701a4231848709164d948fa860523f91c4e2d881d51c760abc0d585ad257a04042ce91f709ca13eca20846723e9147681a91f90a3a323419c833f184633249f287c90fd621ec3898ccb0e561b2c37e47138e261bf228ec5470a86132426084bb0b6e06ac0a0833b0a39501e0e2808d1dee3acc1a1941b0216501c0be54878b361674a42c4c10a89520e1578069011a42bc7b58343268609f49cb826ca90319f4396547fa8fe441417f907ea8ff02340e2947928fb46ac8d290a71f360a9c1a1810b04fa05f413693f7a7ee1e22a3cc08d055e0bfc85b8eb3215e3dac078834303f609f49d4826e8f4f444c91094770f4e46caa02c8370fcd43061578069038a506ca3c93428f4f0abc03481c5011a479c860834302164d0c0be94050f4d51ee386837ca8f31e8c43687e2a8ef46cc17f90c0a8eb159c601480b8fd2202a39dc0150e761e9aa39c07103a20c4c0af547183a2039aa37c64d0d314f1e9e3826ea8db014c944546b84f64d02a34c0690465519e23e869ca8cb03d423480c8a8c716ec0f947638ec60322a30c47d01cd517e9c780a28ed7216c3b5545d88021262a26c0732899516e04793bea8b305a403d54578fe61d1a98ec0c9263a1d72a2ac0c9100a1d7aa29c38d08354d969b280c8a8a30aac9a1544f8fea201643f8804a89b140c0b0544780ca03243ae887d0e8e01fc0029344a6cf10b424c47f781924d9c0aa476181921d743b0887d10da1d1c3fb944707bd512e18e8372a893101c24b5441838a0234a205447800e01faa22c4e5277d510e17f9350a883042ca1fc2ff277d50f617d8372a8771814a1b54398072028aa1bc0c90eca50d641b885d0ced50ce078846d284550be2328065071a50baa18c065285f10041f0542d81e211cc3009422a6934d24064542b8952039a3b3c7670191)) (q (ReplayFast.packedGroup 6 0x1a49b247d58da61f52435c04f253121a607a945c90cf0244a194863854a50b239ec06b0e792186079944890bf0244a29485d855e510242dc46f26f5215604593fe90a7156c96648518ab24b2a427c46728612136045943890970aac9cd407f80ca01fa03dc06500f50206032808080fb019403e4177811a05da118c0690461028e04580a284d7023c1354179811a05e20bec08d02f90f8e03583e287c301ac1f0409f8116027a20bc091082d0f7e03583de87cf01ac1f343e580d60f9211ac069046908e60348238846f01a411b415980ce05620aac06702a9055e033815682a7019c0a944158122105220cc0910831028604580a084df023c137441b8122106a136c08f04d9212643a8866908721d4424482790ea209a3ffc8750ffd1df643a877c901b2204406478f91021e3a39ac86d0e692106436884c8f3721b43cd483990fa5082397c87d0e5d200e43e88548fd721f440147dd8fd61f723e4c7eb0f911e563f587948f031fac3c0483790862102418c843106120a64218828903f210c40f479390861e4a400c86110951fa643088008e73221439c466f8fd219ba41ac7e910bd205e3f488508fe31fa441c47ed8fd2205a3f0c7e90fe11ece41b885c8f5b20dc427479d906e1e723d1c85b10691cce43f87328f3321fc3f6478990fe1e62356c86b0d591e1643486ac8e73218c356466f90a619ba00ac73900291cd639a80148e671ccc00a472f8e5e00523afc343038a0ab41af475d80d251423a5c09725b90a3e04b828e8e0f01cc942442b813210aa05cc093017102d604980b48be71b142f942f78d920bda2fcc07124e90916038824484ef025c13b45f7812e49e21f8c07307e1057e037815e82cb01bc0b2416780de059a059c093016502c604980b0816f024c05b416380de058a0b0c06f02c117d636285f88b5b1b142fa44e38d8a17da1fac6c709c50bd636482f485f31b2417c42f38d920bca1f9c6c30e0d0fbe04a9268830f02540c34185812a06120c5c09503150f6e03983f286c301cc1fa429580e60fba0dbc39b25610326029929a810f01c493140838106021c8df915723de07ec88c808d241a0a9414a905501923f14076827d008206449f940c9852a415488c80c91e3248340e891ef00de05940db81c709fe49420dbc03b01e204240fd808d054a01a428184ff24961d7492840c981f201bc1b040878106021c0db80c9221e46ac8ef8fb3011a0714157834303f609bc3d988370f1616b2064c3db21f244bc89c8069038a0234153806f068607ec3f0826f02be058c3d681df10fe1d7c3dc8ed301e20324078874b04fa0b123a5cfd708e6140c7e743db87b644348d28ef7038a023414a903503a20a9c03781650f0a07dc8c391e70a0613fc8fa91f9285a1d2a3c2c0f100d20714046803b02120a9c28184ff23ea47e43aec47301924d143ae875f10fa21fc3a3873300fe0f4c00a43db854e023c1ed91051d8647f47bd43db852a0744153806f038a0d0c3c2815f054e023c1a181fb04de1eb443f875f0f5e21b43d1873500d2071401881050f123c0407880c926fa118c2fd8f87032200ec00a83db07e23f3a7c3c5fb08c63d4c01c801507b60fc48324f019d2e064473e4785811e3e6c812827d0212064413693f702ed0a560e8806f26a506de04181b7221e46ac8ef82af03f6450c03781d102be006c0828784836f021c04181b7221a3bdc14a91389dd7174c01a4295852a46923a5c25523f50a560e8806f02be044481a803b0036059407c8069038a023415380f10126140c27f91f523f211cc06493410eba09e443e80b50e8e01fc20083fd23ee114c8f941b7810e020c0db912f21f207ec034808f054e01bc0e2834304de1eb443f875f052a4024088815f02c6077c76980f1019245bc239850322c90a56153808f03f60d0c13787ad10fe1d7c3d7886d0f461d2c39a81c500d2042476980f1007603249be801500fe118c2fd838707a60fc48b241b781060a540db4eb381e24e9214ac1fb03a20a9c037815f003604143c281d11c260a5471ac1ad0fcf06bc387429581f2024c05882950f4f0d3c14b478581f2024c3c4818f016602c40f98553069e1c3c3588666836f021c0418eeb220a0744037815f020a006c1a181c501e238d407c808f054e06dc0fc917d052a063c0bb878510fe1ee4164429581f2024c05980b103e60a5493b41b7820a006c1a1808f054e024c13787890f5a063c43f80b10f72507a043c083036e443c8d591df011a07141a182af03f609bc3d988370f16021c7d985ad8b5a450c3c1c06f03a2057a2d6c08d020a04440bb8191207d06de04187830f4e16b489c41b5836e1c340da47e386a60a5a3d3c5ad010e43e43d3914c8fc3041408887890fbf3e1c0c890088f4f07ec3d3827d04f6094c7c947a7854e023c1a1826f0f5e21b43cd8f8701da1f7c0c887a7009e40223efc08f068609bc3d988370eb21e24001809e8f4f063c7c381912012044409e82e105e244940218218810f013407b806f010d1e7e13e827b1f251e2604781c506861f7c0bb47838b5a44ba3b9d36f0f5916b603781d102be006c03792b88a3b0d3c93b4083810614748df920d23de44648ab87311f8a0a9404681fb04fa09ac3d6887f0f7216b2398c0fd00da0d8228ec51d221e46ac8ef90b70ae702340e28343055e07ec17f8f0104dd) (q (ReplayFast.packedGroup 6 0x4e41fa541b891a168aa0bc4bb0a7d4ea6046808f06a64ea2a04c34b1375501e2998a34a7c71a2434380e703ce12ac2de41ed8d12039a0f3c1ed03ce039a9d5c12f032d4e8604680910a921544a03539fa7c64e7c3ed883127564e8448b53ab811a02442ac854f280d4e7e9cf808d011e19f49d58728a80f28d49c18a06a7ff19f439453e3a73e023404793e3122e26ec33e872906b20d243ed93a18f264e829fbc6b10cc14fce9db878ca7c726ec9cf808d0122022c04793e3149e19a433589f1128a19f41ab80af0e4e1ca43878def0aba0d642118349146a1f6c4188530a7c74f8c503808d0122023c362870f06aa0d5c4b98945059e19b41a589f10fb6171c33e88310cc24e0c2118a34a7c74e7c363870f06ae2514336866b13e2293c1de85c70cfa138c394866327b30adc14753c78b8e17ca9d5c359069226ea9d4c9bb12e64e96167834aa74302340458194a73f1b8452e86ed0d964e7a9cdd3fb273620ba9cfc9971376023404782d306961f649cdc8730df94e6623e84ab01cd4e0e2598532a7030adc9ec537d80d21fec9c293472712002ca34537b812211c441c5379812603e407353758a9a15129b7c39305294d9602c80b2a6bf1d543fa4fb581e603ac0788fb4a6a70e34201935187c23adea2b807e9d5b4d4475681cd1d6d4d460e481cb1e354d3e0ea810128c14d3603384e910b64adc0ac5349a6ba1d4a9a2c03f01e2102403f53438b9a19827edc555037d3f3e7ed86051f9d013602680b2a5bb045c3c152cd83ae045c0c252cb8bfa19ca95cc11d0309054e0e482ff02a54ac626085490af614fa956c0ef008a10f405152a7830a062408f853ea547023403482af038a4d22942c5b70e1d0c5e2818163062e1c1a775c5d51dd5187630e86230d8149e62fd8360a4eb140c88752698ab21c3a931d391068648fe91f87a0862f0c3418b9251873e0e74360524b8ffa0f7a924c08f055a0d0c9e3523fa72a09ba910c55308b1485e22a81af0165483623d83f0a407050c2ac81baa3fb2124417852ca3f707dca0991f9a69a08c28fbc6b507e547d616a82f2a3e7121c71d51ef88d6119c91f92310c2a0fc28f3c3930a061c1a8e8c06f03ba039a8dfc6eb0b061caa8d5c039080e10f403e91a5a7fa02828ccc68f0e4d45f62e385f0a2df19f433251578c0a453639b9390a28701bca38513981ca12b2897c5570e1d44962dd92aa82ef0d0c0e28176a1ff078487f511987120f7a136c67f01cd020e041826d2405443e0b08031052909b6041826d23cd4436190831b0d81441615285ff0ce543fe15f92a6a1cf121c2848360a1cb171c33350e3890e0a52865c2cf068943069ed820d0689429e21e80a09fb33f3c3008fd88107020c8538379228542de23d84aca14f020c1368379227106ce07d81b308aa02ca84fc4fb052942461c983c4a0ff00cc1e3503589d20562812c02f045519d63d986749fab13fc0b2476f8cce171c2ea822a84ff0e4c71d426d8ede09b4078827f20493f2e103822a9f274f0403f479f89121662398c5ef04c509b63b7873104da03d40768e7d1faa51b47e58fbb03f60a8c129879f1f2609ac02587af0f36086c2f282591fb109b60fd903504da39f2398c73104663b4a1eac83907a941563758726a06b40d412981fb1f7609b613e826ca07f0afc24480e6a06b07ec3cf826c8e63020c39883791e1540960fd826d854609b2804c5ef07911dbe3b7912e9fef4f04a0a4fd7a78201ea7e2c0fb08a602d27d9c5ef1f0f0e4c1e44f01a7021d3a77bc10103e53b0e9a7807a9c270e641cb86c090ff071c41c476fa3660de4041456f8dd6160c393435f854609ec0fc826da75209aa041c08304da0d7c88791df241a07ec156834305f615ba1afc76f06be44e23f2c8370b451ec615280ed00860a1c43f476f810609b41af910d0f623ea476191ef05f61dbc77b87e523cd220608084ac8fcb00e407681c5011a0a9403488810f424d1c3aa874f27ce01fc2318f01230e1f94050842d091e47dc0808e1309593c0601c80ed0f421e243aa81f7050e086c334884c9103071415282fb046208dc0fb91870fca00e4076808d054a01a44408f0128053c6625983ab099d220601c80ed11021d24780c7550516027a440c88100fd1f960c781910fca40d23b7c76f0e2703b415287129d8747bc19190af054a0714046810b00d20a2c07682fb05864d043dd8e1326d2056419a84e50a411f96088941c86bf09b40fd82a50f62020c17d835f1ef609f413587af27861d721afc1fb054a0d7c137826b068609f47e247b184da020c17d87b101061f9419991e69cab1ef41644e138b6216ec8fc846923ed220623185fb07ae47d428183608fcb09b404187e522ae07ec15282fb0eba1e849ca826f068643e23f2c1fb054a0bec07c88811caa1d743d0939504d609e413d87e523312216281829491030bec07c81fb054a1d743d0939504de09ac1a1827904f6384c87f87e580ae02d4058855b035a1c3a3d8d20d221e43048ef456f84de0d7e3d7832ba78608c2191c3230d720caa136d105237e46948d58343055a0d7c7cd827d01da4ea4136435fa37e469404182fb225e44140e2834306be15bc0d390248adf44141a181c511020d7e07c82ad0ade1ec43f2835e9103441408482ad0686063ca04487f81164dd243ec08b28bd21d6034934490db) (ReplayFast.packedGroup 6 0x6ea4f7c099012e19ac4f74fe7a306426417f91769fc712cc2684a27813202542a594fc92c3289c7f083791fcd22f67f18961114a04bc45e4961824e04944b04fe3913623b40958902944f3f8c1a18fde93831b7c97a48dd9382267487e9505123a05cc51c88dd0a962834a7b82d30132025409782e50f7e1f1c936881f2636289ca7184c114d2151c1ae94f491bb270487e9505123a05cc51c899d01320254a4285430a8a289c2ae84af0976283446e84ef8dbe054409384ef25d61342a82c99d05a60d4404980290032025419c88dd12f654140de945f028554162ac854f141a28e4a81c4b3025653fe26894fb85ca53e63e48820a407024c0148019012a480a87ed4f9123a0ce44bd94ff29f643f44a55203a40606d287ec099012e3dc410b90e514ad3dc60498097012a3dc487d827d21f953fe19c80990032025c01594ff2a03439411554ff86a2539aa7ec4bb0a8953ee1a8829d8126025c14e54f9a9f2063c04980290032025c04a833911ba04f44bd81251e7e3fcc13e8ff0a9f353c44a554f3a9e60bfc83a54f7867225ea307c60f0d81537e1a994dea9eb157498154f3812a43aaa78c34f29cd53be04b809521d953b651e835d131d4d4e2369352a9d743943358912a9d31c34a73c093012e0a6aa72d4d5124927be87289eea9c7026404a84c10b12151aa70c099012e45baa6fc22105395376049809529b33e0487950038da653627c0d00303223e0239fc73f11111d0e3a18306a9b7025487854d9860e1bf43a1c74310f551de3649476a9ab026404b866b29a9521604c80952909535e01c807d27fa2132a6ad0e51329534e01480d502bd53463a084d0a99f212444454cd869e0e12a65c70d0709532633e869ca98f016405a428d8f820a3417454c5841e084436054c3811e0a8c9f354c1a7520d5c059544f88da0e341f3944f083552fe2d8859c8e5f01a40fb872ea97b11c41c6860507cd52ee08587f6a973153446a54b7812211bc41c54b5855e07349c454b381da39baa58c1f7043152be0ec8184a95b1b5438c54ab83a6039aa54c1d501cd529e8258407208952962448360a947080c13b520b86f2482a1eec10b0386019ca019389277e1ccc9e183dd047152860289298a93f36fca4ec66b1835220e441886e93db52744e283af13d952761d883ab13ad526e219842f1e9d4fa69f4852ea933040407c8f54a0570a94154902aa92f00e421980a0a92b14ac20a426984fa09a29f8c05b028509a604f93f104d1524e3138244a92301f4a47d42509313f5e7eb8756a91b4ff404f548b812e0adc07354598e661d223fbc0670fed510602f8034a8431bc4360477385460b0c3b98268a73f0a8c0fc827b04d54dce143937301454cce2818a6183ae045c0b34a5d89f6293e243836094871204a104a358a220f12510c35d2665281e2ad80af037d27c69368716928b12c44a249dd8b4a25ce41b888a928b4f74268881d1111245e2a8870e91ab13042a04147822606120a0c14700360502221c973140e251448b844314ba023404589dd1486145446a8a21024e12c40cb92f109a127764a28917011a022c4ee8197024e23524eec795108a1e4440e877d128a245c2d488d513ba049c26b840702dd25ce4a28917088629749cf8a61011a022c28b8513148628842b385a5032a1e3c41e4945928a28d49cf8a61011a02444b989f1148525ce2218a5d128a28d41a8939f14c2023404881ef0a2a145c46a8a21140e1b5c2b89383286620c4095888b12e61c6c19d835906fd27c62b19439105a20f42d24945a8820d5c4a2844314ba19ac3368a4f13e2108c70090e528b2522615c828ea883153c2218a5d285b1b0c387542187360fc21e6c0af053d0f0e1e1801f07994ea607d80b4a7430e541e24e018ca24f1a6f7c5630b4926ee21192b088874e7c530844310e24c32221c82d0886293c9cf8a61011a024433489f113764e842a69441148526ee3eb8443149e19ac4a293a90cd227c4416942d0122022ca108a3513765224503870f0d9238046f78973015e04bc48b54898886293c3eb866b128a4ea4a2f5421811a02449c1945f140d502635384ce932f12c440d84ce8887508443887d70886290c3c7808d0116265c0ca8916901b12ec1fa4443a84221c4416880d285a110c5039409291227c41d589dca91350241d38091284221c4416808d285a20342218a07270628d42e392d9084617c434a8660a8135084438882d011a50b44068443140e206c3eb808f2812133aa03c6710e2d110e9cf8a61011a02440459407287228d42a583f5074e0ef44ee89f10926110aa41c3bd07e951fe379850ea8fb1bcc19354798ace16921cbc6bb0be617c402f8397078951de1a6870ea8e30d3417a5465877a138aa30c7d90f864f92a2fc6c70e1d26ee33489baa8bb20743ec54598cd6293ca29c5c70cc126ee21189f0932f26ec9cf8a61011a023c1a593d106920b3c4cb835912e60cbc1aa944983de0dfaa16c123289250b450354518a9a108c29f5449824602340459449122e065c3c8887328415126091939f14c21b3409d89730dfa21c43e09448a5a74b4c37e5449a7ca26eaa20ca352873158c2985407811a024425784bb280d50ce0468091270650c62599307a60e20baa16c08d011e508443887d710361344a04c6ab281150869cf930d14c150763cc88108273)))) (q (q (ReplayFast.packedGroup 6 0x4394a698093005a00641e489830aa615242da8a1713d2231c0a88f6693073e94a6980930052006409f8983142e27f44f488c7013a049c0a88f3c9307534c06b80d5013202547fe854306e616c44c1491d824e4c6a476c91f129e5394476835b129624747d680990126025c04a89f5013a43944e689b91471273652b89f501ae0354049802d0032289c2a48ffd141a0f2c1b98a6907620d747e149b982e63de248fc8ed123e26e44a547d38dd21f4a4dcc099012e43943358a5692630a1c7d1491f86b603640658093005a006448f89cd13ee287475086e51fce0fcc4dc84ad078a24c450089d5146227ac25983ab099e3edc40c882b0a5a10cc915493186b63a8448f89cd13ee287401680190dca0fcc4dc83c501b2032c25683510d863db45168fb113de24c2516ca2d12593db651689369d43247c4fb83510d8624ec516d27b1329287606c80d50126025c51385131276165c7df91eb04fa481a4fbc9cd123e0d6c50e8a270a2627dc4834a1d943a3e344734a1d86b6292ca7294d301ae03540658029003207cc09f94f7130527de06c80d5012a285c2cb9030939b247c06c80cb0132024c0168019012a15745168a271fce150c7b6893b143a241c4fb854d078a12b44f389cd013a0eac2498fcc945b0d6c48f93130dca1b8450b8a1d0ac628b24e3c093012a3d9c4f489c70a563a84840840720f53db604c80950a9e150a7b3cff31eda10bc7b34ff3886610dc869491f923e0d447f886c324d13fc6272851a9373156c4dc4a4b81ae00ac1228ff3147b1b8c1f9491f89ca53941ad80d901ae035404a8ff10b2e406c3708373147a445c912835d29da05cc48f4a3d949628c42b38a3c9497157c2b88a4aa0730544862503182e6445a80dc35b26253fce06b802b0c9e09127f8c4e506b6289c7f883f31fe626e446e83f3132a26e604c8093005a006432889b89fe7153446e854d13293fc606c80d50132025435b86e10b3a151a7f3c35b01ae0354065948529c61c342a7837303e60dfa7d8c493075648aa7d6c55322ed3e9604c809721ca024c016801913711e163c2881f099d3e862ac835128bd3e462ad845c9f1b026404b94ea932b19b44f748ed91da026404b892329aa1b4c37e886f24da19aca70866514b226547c0c6710e31249633d86989247026404b90e491db249447689229bf3089c2f94923926e0b4c369892292a715247fe49238132025c37e8871131e24c449188650b7e199a491c099012a12bc2599375127923b6492835b29a623b4513893d012a228449188e702e641e40a8893b0a220354065809503e643c2491c093012a0d440de81230276499c49188f390e21f049f248ed8aae23764c7893086b70cfc46e835b12a653c449283391bf223b42ac88f291db248c45082d3126e04ac4764df98672248c45082d30da637e449b8f71825626aa6fcc6c725be23ce19c892311420b4c47988e693730f2422f498f8132025c4c749aba7a60b924c7c66921ca250a4c1cf7f29ba0d0ca79495386b653c449448ab859a0494172435b867e23741ad88ab1305253e1a88093012a43f247bc099012e19ac87289b891570ce44588953059a22ac47b88f3824a23b69eb82e49157254c16688b1012602541a8926710e21f041728123025606f42ac89aa86b7534c0498097012a0ce4455835124060de447694d511e60ce41a8920306f223b406b80990126022404b802b129e263c1ad8df9050e3d8417f8f949bf342a417f91a086b7093c122824d06b5263e049809723b60a1c7d2435b8bf607141ad835d1bf23ea47b08fa11f5639cc033886701e23e9c313898f1f5937e62fd8287008642a477991e123be019c075935323ba189c8f1898f88e250da4a7c33906a2480c1bc88ed01ae026404980970056253c8c18fe721323e348c3917f038a0d6c1278245049a019c07691890bf63b6c43391850c4e462c4b0d37b2775253e13c890b8132006404b802b2a0123b613c80990126006404b802b1ee20d0c7d895011f2122ae19c94d301aa032c0148019027a3e041bc837b03e623b4455890b1fe622f448bc6c7122d242e0148019027a024c0b9834312c23d3413e90389157035406581f306f60de40148019027a025c04a890b129e22ac0928df91fe205cc4c78f778a921c3a485c029003204f40498097012a23cc0b992eb12c23d1c143890a92c322f451388c7024a25a2485c9612062404417f8247203523ce7ba9077220e442c17f82872202091c87d48ed8126025c04a88f311da0b4c4858f7106963dd488387d9050e1f0c9ed4f7184f2026400c809700563ddca808f709217226c06a80cb03e6026404b94fd120e0544485834321dd242e06a80cb03e6026404b8095215e1d942db8543216214ac48554fd8132025c8df891f06ba43be87288ed04f2024c00c8097005608ac48982171f22460a7c0c099012e53ac19c8029003204f47bf80d701aa024c87783431f0253dea708372a1df00a400c813d1efe024c04a8f6f04fa43ba7f9c093012a3cfc13e8ff2a9eb0d749394995932a0d7452c54f3812a53cca6e54ef8a9207ca975c093012e3e840c8902c9f630a0413d8fb0a31f21c43e093da9eef024c04a828104f63dda7c8cf9104fa463a8bbc0990126129422e4ffd813202542bf85429eff025ca778f7f03223ff27bfc093012e3dfa87ec55503de) (ReplayFast.packedGroup 6 0x27b406d80cd03e6478c0d5945f0a45446e923885d223553960d2849129ca54044f694ff0a455406039806f211e05a480354ff8d8e036c06681f323c649a2a7ec54d271d520e25c8557290553de32286ef21dd53ce3668716a9db173431a54eb88461982a72c49129b7102c4f68ebf11b150ee29e938e892301cc0d2806d00e23ba40378eb1092212544f680db019a14842728ed103e60de478b81c905fe0abc42e8ec1033a066c73d8e950116041c9df5177815e11826f2c1f7203506964f681a50a4601b41ff840107f23c9426e8de51e4f1c3c8f191ea9e2b1ba48bb4ebfa7da1bfa525c2b10c0a238e1c68a4a834b0fe42008491092a27b406f80db00da008c4718f071e46148c0d285970b361394a6d871100da01bc75780711dce018c04681c310ba3c543928f27056250ea0d2c06d1bb601bc75780711dce27b425d854b07ea148427281a51d7e217478a94e386ea1c3a0d2c06d1bb6008c00b870f05de069409e54dd871a1052a6dd2fb1d7d4e3e06d802325f5238e013801711c6194c1e448e3a71e100424988e2a9ab251c4bb821714a5534e3e082e291c7138426e88e291e723cc37f48e38d8e1c3c06d80cd00da008c00b837b069e0d44058818511c6243e74288fd9cde064475d48e391c623f41de866b121d4e3e1fc84010d8e1244249849501b60334038806f00da018c01180171dca3aac78384e109ba3a3ca6994850e1e0d3c1a880b1030a39dc75e8041032202840e1938ea9a701b40458091112239dc2268f0aa91322343fb5485854a3beaa25d3531e1150de039806d1e120ffc788535180e601b474e83ff1d294916009800526a13ae6039806f00da3ae41ff8eb0a3d701cc0368ed907fe3b428c4c6e107e527b619f91eb0cae0fcc37189ed11a646240389245236d4f5e01f807d076a1e643a453a18a9a51da9bdc06d1e0d4d5603993550802101c82d535580e601b474a83f91d2547ae32b91ea829705340a59354a6a710042039226a5d71d1c3f983dea3d749048f552458c024912920c6e7245f0cd41f951eba3d60cfc456806d07e627b48c4920988020ffc79c51eb930a47ac0378929067e27b486251eb82a2272c3728928a1e304ac26b43318dce0cc487849ed81be036c37286e10b3922b606f80db216222b48f5859d0a2627b48f1833f1d16460e037897100da3b2a745c023002e04fc1aa814292e340040b490888ae701bc0368e8100e23a2406e80db004600941a7835106ea09dc0c28e911d1615cc741477584721dd40ac491592e2441c48a49ed81be036c2cd859d0a2613f43619209245e1c1491292f700e601c40138017078a49048b9916722ba44c48c186011392276c87789eca48301b476a522581be0334912522f8d86037c066914f244b4bdc256520981be036c2cd86c3019a44040f9520782d2430a8f5c33f23ba1b0c06f80cd248212b42ab870f22a2478e06d80cd23c30d440f951df81b603340f9835101be12b4429870ea3bb146c8edc6e5067e4c4a8d0c06d1dad462e78790c502d24132456c657115927c64f8883aa31301cc91a51878fca1c6a456d0b101be036c46488df230e462445383f30dca16744568359231522b6912835d1159462e98187e58fca222a8c4c6e707e5461e3818928940f0d5c50350b1a1621b843828928a30b1f041725183a2ba10248b9517f8f8620fa8bbc07300e21a0c319510ba1de2332883c35524f5228e45193db115923fe47488fea203153c38750fd80e6452a87dc8d311660f6445f50f180e201bc16a8328a1df01cc03885c50c6142c63709312a15f01c4037836906454206095931aa0f71d343fc840107be001c03e50778cba197c3155031854a4df280dc2a510e91cf639e94689ffb075ca264ff383ee3fae15894689fcf125c7c9cf9310253f7e3f788069f8712241f84fbf8b9a18aa7d8c2bb28953e362268f6d872a10aa750c109032205e2597c6ed0e5129a615480ed271114ee29d92fa9497105c33987b3101128e6295817c84d30a8c1344a2d8386042c0ac4a1d80ce072c9f34a178346051a506c1c902b1280639b946893fb0f0402d84e293ef06940a349f586ae06ec7ed811325f5176e3df87c90e7221ec2ed86f892bb25744fa8a7502562dc24fac125025e2bb24aecaa5165e049c62f48ff912e22e409788a291d32574474812b11fd2576093812512b927be03781610052039a4f5c68313d31ba439349e78d9e1be24eac4b9139b1bcc36049c78d461a94a7f49b98aaa16f24c1c6ed06d21caa49dc4c10a7e290c287493783a6522a494c33f07e5247e2e390e529121982483c42308bd240e2f985f100be4e8247bc5630a5923b61ab80af0535239e02c80b8918f48bc78983fd247122de77291af07fa46c214cc093012e0a62450c0831137024c04b94de89df47b47e0827d2411020e04188f71251020ea6994e5123e253c4768515010624ec47380990052006404a8517027e24dc45084b1024e05442778fdf1fd63f842ae852b0b6e150c49e408386b6253ca6980830a2a241c04c802d0032025c87289130a2e240c44d88fb079205441d790bc81070d6c525851529a6231c2928173012a024c7bc809d0a2e536c2db85bb0b62445c0658019253202640168097012a43947d280830792279c45b8151138d231e1ad8a4b0a2a253c04c8097012a020c28b8099012e)) (q (ReplayFast.packedGroup 6 0x10b4181807100de018c7f2901d1e96413c0e5803901d6402480a887d206d5486a8d860309c24004a8fc5bb23bd546e039806d2a361384a8ece8f208e1004825551baa36415c825551baa3a01b4200951aaa3b01cca8f54f780e61374a8e94f72a3f415c823551d80da1374a8dd0571d1d53de013801709ba0f142a6938f0896156c228870d06061574039806f00461004201904b218648ec88a9243028a13a4295900905e6284ca21c6bf0d72143a3a0c741099d4f4e06d80cd035607ca9c8c0f1054a20e43fb8747000601ea9a8ce5f080e396292ec023002e0d4c1ab813ca4b307ec43a517b85564e427ebc0f100e601c48bd8f99007a0a1c7eb884ca4ab0724a21488391064faa177c023002e0bbc0d4813ca20f154c1e25033830a3b0243ec2a503ee0a1c43e41b1819a005c0d8487d90fa028c1eb87571d374f0ca3449ff81ba01b4012827904ee27fc738827b1ce527fe13e82871db5180e01380170d8e1b141e4430393fe01b474d83030b5e16ec76b45ab89c2180a181ce9b060601b40138017220e16ac79a83f920663c8a2d5c30313fe3a6c88385b10b560fe40138017206601b476752478046005c36486c7028516ae4ff85ab06063a6c0368023002e3784a8b8f0c9e633cc421b8e7e935f4f944d751079d3601b403989ff1e5a16c47684e9b93fe01cc74d840707fa441c03985af0b7645a2883d25d0b62459a74dc3031d3627fa839d3d327c941be8ad840122b940ce27090329bff37fc92c50639d161c3a82bc027002e40ce30183c49d37009c01180171d3613841e483c5028604fc36291069d3701cc74d840124aa16c48ad4e9b9d3649642d8915c9d3716bc6ffc5bb22bd28fe78883fb1e0d286612a919a93ff40cc18184df0d8e1ffa1c7c8710f824be2181c9ff060601cc0368e95071e419c205906b208e1c149aa8dff0a46137452949ff860601cc83485b1200d2256039806d1d2a102c835950526a90e3e039830320d216bc1c745a788a65304387438f8b4e0c0c1c78637091a037c06684ad0ca6193451f8a4113da291436786f910ee21bc3f48823081a0e9c1d789ff0aae0fd425784b9262e28621c7c07320d2037c06d906b0b5e27b4522863d0c7e290451f8f1529ee1672181c0df019a0c0c20083fd080640841c7907120c241cc2d79062871f0c0c1fe85a7071e225481088e2912b1004038806f1fda412c813900b06f20ccc82b82ff13210e3e1818401071d183e01380170c0f19241e44391804e005c1e3864521f50e3e1c7906f0b7640321c7c5af0b62402a181c391060614544f64303872201b474d85a709ca01b427a84fd071e01b40388e891d1e232452292471d324d4423383ff0c1e546c18186070df221e43bf816e860722541818a40aa3701b4748c0f51d19183e037806d1d02072474883791d090c0e03681ff00e23a240378e811b92018c17e83031d3e0b2c307439180da3a6ca72806d071f16c474241ff80da01c474482a51d1907f60ff81fd0e710c0e9c4938507ce00441c8838f277e0c0ca8542fd8c0a0ac49c4938507ce00441c8838f277e0c0c17e950b8df21ce4437524781be0334256806d1b92148c2ab903b1d09169e2d085a68fff008c00b870f28ee542a2d3c7ff248e27b42d3483f87f63c822d3c5a7107e21cc3be816f2217236437e932b0dfe1b2c46986370c7e442aa8cc5c50be5509e038806d284e3b9a526c63d0c7e2932525c21500e201b412d46038046005c0a1813f021f1b24883410d854a018ca0193e720361ccc9a386070c06043408782310e72052c43786f911b11ffe52595190ffd3f3606d80cd00e245748e281f3034e484c0c787b11f9954664f6852309be1b1c01180172a2f1c3c177950b86a204f2a6ac2af28854fbe8f190fd88a21c3a81dd1e30e1d1ffe92380df019a1ffc81d83fd08064084838906120c712b4828c4510e1e478c80750498f820ba281dc7ff248e037c066807320ce37fc83584ad0812416c2288a538e1e478c80346338ce21a62317c6330d6a18ba3ffca4b248e27b481d90490c6e54543298a530b4620fc3ff85e708194126039950aa077292c92383fd2042238c82f903309ba40ec824901984aa4062824c63713da4afca8a833929a940ee038902713da175c1de85ef203200f40fb903b04f2086c3cd87bb208203c415282c2a07718dc0668017016a3d5481d8287208140eea8a8946a06727b42915021804e005c36386c5079237f2471c0df019a12b434a904900e240848318605056211d4216903311c64172819c071204240ec0789063056210b406e8025088e11243878f4f069e09dc819827d27224fbc4265049888a1144387834f01ba009413b86649497491c06f80cd00e601c487e904b208e407425683fd080610b4822904f088a1a54824905108da292a87ed24721fa27b4039852309c21b1c8ef9512a1fb27b487e83fd0a4613848a45515a5aa1bfa916d22d08120ff491b522da44e100c9165513a46654461fe922aa013009c00b9008aa1f40c4a86c00d07cd06c60d880b0a9b7036c4fb524793da01cc03681a5248e3c249a994db284e411aa6dc1a500da01cc9238f0900de42fc0b494daaa17095480b5509830a43de87b81911f09541e37f874125a15416013801729ff194c1e354e593da1482923c491080e06944f6807329ca491ca13915aa48f) (q (ReplayFast.packedGroup 6 0x2506037806d1d5e24ce1fc8eb4907f0ffc41f48e380da4d5474c43dd80da008c00b86c90d8e050c6e4414b81b601b403180230712238c1ab83531f9a06147438e6b1d0607dc025808b07ba052ca5d48e39272292c28884e312660ebc4a045ab84c207fc181807300e201bc0368ee91dca3a9c7448ee709d20fe41fd8eed1de216d42d58e8b24ba095428881b1127227fc77145ab80da01c46e8870e84c3098447185ab0b6a16ec50c4fcd8046005c09e4a1980e6008c00b900722963874a8b45ab91c616ac204826103fe01cc50c8fcd1cc641ac7f0916a9f9b01cc7e68e9f200d3f3606f80cd095a036c0f992ab1d3e49fc2ad83f4943309840398e4b23be452a471c5ab0812101c13081ff00e648cc833935124be1c14471807322ce0bbe177870e91c7008c00b84df027e155429148958e8e01ea449c287014516ae13081ff060601cc913905b1cb216ac449915b05de4a12449c07324a6102c92b870508d203cc29084e520de01cc03891c300de433c06d80cd03e60de40cd911a8b5701cc0ff826120b639642d58fe122b516ae03981ff04c216ec8ad45738c6e18f431f88d3119a17142f8426183fe01cc1fe840111c6098450c951284c3238c2b98079080610041fe830308e607fc038806f04c2434c8e2905f24b6072c2748705112a224c12a85aa84c3238c252826091c7100c20083fd03fe3f3447192471d3e45847f0d3d320753f3603995131c92477c8a44573880610041fe830308e607fc039807100da018c2b981cb09d23f34a89922d235e1a5446391ff0c0a03c4a8793909f9b0c0c0ff83fd0802100c130857309d2072c23988bf1f9a129482f889524b53f36471888d00e2018c74f91c72722485274fd2470e0a148c26f87fe91c7408482f88e320c13a5e2ba87f10ef115ce03790d321aa01bc03890a30d2a435c302864d11a5098613085731d2e193487d4e9783fe0ff420082610ae63a5c382852100de3a7c86985bb21193ed617d886c9d3f01e42b982611d2e1c14290840308020ff4181847303fe01c40e584e91126288c12a8e9f238a16ae8cd921303ee16aa74fc07100c61a542dd912b05fa458a74bc40107fa07fc06f80cd00e6544c2568a198b7645222b9c26108020ff40ff85732042417c47185bb200915ce130840107fa07fc2b9922b112a3f3450c489588020ff40ff8071238a48ac2728023002e144409f814305e2466c0fb915d060610041fe81ff00de434c0e5922b0e0a01c48e284730336069c88e8fb5242602342d5d02307a6406a2b9d24701be033425685b50a22418a130c40308020ff40ff80df019a496c25685bb22c107fe06f80cd004e005c130889503fe0f1427085ab0ae610042019071095a16ec8074573804e005c1e284e109ba180c2b9870e8b57009c00b94ff03ff16ac0ff496580de01b40e58ea289a7206c26941ff912a07fc4b28e971d3e100c25290709d3f01b474f4e9783fe25940368e971d3f129474c4e9784c21c14181889503fe259474b84e9039611cc0388e9f1fc2114c2269031204d3f867aa85bb1e813a7e2168e9703963a7c2dd82551ffe03ac01c807100c63fec43e8ff89d2f01bc7f685bb1fc125960ff806d112a180c1d3830300de25942748e811fda100c4718fee92cb07fc181889508e6098430183a700e201bc4b284031d2e1c144718fed204e072c80c8f55089a40c6836838d20820244811c2a501e2100c0319391271201dc9c2810d07ce003c11793bea033180c1d388e3085a3a7e82080eb007201c4813806310fa406274bc60320a241c2748c7f51d1b201420b496580da10b4239807100de018c74c8e811d12408c222845303963a5c735838d12ca3a74300885b0fea201420a85250a564e3c741496580da01c474480630d2a3a7c74694bd270a29a20ffc303112a11cc130806d08020ffc74e8965077a07fc2d092aa83ff01b481181ff00de3a040e5842d00c63a441ea502381160244735844d1d2d259644a840104c20ffc036830300de3a042748027002e0f2426e806d1d3a1c143018e852076144445f8a2302de1e0443d86fe912b0984301830300e601b44b28a5320ce3a54205906b112a16848039017a5563fd68f18f1189ba1c3a44ac07300da3a54205906b206201bc7f481cb08d203cc038902300c6009c00b88951e224e243b393c30fda3fd41e3842d09353fd62f7901703ee08c480382ff06f2414a44ac073200e1494039806d1d2a102c83590310e0a01bc7f481cb08d203cc30180631fea1d9c3f8857509ca148444a905786f649da81ec1f704613fd60668073002e022c048808d1ea241947fa819d089a02ca818c07100e6408c152903c9e23037c039808b01223d447c69064949701cc03786bb0d6a143a4b2c9651496294e2709056949701cc2dd900692cb01cc06f80cd095a16ac228860314a5098630183a7060601cc013801729ee546ca9083c507921114525904704c2536c387426180da01cc918855d00e244442a1852b13f2194c1308215044e135c4b2882190421f241744a4baa36548403683032a463a3c0368027002e0f142228f0b08a610b48188f112012292c76f5031871a01b40378eab039601c4772847301b6018c011860110b61fd440284150a4a14ac75e818703363beca599030aa47009c00b9521078a16ac201951b004e005ca9083c508a6) (ReplayFast.packedGroup 6 0x1d243b4874726ba052c01d807901be033408385bb095a1114228870f026605540ab80bf018a070c1178e7f222508be21687470fd61fcc3a4807100c60e3420a83e70e661494117938f220504ce0a5810700f2100401d807100da005c01284e509d222b428c84cb077a04cc170834f0456096a72ac4e9117d224644880790802453a448c06f00f2100472a88c9211222442ae88ad25aa442a72ac06f0b5e4224448c14b0e8e4d7403c810722a21e2e0e584e902a9169e03c83fd00e246bc200922b0e8e200c039806d0d2a231c8ff81b188ea1814154867280f3052c039807100de06c403c91b1217e05a42d39353245a48cc34a923924020aa40788ee88b4f06c40a5806f00e601e485f8169112200ec06f80db019a008c2d39237081648cc2dd84ad085a114c7dc80eb00f61d243aa80a1031e06440c291108b4f01e42d380732401169e0d8814b00de01cc03c90bf02d200ec44885a7246603cc0388efd2361169e03981770d2a3ee491c80eb00f648041548e5485130a2410d448f819a009c00b80b3078a063c75641778c06033400b92170b4d01e67318603029606c4448807300de3bd47718255091e05a403c90db216a42741bc90c90f163da477f8177033a042483e478b80de01cc0388169214a00ec066806301160a1c3d8818f024a1d94a5890dd0f3611a4a5a417780de01cc03890a5054a180c77a90db019a018c00b8eff033a05dc83e878b26b602340e287bd0ec6119416290d904f2113405a4eff81b6033400b81f3016216dc95f417780de01cc03890a5054a037c06e8063004a063c0ce907d011a07140bb8179215a14947c6827721b209e423293409dcf0a1c04f448f8362052c44880731cc600ec0378ee701e601ec3a3935d091e3bfc85a810702a6482a247c0730c063bd47718255007601c48d4806f00e601c485280f3111a018c03d874706f246f415381c91072123c23288b51fae11348e44eff81e63bf61528ee99d66395672a874e9dcf052c0d8889100e6398c3018ef51dc61c1446c8637074e01c48e59219081a0a9407887e910ee095437c919d0da647ea771cee302d20de4771807300e23b9c8e7925f2436493c15280f324a93b9e03980710816472c90c924d054a03c492a4ee380e601bc86d840b21bd398e44881b100e63b9c7318ef51dc53b9e448814b0246036c06687051dce4aac0f983038a4215641814ee7836201cc4488ee726a20982773cee906f63b9a77ac0df01b603342dd81f3095a156c81d4ee98d8e4492773c0df019a1c3c94784ad0aae4aaa771cee3080e102492f4ee3a4a6102c92b4e6380e6180c7318ee188123962448c07311224502760c1c929a922460a58073229606c406d80231122063ca84814b036201cc8a58891031e048ca808071225a3acc3a787bd054a03c40668017283e02c2448c07300de423c08381232a0201c48968eb30e8e1d243c487690eaa03c401d813109963b048b38ee122b610241d583a922d602847c2825522461cbc048889108924592770c073004e005c1e2842d08a602847c24ec180e201cc89680dd004e005c012848d080e102c837916b20120f2489185d703ee086c13c827b04ee44da756c4cb02613a7e2a6845c9d3b53f43874e7b8b6a1c3a0d8c07300da052c78481b11cf63b4274ac4a529813a4e0668017052202c2744c08f03f61cca73dc07300da01bc75881071bba037c0668e891d26478c73d8f2b24f612b273dc06d00e601bc75883791e2e07240388ee91dfe0a9417f81590eee50141b187111d1203d474a93bf10ba022c760819d1cf53a568f1806d00e6377406f80db08d211947968f290b3614d43874e9383de3a26038807300da3ba40378eb101b60334011876503e63cb41bc85bb1dfe3c5c79580f508d221748194e87808206440984e7f81b6008c0cf818487bb009c00b8551220d09862db82ee836306c413085b700e601b47848ddd05df0dec387426180da01cc76841b180da01cc0d88f0883ff1aec1fa41b189ca0cfc290414b80e601b40ff826102960bbc0d883dd1cfe3a547f08ed09cff0f740368e7f1d263f847674e7f9cfe0f7403683fb1d3a3f8476c4e7f81be033425687051d3e2866291852111c7155c181c4b907e906c6177826103fe0c0c039807100de01b403180171bae3a3c7848ee51d563c1c2398a3f039613a41c48695290a231c77d860507ce1ff47718e7703661c3c0d8915705263bd2177c26103fe01cc03682ef1e123c1c1fc8f0c85df07fc13088e305de27fe039806d12cb3b3c76a83f91da1238e039806d107e3c7479584051e5d20fe41f8f2507f23cda177c3030aba01bc130806d03fe238c06d814b019a0de475681f3034e063c038870504aa0bbc239896513fe16aca1383f91dd927fe73f83f91cf1259677e83f91e0516ae0458063054a03b44ff934085df01cc038806d1dd23bfc73d87b11dc1052e13081ff060601cc03685ab1d120f7450c814b1da20bbc74a414b94320f74036814b1d260bbc767414b80da3b9c2dd8ec900da01bc77385bb1d4613a474283fb1db225942398a1907ba1574152870f04aa3a1c4ff94b302953b9e1fc8a1907ba01b447182ef1da93b8e04582a501da1d9a744c26103fe01cc0368f091e0e3b2c1fc85bb1e193a1e92e81b09d0701cc03886ef0c61286601180170b6a15442aa813f11c5))))) (q (q (q (ReplayFast.packedGroup 6 0x10b42268ed301220e343918079080201b40388ec701ea02fc8f5870507fe119c0a58107008e07dc397810d101e072c248849a858701b40388ec7054a03340138017078e02d42eb85ef04f23b1402381f704361e6c3dd82c285fb180c06d80cd004e005c0f991e305fa0cae78883c485fb180c93d42eb834a01e405f83dd0f3a0f742008603019a01b400b8e6f05d602d494080b285d701b42008e6f089a3b4c1c6842d08ce01b476480f50b42126c7468810834b01e4200848d0296041c05f806d0136010407782eb034a0bf4288879723d63b4c21992a500da01c47638063004e005c1e388b50bde3b141958ec88f2f009c00b85b10f2e0f1c32983ff080201b47999209086613a44f247978136123495242fd89ba180c81d84dd0802009c00b887d078e0bf43cb487d8136123422e41a5829601e405f82eb09ba03bc02084010c0601c403681a510fa10b438791e31d8e47ac12a8ec91d8a22b6152937291230cac391487d834a009c0a58079017e0bac26e80410c06041c00b83c705fa1c3a3cbc017004e0f1c04d806d23d617bc762829f1d920a1c49f8493125d0bf62eb808b080201c403691e31d8e47ac2f78ec51d9207dc152828704361e5c9ac872f07a651a20d2c14b00f202fc17580ef01160ffc23384010c06037c038806d00c6009c2d085110a2e06948f58ef10b6248240e584e914460bf479d90570856149432e85751df21e8c1558762834b052c03c80bf05d613740d2879d8c060bba0d2c14b00f202fc175802701be1374200806d002e06941e3842b0bde3b1403c840100da01c4763814b013612342de853d1d9223f43d841a5880201b40388ec705d61374077804101361234031842d0b7a3b2412a8ec5065650ec0d2432b83ee0a94449887d0eae053419542eb813610042468603004e005c1e483c50f3a112c44888ad0e0a17ac28f90570896048c93b85bd09ea13f42bd86c1271e0bac0da88e9034922b63018401004e026c3ce8017078a112c448905723d5224629187051e4d1e760138017078a123406d80cd0f3a4a942ad852303e61c148f5479d804e005c22e83c48edb02840c794ae8e8319ec317472384aa3b122d5c6c5257d030e75987490eaa00ec0518279020e3acc3a3935d02a61d243aa84030076018c01180250186028413e818f032216ac12a91590e9644ea2d5d121295e43a20bbc60302ed030e04580c282670ff420084030076041c039807100c641bc898917302663e2404580eb04aa449c061c1f70186504c1e89458826704cc12a9126826701c4898803b00c607dc099844d22da4514048838d28b23aca061c1f7011603aca09874726ba4d64397815507a6030ca34422f8dfe12cc3a041b1906e16a20d2c12300da23f40da8896817f052c09180bf230601b403c806f034a3aac70583fd080242f40d89206834b052c05f8169034a01b46eb814b024602fc8c1807926f60fe4a8f8f0c834b009c00b81a50e460f1426e822e834b01b405f814b02d2048c8c18dd703623c340d2807908ce01c477285b103de3c3c77f81cb1cee16ac77d4723817e052c091918301b603340f9855b045f02fc0a581232306478c03681691bae1c3a0d8c0df019a16ec9f784ac834b02fc0a58169286e17bc80484dd00da02fc0a581691bae005c01292bf28ee08aa05fc079029601bc03680bf1d56041c0d88f0d08ce06940e584e9045e3bea2d3c511117d08be036806f1d5601c477282a501ea52220d2c5a7017e01b403c81b11e1a0ffc0388ee500e601bc78785b1034a27b4522822f13220c8c1ac888314921c943918f130652181435e8635148108be4f68a4500da3c3c0378eab00e23b9403982ff1e0a220c52487250e463c4c30294ed148106c603680bf036208bc3bb87790f661ff4765807900da3c1c1c48a3f00de3aac0388ee501be036c0398695290a231c23a86050cee0f9c38884e509d252fc787422f81be03342d385bb095a01b405f85a700e23b940378eab0296041c0a98f051bae1db473b822f088e123a3b6c455091d169e03680bf1d95123e1bb870e845f01e403680bf1e1611b4048842d03623c1c1c4806f1d5601c47728dd700c6026c746845f0e1a521474e8efb1d7a03b40e19402836301b403780bf1d56375c03c81b1085a11142288f0b08da0e347658e8d0ee208bc0e18ebd1cfe1c3a117c0bf00da052c0378eab1bae06c403c84451d9608bc246810702aa13942748f0f115a05ec28c84bb26ea39fc912422f80da02fc2dd8eca8363037c0668027002e12b41e2851100da01bc05f8eab00f222fc27485af1e1d05de06f80cd002e114c25694c107ba1c3a05fc0bf01e203ac03c840107fa48148ff8faf02ee44f2099c0cd004e005c1e380b5091e175c13c876d0f3a086a05fc14b007601ec03c84030802037c06680730e8e1fac05f922d248622442dd84ad085a111491e846d071a105a05fc7490b4e02fc099814b00f2100403790c3020e1da43aa803b01b6009c0118017045e0f1424784cb1f7a04c4743818f036108be06d8023085a11347de80a1031e06440d8c185222904ce0a58079080201bc861810700e246d43a487690e8e00ec0318027002e48ec048838d0e5e3a248ca91e9201217bc26584dd078e04c40c78e9308b902fe2d388910e8e200c03c807100de02fc8508695218e06c485940bf8c06) (ReplayFast.packedGroup 6 0xf7495f8015021a01e4061860307ba01bc0368eb507fe02fc75c870502963aa40388ea704aa3a940fb870f008e03d4013801704c239b41438947113a054c49c8a350a2210b41e488930bae0bb63ab879b04350986066806f00da005c05881ad1d45054e36886f910f21dfc0b6410d80f20054061806f017e100484983dd0f39030e037894107fa1004869401580f201cc061801507fa1004086826120de16c46ff81cb02a5098605f8079002a0ff420084030186043492d8705029605a4248410d821a3bd4117c5bb02671b1c3618522821b052c00a816900f2100c1fe80c3017e048c06f80cd0266043425688e30a461c148b041fd8aae0fd2099c14b002a05a4446807907fa030c2d7813282a716840a5801502d201e420183fd020e11cc274878b117e169c3bc851511721fc446c822f0ae904ce038806322be44ac0e5847309d24e4489f40158186052c08380bf00f203340368017002a04cc0a985bb0b6a3734764870f1d2a01b42dd8dcd03f9054e0a5812300f202fc08380c3002a04cc0a9807300de27fc2d8826105871acc357850e84c301e4061814b017e0054099826113fd054e0a9851f0d8e15441fa84bb05860bbc4ff42eb833a02ca161c0df00da009c2dd85af1dae13a47648a13271e3aec2958ed3085611240fece6f29660cda099c153026614820a9c06d0d861c1441f848d1dea0bac1fd8ece8267048c06f80db019a04cc29184b907ea15642ab81f3095a27fa099c0df019a01b436187050a2627b441f855d091a12b45258e830a4d005606180bf00f2052c00a810d02a6148c4f681330aba292a0a9c12301b603340368023002e12e41fa85590aae152c0f98897030e02cc47e413380da1c142898e831172234c2f888cd075e18ec792410d85fa148200ac0c3017e01e4036801511b21c1428a883f117e16bc2748f2307f63ce200ac0c300f2052c091807300e21bdc2b98015117e43ec28f84e909d615441fa86f90d6e1aec437863524da19c438b868311bd005606185730296041c03c851111721bfc438881b002a0fe4233872309ca168403688c30af63c8c0e58e970f15005606185730dfe21dc3f488710f8221bc0a5851111722234083807900e201b403184110712012426683af119a1b1409988df0d9a00547768e7b0b5e043200ad26d03fa005495a878b02a61c6a099c51111720eac45a83af119a1b142a980c30b061c3c086ca4b05da138a061c2c3004e005c1e98607017e0b0c382814b00f204341e883750c6e0e9c06184110fd221dc88540c3829601e405f810d05860f441ba8071026605dc30785110b4e16bc1c884e9085a44cc8a38f8b01e2030a307c14b00f202fc08682c307a20dd4382849087a30f4c05f82c30e0a0434301807902963bd412a873302d2183c2488169111a00ec08380710b62169c1e884e923a6467c39787471d664872399c0bf0586180c77a83d30e0a18dc08683a700f201b4013801708221fa443b87330b623cd427487450a22181a3a2c6ff14451cce301901687a702fc16187050c060f4c3998ff50a451cce1ee879d017d0f4e05f82c30e0a18dc08683a700f2052c013801706ea236487d88d309ca1b3c37c887110ee21e440d87e9106e10441e985a7146a04cc45c84452562230c391c4b3099d0f4e2d488c886eb180c08380df019a01c4036806302d23b1c76a81771cde3b2402094b3066e12b42168890866f01b40388ec7054a022c73d85af2342072c23984e907a64efa161c10d0c0602fc03c814b01be0334038806d058605a41758723066e0dd43998ec71daa180452d8a4d077a12b428885af143e13a48d0473389ba180c038806d1dea3bb4300903b0a2216c450f84e91e690dd60b4872309ba180c06d80cd00e201b40138023002e1c3c39983c721de1bc41ba837b06a23b1c76680b3030a0bfc47e88ee8e67180c0b4872309ba1c3c19b810700e601c439985cd0c611cce2fd86ef0a420dd41bd807100da3b1c76a8ecd088a16bc0e482ff1da64d348d047238c06009c00b83c9078a149c2e290ef1d061c0c28f452780e201b417585270c023bb477a8ec68a4f2814095812712290cde301807100da137428b851313da13a481d83370e1e3b1c4c583d386ea0bfc76642eb80da3cdc77a8ed8858701e416182eb0a2e144c17ece5513d90bae05f82c30e0604341d3807900e601bc0138017079222e487790fb0a2a23244f6855d0a1e12bc267881b107a16a2161c88d021a0e9c0a5810700f2009c00b88d905860f241e2851f0a4622e417e86fd10e221dc437881b0fd20bac46f872321de234c1e983d70c7a104401d85270396072444145278b421394301807100c605543b887790fe21ccc3a28ef5088a16bc89a917522e207f429385748e8b01cc038806f23aa45cc0fe85b1095e143a391c8d9004e005c16183c905fa180c29183dd0dfa21c43e086b50be60bb438742c391b2043416184919192442c0d8c1b110f10bb610a80bf05da228a17ec6cb0d9e43bc46942eb80e601bc37585830a1e12bc26742c3858601e403980710a22169c1de90fb09d213ac466862f0c7e19c437c886f24da1c5c78a88de858701e40398071004e005c1e283c7146a145c2d390fb11b213a4275862f21de19c437488df034b1d1438b410d80f210040a580bf00da069417582fd23d639bc76480f50586)) (q (ReplayFast.packedGroup 6 0x4ac17249dd93ba1c6a89bc3af1ad927c64f885a4a26b158ca3a5133875e1c8a898c7c10ef544b62418596a1bf437c982512b8abe1692134c1fb04d1449e09594faa24b0b34a81512181a6167288ed2710df9446e368939aa227038c256510b81ca0ae4883c72f0b2e1cb2785c4c31e1541868309260a1f7130c36050ef87e61b9428d50e98756124c9808722a1bf20bc40e8722a1bb12d42af92e4a1b31b546a250d78caa24a27d2c12b1f4943562ad942c8c1721dc400860aa19312342ae85a2a18f04ac7f14eab8b7e3aaa85ec3ab266a1c8a85ad2d50df942b60958ad6a14f007401983c4a14b1b142e29420a1470b343698304a13b181480d509389061672846c01511653376254845c98db1b3436986cf19b931966328c750abe31b2632c5670ac63192844c1d303713b8e9f58ee2a10b07ac1c050838ae253ca83ec6310c5a41ee2448294a0e3048c4d5506b8ace0e42832c215275d418e3278a3ca0c3209c417505b80aa02c2794c3bd1e511dfe04e877ea0af124c2d1477f859a04943bf81968b97172c10f85f29d4f171475350518a9612ec02f904180b60fd281dc657067e09725fac4b517e940ce3348c4a9e073c0c37c50318c9a18aa813c12b09a1133e1d784cea047017c1e45021859a219498f501982563aca80bc0f901613ff60938aaa9feb13a47ab4fefa9f6135a7f5c7ad0ff53f9e2b387169fc30b3436e87389faf194c34f4fcd842e3c5e78b92669f63026c0cc4fa5a9f642027c6c4a50b793e2e3738657245d3e2637087269f0b12347b4c6710d393d7631b86989e77085c79cc2cd05c53cde35b854089c70f142714f3580ae02ca795c2cd1e553cce31c89e69e5f04bc759c9c71d653cb609789c71d253cae10a82e287470e8c1ca8f298ca617c26ffc5c51bfd3c9e23c84850d393c9616689aa8e7b192c39e4f23a61e1352751c64b1d453c762b3930893a700544e94f17859a4f8278ac2bf0d393c4e47a93ab13513c469f987b09e171bac3604f0390e220b49304effa7ca0b941668c909dfb0d3c14f4ef982e62d6a749ce930df9223604c8035027a223209cc557077e04e277ac33306453bc61a7942c9ddb044c09e49df802a277a774c17327493b9e018801f02853b8e4f38c849dab00bc97d4ed3859a0b9a767c12b266d3b1e44587169d774f9499093ea9d731ba431a4eb583ae045c0c34eb38dfa3ab643887c110362812755c215074e138a754d3e10dfd3a9e32485f09d4b50c47444ea38dc618aa74ed4a71d1d3a562b185671b1129e6097812b14f13a4e82488709d1312cc47b4e87898a1b02737c4b31cde4e0a741c4b311ee39be97784ce9cdb13140ad947e9cc703d498e4e558d5e1c3a705d3a5041a4f6a6ffc6490be50e3e1c7926694d3073c0734a4d802a2552525c2250be5291609788219042135a520c015139128fe017818494731b843954a358ca617ca510c2b90d39287e32985f4940b4c3c26849ff8d9a1b4c61449f581e63f9a4f2c55513e9275636c8a2087ef017c1fb49b9838a49224dbc0f320f509a607682689323022c534498f80d252d24a3c4752595251607f886a90d311ac4344153839e054a4a0c1091d0d224e0218892927f071c51c49078a9a241a49cc6c713a924be07790a6922b0754a5f48fd81de46aa477c4710835216e035885a90ab00e442a432b88ca0caa10cc1db043123a62ad917691a7154c7d248cd83a20582464c1dd1f6122e608b8ffc916b03c4a5948ad857a524a451c0fb29812136075884c8923076c248489d8cda263a0d9c055036517de15a85f6912f015c11548918c9a0fc2446c39507e921f63d889b6907f181430147b1811a023c9d2479d89161e6e15c80e68f2f121c27d936e8eff4ba4172474583de26e239ec6e312511cce1b48b2e8e5f1bac394460f8d7e0ca2303c0fb016d180e922873c8ba3122c0f087250b35169e2c488d48ae71b6c36886d71b8914ee37986f107b5149e6228d39025e2d6a275c12f128913366cf83b11b09098601c82608923047c29d441183ee0abc118404d81ee01321eec4bb0a810f4e0ed814687a3174401a43918d9a49bc38b4375a402481419bc3930e0d0cae1c5842f08290bf630a8fc284c303aca46807a8097012c20285e507690866241853d0b3505de2e984210cc1054e0d094ef030d052e2aa9280821b080412240c380b202c205fc053253101e631c950a80c718147f5401580de01b400a80bf00f2018c086814b1b963a8c77a80c31d6a3ae478892aa8297037c0668027002e0ff410c814b095a0cac061414b87fa10040a582190e1d052e06d80cd00de156c0a581f32125052e10c806f1dea1144846410d80c6005403c806f00da478c08683fd1d45043605f806323c601bc036801500f2052c75191e300de1004849840300761c2c03780df019a01c42568ef5085a04340bb9085212e3d7412a80eb210e22b4841410d80de1c2c77a908c80c7005405f8079029604340318152843301bc3018e0c80c7100c1fe85af0b76018c03780db00e2008c8469085212e42540bb8255038e3d74843908320ea06140c787b080c7100c1fe803b0b5e16ec037807100c642348429097212a05dc2398f5d210e022c07582a5280620e43aa87890e8e01ec12a908303ee0a1c77381250431054e08685bb00de01b400a8ea2821b005403c80c30c06) (q (ReplayFast.packedGroup 6 0x8aa46fc67d0cc51ffe2a583dc81bf27e43ff80df0a4229348468151004e27b42ae872b06b2274c2af86df002a0b3418387cd0fae206c84089c9139e152c25d854102e228244d048d986a226ba45fc0f100fd229e2ae85a48fff1ffc2ae94e48fff005406f89831309037e80f89f913a6037c4bb897d0ace27b206fc9d3002a037c4c589ec81bf22fc06f89d32072299206fc7ff117e037c06d859d004e274c03788a7130e266446c88df0666431246fc06d02d20ccc78748d991be299436b807300e201bc834902911b20de44de832c91bf01bc8d0900d02d24252453c9d313da237c45380db019a0cd44e247ff8046005c0a1813d0ab2491c3ff49bd80e601c435e89bd27ca1efc93687170ce2181431a8a5aa07325dc16681510e7e0d744de473f8dae1cfc9ee48d980de236481c899891b325dc532807100de0c8c194835905964c449ee48bf93a6236445f89eca0a74be44cfd2e90325009e013899f203f1bdc2904a29a7da49aa511c4130cc1284e09792f8941f0b343434a09859e0d1a4fcc015139527168c191e303e626be2a7942c91bf274c51485670ac6284a45fc8df0ace22fa4cfc02713a600544ef89ed0dc2262e4e5856713c5261e5328567144524ae1a88184914f262c2b3899e81bb1f5c1a24027804e1b944ef40278de6037452680150d9626141668027114e41c447148a781ba1bac00a89e313a61abc06f80cd095a2714336892b069e1a7434f870f0ce218dc2a583910ac6273a013c0150d5e037c06688a7095a27140138017078e0334336892b25de1a7c1a780b30bde0a7a453c015077a155c4eb866b257e24aa06ec6eb0dde1bcc37288a701ba296a461c12f09ad03764bb8a090046005c46c81430256266453280dd01b601cc03889bd06e64f941ae87bf203e414c93686052959229e52686f31186261c80c88a691871b2c4e986fd10e21f043759413283e230c438881b135e283c86388de935f158c9f648c38d961bf443887c113f2230c09589aea83f0d443579100a82723fc97c53f3a36213a48db4ed982d23b629f7c6bd0d6a0ca29f4c2cf0e714f8e2a5870ea7a7534437c53cd83c20dca39dc1f70e7610424dbc467136d45de0579176a2bf0d348af489381da224a8cbc549232d434e2a790d2a6c7019c9b151ef88ca47ba9cec407007e01f298fc549263d449e84082cf224d14be25a81730a5d4e6e09793e4a7270d4c387539180ba0f129c7c10127994dee9949373a5d24f929a8c1f1264126ae1678687824a26aa0f6c68703d94d36344872ca66f12cc09392f189a24bc4994532186da0dac073531f8afe16f26fcc5c51bf14c3e2b19302a61302a414f53018cc617dc31a52efa50a4972972c0930132117a971c15b06514b56193824706594b2e8e591dea5631adc35c8120a5570ef42f852858ab64a0636292dea4bb194c92e9271844a4f1a937c5c9077617c292fc35127254976362925324b7156496f52578d7a1ad419352558476084a929c65309c5189631286c0a49f0d440f78fda89ab12cc26a44e38b8e240c271524d88f212b25ddcbbb0cda32a225fc4bb097e4bea924c1cf25f549160df81bb02264fc287dc05d02850e9626183a49b4f1bcc87d45738ae6369a8c0cc5d0e4631ba09ac355037e06ec09a9180a4871a0434e51ed8d02198a8cbc57b11a93f068cb8fc1050247b24b8c9711d95476633d86629d0f1bbc7435181812a00d2317c5f70c5d138e90984e29263476449891809dab3b5413b521d813248724e6d1cb1399433e23e859c8c5f18bc86781b6a1a7060486949cd89822732889c0cf222548f61ac9272a463075c0b0522f983a19b46c3492f808a24ba916c1d7022e057a913c1d925f548961d58c4ea43b0e5401a521b872a3c9c21552198aba220a271d4530b8e475400e803309c5485e083815487430e84215521586520c940ee8160a3531c6c98191a8a2b7033c8ad45298fae21942948346a127424c2a252138b8e514c333820323a9482e9068fc30d3505fe0bf8540a4131a7c8e786988e871b343a1930ca40f4754a2951fb865247ae08d86c0a3d313d427e8206a3bf1bcc74351d58cce1a0413b42d985ae0b6401a51cb85b6472a7e2c0591f89474e18686c0a2eb13048ba51cf88fe12b28e5c2dd0069472623e84aca23b1b3488e41a58d9a0692524c069272128ee24985a89453292451d855f1451471e37984c505ba1b028e2c5550e1d470e2ae8390a37b34149ed8c629f2302bc7c851ab8d7e0c928d4c6d519b5467e0ae947ea33b1554a16519b85ba0c928bbc55b08bd45d62a7853ea2e70b3c1668c8ea2e3463c9f549b983f626e2874c56321d1279605481ba83cf079c07380a913c9434e26485409b4f1b3c6d350cf8dde18b2757d0d31d5e1004867516d802a24aa130c28704c145ae1c983daa2cb098ca50825ca2b315c48ac516398da1be28afc3390709456625a92e293d70ec48ac45838b0627aa8aec8051021456e069859ea2b30ebc69851578aaa4f8c3934bf589662fd28a8c66b1815129e253849f01cd453e3348be8a28f19a462745cf8cd22fca1e8c6ef0d82173c1e845db8da6176a8a2c3b907e9408616686d910913aa616690210bbe176475451418d061a6289fc0f52739176e16687390f0a176c43782e30bca1be2810c6d3204144f636b84b50ae24fa438d513b859a) (ReplayFast.packedGroup 6 0x55964919564aadb00640659298aad709ec7a455699e8617947a755678b3a15242a25565aaa255947c594f10cd6252aab2cf8b14ad558e04c80970ccd558627281609de70d3c1be4edba76e2822739ce731db60a1c7794fbf8dd21a0c7df555f8982151aaaeca43241a117216fc03300620b7aaadc64d1249519600e929883ff155c1de81ff28c950de01884c726ea50dc29f55598b124152aabc0fd294155562ae9450aaa710743305551a9e2020aaa7c6c30d8e147aa69c10703960552354c84729a61aa42f4554d8a7a4a82aa5c0f301e239120abc10702ad4eb636993ad1e7155262f486a905c5551e0409457a8ae26f2aa2c66915cd550e3348d268e27391c7168df10e2638e2aa0c66918a154fe1ba8b8eaa7b0a94a34553b84aa375a949c467252626f21e5c44d079554e62299364aa6f1d540505535848a096aa99c1c9242d4e76079939caa6310cc4fa51ed8d6247b2a97cb6b0cda2c8aa96c12f16bd16462c89198aa571f5c9e855298cd234c2a93cb7302562cc2a92c15f005e0912a91c6691b095486584812b19054ef607a93bcaa3f3f0c28752698d8e0d5c93450c1859e4302a8dc4fb036d545e1a7836906f9544e9ba83d30a7d41fe00e907eaa1f015405c550981fa07ca965d2cb0069164e37585930e55540626083a0a9ff0194a7f42d185a20b92a7fc06700d63ac29f1c6c727c553f62b194f2a5af1b442af92d69fbf0e2c20b8fdf07694bb696884b125d953ee1ae82d3068947662e691d8a58b0a1c07692c4a753112402a93a8a9ef15641fa54ef894a4882a76c67b2685539604b82b9271d536e3858709037153461578236a3571adc8d5483f88ea20faa67c0eb00fd530623d8360a97f0ccc121825ca1eb4c8439544f18d5613c27c1c1df2862167c1b28b2e92f743d40c88f8285db295c4a5821712f5010e7ff8ff900860a1c176889287af01ac1eb8838a97700bc09e410b82160552a5ac351233952ce0858178a9630d440dd54afa98a09daa53c1d9254d524e2418f6c87330e641e3548d8bde2092a44d4c50e9552161578838a8eb00e403e5459830a509e00d9426a8770b4c1a3543783b60612a18c1df02c950a602f8035077620927bac08f011a3dd29dec2a927791dce0fc827b0ee5509e01883c6a8431c9434e511f88da11d488f541f96c22d642b18b56a463045c91852c7809e4b1aa09c04f02854fb6240839b1c754f162ff8ff30f52205c321536ba6fa0f84988c00d2593004c43a467988ee19e292ec23304b547de2119374a3eb15242bf8540a3cb04440b151a183ba05928c2c12b230945062a585a69e0305cc5f44bef81e23c0403f44d3857a043219ec33d1742134c5f88bd50c7e2fb431b863d17de450492e8b1717e61b345418df993562f1a5f3c4650931209602f822a89a70cfc19e8ba10c6e46245f983f30dce1b945db8be7059a134c5f2851715062fac0a8873f06ba2f1a269c63707e61b945f386e317de1b9c5db86cb0d6a0cf45d084b115062f540a8812b0c760f645f684f10be220941d384d2867b18dc6fc8bf10be62fb419e83f30dc62fbc31d8bd48be70cf411391f70be537e66fc91a117dd37e631b8df917da18fc5ea51e38b9a1b028d0c63d17a93f06a67871a9717120c2154b3b9a2a0d746664b2d8be2475422284e2921b173431648019e4e19fc33047c589524f12306c3670705103e1a6908086eb103c43888770f8220043e2873d17161b545968b890b820dd439e8b8b067e195c81d869907e608b433886e50c1a2d641ec8b7886eb1cf41ba834f12192cb619f865524820fcc59d86b90d6a4b242f98f2b16591f163e28b4a96cb194c34c47c58f8a2e2420788710f82139c10a822727d91f8e214853e8f8b1c4420788710f8219ac58e87e3165a2d9410a87c496cb1c442078871171a19a45b2866b163a1f8c596834f1f821f5c4e98efd052e02b413391a106662cec8f1835d1695478e8658b4aa3430d3ca66837d06b224dc93984a11ed11f8e1a783390442457c3f1837d23ea074c15b83729f832e3431b8fc1171218e49884fc1881e21c43e084e7042a089c59687c5a7b62d2a207c40f0c6e195c9f58b8c881f103c2738b8923c61f145ac863b0c7e2e2c39e8b8c8f8b2c749f58b8d067e4684132938b1f81139e32993c6881f478c9b58b8b06ea2e349f5863d16b10dd65c58215163a0cfc32b8f8b07e61a7c34c8b3b0d6a1b94246867116f2139c5c482270be22cb41d38fc5251a0b345ac82e307b21f141ba8fb90fd209f420791e500ea021c13144e78daa1704486834d16962cb4167835d27b61efc93687cb0e721c742738306a7db4f6c596536b8e7a2e349f586371249478e1a791e3171224345c693eb1e6618dc988c9251715243648689d3067e0df41c281d30cae1a7c34c82bf271d468619f873d2341478e1a78225052e478c5c693eb248f18dc9e351e38e7a0cfc32a91a1a482021c12e5095865e4c52840c32f23e941a607a8469268140e61a78380a06b017c90e5029839e0254080936aa03f073c0c2500d833a073c0c2802326f13c3e07a849894cb0194a144a5b8c361662025c42f0095271604b82b501cd26f6236838d07bd084613b82110cc126be0e59034933303fc2d791c8931703ec23c84490166007c21549878b8e198a4bec67d0d3125de038806d002e009412d82630ca6)))) (q (q (ReplayFast.packedGroup 6 0x3d62321c1f7054a03d424584851eae3d4c7a0809108ce01aca8f86430ff64e149a393890462072c0e382fb1e7a4b7479f4643871a190c1f086011eb10fdea8f806b1e9203d401e807f0e8e1fcc9ac83f71e8a0a940fb82b104623d6c17d848b090a3d5c7a994b7137a072c0e384e51e7a298479f43f7aa3e3d2407a803d00fe1d443f687470fe6118c1fb85fb21da3d6c24584851eae3d4c04889bd09ca13a479e952524620c7479f8f4d038a280a1fbc46301ea50bc7a984851eb60fdc24e47f581fa5264735951f007a55c23d6c1671e79190e1c6846d137a0f843218f5b0c0a09447a2464389ca190c3fa8f3d03a21eb23fac4e501fa13a47ab80c90b621d94950851b0ab220323d6c0fd02c248c40b289ef00363cfc17d82bf05720af49448f491e9a3d1c7a28f5501ea07ec951464389ca038c2458f5709d23cf40b0801b2535012e1c4951f08ce0084ab785e51e9203d47f586011e8a0af432183df0f5a12147a9896f283a012a3d6c0fd00da450c0738f3d03aa3fd2321c5e507121fd43cc804b1ea61fec3d6951f2ade12147a494df0c8555c6079807ea9bf17f47ad86011e8a0af403887fd0ea24e14010846700d603d49a294df1cd603f407381c103a64e241538f4c9fd73fac1f0556f9eb621047a4556581ea1272a8fc40107f239ac0648f4ea9bf02447a9808f1e8e210432e8f5a900709ec162456986263d2a1fbc40108ea213ca1783e507ee3d4c2b488031ead3fae7f58642a9af073c7a0430f861e3d2aa49c1b71ea1519e034876710ea202c009841aa4b3023c92c531585624c529fac01300c50ac607a82b1080220fa9d9c6951eb14c76152806910ea4d040fa81fb04f21d2c7a353159cd64c1e1298f4aa27f17ec0ea848700e6189c30a8f451eb20a940108685269e039c7aa80fd1cd6102c89f92afaa363d4a89fc09108ca511a500c7251229251e0e48f3d0a1248c242bc1c110ae3d340e281c91e7e3cf429e818c90af37a4247480388ce280442b8803270a203c1f08f0f00260e2421689471e9d280615484670ce5251e1548467292614f479f81c503863d3479e89471e8a18145004947863a426a1fbc3891e9e00341c388411eb20aa407a846700d61d9c9f3931d106a503421686730c0a3d141fb8f43273e3d1c2fb8279227d210615485fd08ce4ecc15480f5128e0b142fe83ff108219ac32149478552251c3db50ed9e920aa407a8401107e3d1487690f9848e3d2a876cf4921da3d6420082a901ea3d0c01e807f0e8e251e4018946a1db0aa407a8401107e3d1486cc24f1e95426e0e08f410f06045c0b28f3f038e41b627f8f569ffb09647a54ff98c0a0e2423a83e69f2751845044f7f8b62143a7b7c357015206fa7b1c0e703da519c8cc4f5f8d3e03fc132439f8c4e1224521839f07e13b76179931500b604fa749c66918b12a0e5288a8d0cda2b8a2e7c66b0b9d29463358669150514062808a509d0b12e4a8f45018cd6257227bc50109ee1b025f8c10d04c92f9e9338cd895e32bc4140827b1ec52bc67af827d21352a1660b8a798cd22fc2535c8d715e1298e28686c094b3472ca3e4a5194a2296458c812b161d29660928127174529465428a6b025e29ea0bfc54f02fd0e7e1cf86669467526c82f4a27944e41b421b8f54944f10f42178f5294070a9c53249d181e63e4c4b749a581d6535a1e5c0590d8a1b1c1e5497580ba05121e5c395079525be2178be689334fd424c492d855a4c72489c5bb0a45243633d890c91f700441ef45b98b72220246bca791ffa2cca468c2110cc919be33789288a5b12cc983852c913b108c332466f8d3e25f42d7866e913729d43348a708ef71a0434c466f8dca1adc23e92af0b3a444c0ed91f688731b5c86c433d8cd619a45ea42d18cd62ed209ac9030785010e259812709a10086337889b0086006444e809300560084016866f026a156c19e40438086559404b82d1124610e2168c89d05a2289c1a6909511410b46168866f0126025ca6f833c8cdf248c0219565012e10e6337896e85a3010cab286f71f5a10e43bd82d112dd1dee0219565012e19be31c91d912e9178e37b85228873559437b85e313a218fc21c8a328bc722740498097012a178c47d89a502e643b47b7828529be24b22f1d5650dee025c31e863f0872476452844399f5a0b4648c85228087234446b8125003200a4170818f027a22744898f7f012640047a082850872178c337875b109a05bc742877b04a61f0416880428bc73dfc0498f41050a559431c85e310963fe41238ffa91a3559404b892311a1244e04c8093012a1f7c87c48d79246280c170889d0126025446b81b50ab23b7427092e50679235e04b91d91225234646891d90c72235a501c92305c222740498095003200a40a181b5117a559404c809722de476452c86cd1d663a4c2f18a0294b35594531863914b124662ab83bd25c92276a78808300322464491802b29e208ac065863725320ccc132433d932a227419e520386aa1b248e24919869a228484a920328ed244eab289190c72244a901c0d5019600a400c81ab03e6154409f4a27944e0084049802d00520064015813f0286153c09a50f78132024c22e5013850209f480950438d721af43154f7d82d2410a76ec357240539d60c88f7c9ce743dc8034e719ce63b74738827b1ce93b7613e82811db9) (q (ReplayFast.packedGroup 6 0x4d6c3d181790aee063c2d092bd1e813ed67ad81171e7e071410d8f4500d2023495b862929864e249c28fb509ca140c7a8860525920f9a7dac1171e7e023495b81c504363d1403494c327ce1ecc0188fb51eae47cc30283db1ea147ce38a92b70cf13ed6a61803123e63d44a18821b1e8a181408b8f3f011a4adc0e28fb4a987046408b847708ea11c47ab8f511ea6141c9f64629809618a437786f102c918a608d81191bd2478a10dc569043518861f090ed1cd5086e08d8119005e37a4122821b1ea2184e31086290d81086e08d8119005e091408b8f3f256e086c73593c50436184c735538784963d0a309cde90c3e3d6c23a85fb011a012c0b286ef0d82184c7ac840321364e1a95bc2a1256e3d6c01794c32aca19ec1224159809626bc0ac8f5709ca1674ab5c5b11e8155a6a4c8f40aacb530c7a482a72add4ade1548f489407056495b89bc8c4b10045018e6a8c3f187c31254c39e8a0a947a4546b8e4e1ad43305447839a426c1888f4ca13f5094ab248358bf6189c4278f50862f023ca3540c1890e427a025c04b29863d5a025c04b1cd60c5c7aa957f2ad23d44ab58f450382038c067846929424a647a1801f07e217ec0608de51e91012e02583171eaa55a47a880e3080e102c7a78f590b32185441a8f5a80970c5c7aa804b08ca3d4c2348f572ad2546c7a840c1862e3d54abf95691ea255ac7a280e3012202340608f531e7e0e6c0eb81d91e7a3d3411c84e50529012e0258f408c5b1fb424b404b862e3d54abf862d2ad63d140e0804b039e074c7358f3f1e9a02341579446aaff03ccaba462d8bf618b473595691ea2038c06783f12af7007c94c462d8bf655a47a881c101c618b41f88a4307263d4c7a780912af518b6ab5862d1e8955e604780912af23d1aabdc03f14c955a6abd9568aafb0fe488c557b9e820c5c7aa84672ad63d1402581cf03aa074c7358f3f1eae3d3407984e910b90c5e18b9574a88b08d47a0503f9ffa39aa18bc3171eb220d434a8f5a862f4f14abd956b1e8a070418b8f510c02100c9b5862d855e40fc7a64317aad63d14a618f572af607046f4862d1ea6024441a8f5b207e3d344c793c3288a3cf4281907b00620c5c7a55445855e0bfc43682310bf6003ca2294a48c5b0e6cab58f450c6e038c52192bb0bf655f47a7803f081201fc3a3935922f63d1c2e6865d0c5955f60db8a43088a444c28885cd026955ee9578f5b29863d5c239846f1ea23d4c33d8a42aaf319747a9556b83823d0411a81cf03aa074c7358f3f1eae3d3441a808d1eb63d2c12782471eb23d247a180f1054e00f4ab58f552af22994239846f1ea23d4c3138a42aaf310242018f4f1ea2189c946556b881655aaabbc0f12aeb3d0411a8e6aaae70aa4164556f861e3d32ab5c46914c9530e0ea8f40906b4abc0328f4103a2073c0ea81d31e7a3cfc7ab8f4d29863d149e28834a4f315441fa483585661c5404681c101c61d9c42e883509ca13a433b92791ea155a679e81d11e814abe23a847708e23d449578f56a98740fca6154d7843639aaa61c21b29860234a6b8f3ea98739ac7a682b303823d2c7a0824f048e07547a48f591e863d5c078803d08ee1c5450e8a650f66100c204840b0cee3d447a78f550bf64a329e2c0f11e91441686c8f58a07f074c7a04ff3a6de3d3a516c0730042039ca4582a105763d1c7a28f4903f640fca3487a9106a441240bc0f314c91dde2448e3a8c8311941c5841687c309447a488411eb108d6025821b849a3d2a025cffd1eb203f47a286410192012c7a88777253652847a3801f006e3d0cab481fb0435012e0258f5701923d3c3208f451ffa3d6401080fd00da18041fd838908e60f843fd9385268e204c8bd8f47057208d479e81d122864e3c2428f551ea63d2407a896e846b3d147fe8f590c0203247a783fb0712012c7ab847307c21fec9a3917b1e8e1fe495a8641046a0bfc7a58f4d04a6074c7a194c31e9108d611a800f135d086e7e185fb22f61e843c4956b043519060648f5b1e9e3ff47ac8f450bfe03f4aab8f432ad228b47f983fb080a1ea47a88f55102e11ec2dd8641095a1bdc50c4a2d9e8655a49e24777891203f40368097126e0ae47a680e722860abc0e78f3d1e7e0bfc5168777268e40f47fa4a2d945a139494d801f20f5530e15c809701fa01b4a728f550c86039a81fc0210c0217fc7a8903f1eb522167ad846b01ea17ec15080e509ca221479e8067039208e47a282b51e8e530c3d986770e2a537a11cc1c900ce0bfc3ba9389277e4f0c00782388eeb00240058774a58703d415082bb056e3d147a393151e8645ec9618802910b0fac442501b811e07ec80d54df89f63d5aa20cf3d063a3d328f5c11923d550be0af8f3c8f5b139427487aca5bb072c0e38f3d1e7e4b747a051df857637a4017811d285e1b048ef86ef048950be01782bb0c3e0c3c12246178fe60c3c2fc80871ea217ec30b83e508063d62a0ec1e10e4a1974983d5670b3d4a8e7a582471e853fd69838f429fd710042d78f549c27023c156938894c302f4062846708ca11a42358f511ea63d5c7ad93ed227e3d224f7c47f0e4a16bc2ce49999c265102189cf4b06263cf2025c0c91e9e16c45308f5101fa1d941a889991eaa52847a1804b13dd26664cc90d51431298652e84fb0e7a14820efc1df02c1280e1ff89ef9ffa) (ReplayFast.packedGroup 6 0x21c7a3808f14c91dce2bb82fb017a3cf401780e5048a3d1433bc2ff0c533d3430ecf4b0af30de47a04577817a3cf495b8105006215dc2318487090211ec7ab8f531eaa072c048957f277e13941ed8577090e3d5c05e8f3d08c6072c23d8f552afe041495b84811ea602449df80670ece1fb49f387b3268e12247ad80d3003617ec94c8e6b0af23d6430d82371e8915e6205849d0ace19da2bbc5771eaa012c6f48f4b1e8252642dd84ad03e60dec93d457780620a54a6f957f00620fc42fd8295098a139405e8f3d256e04146f481cb08d24efc04687751e7e3d1408e86128a1b296c7ac426f84de01fa283c8bf04df0014118421b8f0e4f0c0fd817585fe08c205ed2b7020a00c46f481170232046c79f808d017a086c0ba8f5b057e0ae415e8f491e9a3d1c7a29577068601a4314826f1ea221647ab8a631ea624fc237935684df02f40ba8f5b057a3d1413782b91e8e07ec95b8f4928d218047ac82bf1e9a3d2c08b8f3f068655dc12a87731e8509be05e81751eb60af47a281171e7e0afc7a682b91e8e0d0c0fd92b7247d05d67a4826f1ea205d47a280bd01ca00c412085031c7509bea228e6b00ca045c79f95770436023495b847527ce1ef4abb957282eb55dc0ba8f5708ee09ba188d5770c0a37947fa426f843601a408b8f3f011a4adc9c4938527ce4d1c025826f1ea21814031886d00260bec1f384e502c909be05e80e5009649d20bac03102ea11ac23a8f550a1a3d420bad5770436045c79f808d256e02f40728031009605d47a8860510da0bec7ea421b817a039406881171e7e046c08c92b70062008c01480bb018a071c0e28f571e823d3487f823505763d6c7358f491e8a086c7a8883f05620ff47f58f551e9e472427f844526ea3e0a10dc04b1bd228b42848f590c2238ea05ec1171e7e00c418885071ea202f40e38f5702eb142414a40bd8052008c025831101ce3d04a4c81751eb63d2423580e9017a3d3410d8f45022e3cfc046826f26391436284870684df141c7a8826f1ea617ec28193ec8a0f05d47ad80290046012c18880e704363d1495b850684df05d47ad80290046012c18880e704363d1495b826f1ea2141e7a080e9046a5264a8f883f1cd509be1378311023604640188de90a0e38ec37491e28a0f09bc38881751eb611c4014802300960c4407380e904363d1403481171e7e023408c92b709ca141c7ab81c70a561d8c3d1857884df012c05e8f4d04de056c1b9426f84de3d440ba8f5b08e2104c014802300960c4407380e9017a3d3410d8f45022e3cfc08d92b7006238ec2fd885f260e3d5a137c1751eb6086c7a28605137105d6014802300960c4407380e9017a3d3410d8f4500d2045c79f808d0236046495b80311bd21ddc8f98f530c3a14347da86c10cb60dcc7a382fb02b607ec3ae87a127864e54402938904de05d42bb450d809602f42868f4c8c3b37a40258119023602f47a691f31ea617ec30e89b91ea147ce32c850d0d8126e6014802300960c4407380e904363d1495b846d1e8208d4a4c951f0c0639aa42fc08d038e50f443647778052008c025831101ce03a405e8f4d04363d1403481171e7e023408d8119256e00c46f487110e421c943608f57038e19647a9846f0a561d8c3b387a3101615e427285778b9a106c3bb838d1ea11436390832106e50c461888419a88a4f147354311817a3d3420c8f4b0622426a20cc46304363d1403481171e7e023495b801b27ce4e243b39347270a202c2858f5b0832120423c8f511eaa18149fa80d3109e4a647354419822e3cfc04692b708c6086c7a280690ece202c2858f531eb6118c04692b700d21d9c40593e70f66514c20c852b1eae121c7a886050ce5106623180310036106c20c838b085a0f1c7a7450b88c6122424584851ea23d5c2868f52817b086c7a28069022e3cfc04692b7038a02f40bc850b08c6122424584850ece3d447ab8f5310161436295885e8a1702f40bc81171e7e071410d8f45011a046c08c92b7009637a428685fb0c3a3d442bb8f470a1619747ab8f5308e614aca334577a56e07ec931450b8cb6197434586c10dde559c285450d8052008c02580e7017a05e408b8f3f04363d1408d811900623ed428691f31ea5143601880bd0a1a21647a88179022e3cfc04692b7038a086c7a280690232046c01480230096039c7da876710160e34034804b1bd2106c292850b0d82196c4dc450b8e3e142c2cf450d817a05e408b8f3f011a4adc0e2821b1e8a01a40188119023600a4011804b01ce3ed43b3880b0aee4d6c0828de91eae4b247a9852b127e0d0c7a3865b0d82106c1c68f510a1a1dda964cf3f23e701a432e89b993723d1a7dacde91f6a3d5c239846f1ea23d4c531c7770cb2298a7dac04b1bd221647a884671eaa3ed42368f529f6b12ac32c867d0d82142c2ce48598a121dda2bbc0bd02f2045c79f81c504363d14034808d0236046495b80311bd21d8c2bb8f5710b2119c2328f511ea6142430e93ec90b302f408b8f3f038a023495b821b1e8a01a40bc87630052008c02584630cf355a407345779bd211cc7a8861d1f8505e60118029009603a4abf80e708fe3d5205ec1171e7e071410d8f45256e0414011802900963d6c7da80e92afe039c7aa847b08fa3d447ab86050e2a02f442c8678817b55fc7aa847d1eae11e47a9852b017a))) (q (ReplayFast.packedGroup 6 0x72417f945a868705640a78f4502fa3d5c0318f3f017a3cf495b81050a7a3d4c048841906863d6c15f8f4d039250fa1a1c0631e7e05f47ab853d1ea614940ac814f1e8a03047a88605289d056620c80c11ea202f479e84e5029e3d140be8f57004600a40ac81c91e823d3411a86131cd63d6c1a1934f1eaa0ac47a4434381ca0dac48a4159829e3d140608f5108363d340ac82b7057e3d247a38f5b011e07ec84e415989ca0564abc83431eb5056605e8f3d029e3d140ac815108363d340608f5100ce4adc9c493c10b3e053c7a280bd1e7a019c95b802f24b23d1c3a5827926823d222cfc60107b250542bbd03f1eb1056620d8f4d09ca05f47ab81591eb6184c7a0441b81823d4405e8f3d09ca053c7a28067256e0bfc0ac8f5b2af24e249e093c3083618041ec8f59082209bc1f08f4288374adc0a7886d1e890f8612b8e6a82b305640a78f4501823d4495b860510da0d0e0608f51029e3d14302867102fa3d5c0318f3f004600a4025808f0122110c7a38f53090614f4073915b0cbe3ae20acc14f1e8a05f47ab80631e7e03047a8804b01ca056404780911e8e3d4c15c853d1eb6167c32f86051d72110a0acc14f1e8a02f479e8067256e4e249e181591eb60ae43ae8f4682b303047a892b70c0a08da0a7cf41046a39ac0a782bb057a3d6c07280d102fa3d5c0318f3f01823d4402587650b6243b40c08f5525161cbc2cb414f82fa3d5c0318f3f023e047405e8f3d256e04140118029005e012c6f48311029e05647ad861f2af2122c12280e705f64efc0e48f411e9a1c948ef81f10b3905661a183e11cd603048768f50829f0d0c0608f51029e18847ad414f817a3cf420d814f02a20d0c246817d1eae0c440318f3f023e04740608f5100ce4adc0828023005200bc0258de90c3e55e4245824510721d8c0738747256a056439286ed25aa0c9c7a1824d0fea040a20dc41b2ae90f8606083e11ea1106e0608f51017a3cf4272834302fa3d5c18892b7020a00bc2bb841b03923d047a684e501823d4430990ed1eb5184e2458a008af3120caa6457781823d44200817d1eae018c79f8031009602440008f5300fa120c29e842b0ea2165c21687ed0a17168424b441b80ce4d8c3b3941105f61ff400382450bf6213a1a1c17d1eae008c0148f55269e3d02188c0230052012c074957f01ce11f47aa417d8832018c79f855d06220d0c17d802f02fa3d1415d82451bd2047c08e861f08363d1c0478f5b0bf602f479e81cb01823d4403392b700461d9c31087fd1eaa216c7a990291e81106e4f49380868705f47a28311057602f479e81cb01823d4427480631e7e047c08e92b7020a00bc6f489af0ef21ff420c93bf011e02440068f471ea60f9c2fd82450cbe0c7c360431188323d3418880c11ea2041405e8f3d068626bc3bc87fd26d205f47a281cb09d2018c79f811d00ce4adc01793bf1c2600347a383e7056a17ecabc82451eb60c9ca3e86ed0e2a28aa188c34301823d4408280bd1e7a26bc3bc87fd02fa3d140e584e9256e0c447a483df2aee00349df434382fa3d1405e8f3d039603047a884e9256e0bec7a48f4b2aee093412383111cd63d0c01e807f0ea21dd453287fd0bf65432188c24f049a3d642018e6a82fb05f47a4421b8c0a05e20bed577017a3cf40e580c11ea213a495b81790c0a3d6cabc80bd1e7a4adc0e58f4b01823d44274810502fa4efa0bcd37d26220f9a031c0bd1e7a05e47a2867700c505f617f85791e99018e7a4817d01823d4401180290096184c7a4821b1e9a55dc0318f5b017a3cf40e1808d01823d4495b8105004600a402593bf09ca13a47ab848b21fe1c944f7891502063ff434f421b82fa55dc0318f5b02f23d1405e8f3d038602340608f5100ce4adc025821b280621742bb880509ca13a47a38f570a1619747a9838d0836149433c421b81823d4401180290096184a0bed57700c63d6c0bc8f45017a3cf40e180c11ea24adc082804b057e0ae47a68f4705fe0d0c10d857702fa11cc23385251eae3d5434885af2795018e20c80c11ea211d40bc8f450c0a02f479e81c3011a019c95b93e70ece4d1c3fe862b1e920c440318e6b002600141f38151267d18ae0608f5108ea02f479e81c3256e02340bc8f450c0a21b20bcc4190c5602f479e81c3011a03047a892b702f23d6c7a5824f049a3d6473585fd284505e604680bd1e7a070c95b806702e205e43158763256a03047a88105005e012c15e824505f60b749df89af024213947ab84c9091619e6ab585968c5703047a880230052012c23a84671eb63d5415e938f1e8105e60bc91048aef02f479e808d03864adc03393e7280a1d7a0bcc17101823d4405e80230052012c31b8577057a05e4309c46308ce19e20bcc0bd018205c431b8577057a05e42fd80bd1e7a070c04680c11ea24adc7a5824d284639aa2bbd2b1208618ac35d8120818302f479e8067256e37a43b9885901823d143138f5b0aee3cfc04681c30c264f9c3de95731e91184e3b980c11e8a09040118029009603a4abf80e708f63d522bbc11d023e184a060c0bd1e7a00c42bb81cb01823d5a2bbcf49256e21643b985fb017a3cf42bb82ff1e9a55dc98e82c900163a6c3dd48598aee0bec05e8f3d005e4abc7a58f411eb622b47a282ff0f470de47a6477380621dcc1f84777a56a1d340404775a56e) (q (ReplayFast.packedGroup 6 0xfc0be880727824f0c03d814d0eb905f60018f5108f608dc2fd83f1070e05f47a98f5b0096086c05e80631bd223bc20b8525085a42dc1378f57038e3d0479f928f033e061a137c5b31e8108de7ad80031ea211ec025807304360684a458f4702ce3d1405e8f49054a453210dcf4902ce3d14152957702fa3d4ca228e6b00ca25847ad41a19e9a11ec02581c9039a3cf47ab8f4121ce14242d987d30b3905f60018f51148617ec0b380031ea23d240be8f4d017a3d141529577036e139411c85031e7905f60018f51073611ec05e80731e92059c7a295770096522c7a38707148617ec80d85032a363cf40e58f56817b000c7a8807300964abc7ad80bd1eae11a42378f551ea64db43428a42817b4abc7ad80c500063d447a4957709f63d0489f94a4800b000c7a8806300965132001c063009600140628002800b001405e82b50c51053617d806300960534a1740bd817a3d54a228e6b1e9255dc0b38f45054a05e413793b31eb61cdc11b400580c6012c001c0032ac200120bcc60502f90016001806f02f211b42398f53000a3d5a0bcc0bd1eaa3d240b38f45054a55dc0bc821b02fb18049d98f5a800b02f47aa847d288a39ac025936d000a0ff47f5817c800b02f47aa8f4902ce3d1415294451cd655dc41f8f5b27660ae43008f4722f61ea49ac87fd0e8e0f8c00388be800702f47aa8f4902ce3d1415294451cd655dc79e8f4b000a17ec0d08f5b2766100c137886708e63d4c7ab8f4105621e8c17f94d10f4a4d6495a8747141a000c45f42b1817a3d542d984e502f615e429a837b037a1d920d0c0050bf651147358f4902ce3d1479e80bd1eaa0a94abb804b107e11d410d801524b213942748f471eae16bc23e859d29161f4a002cf3d1e92059c7a282a5288a39acabb806503423d6c30284750436110c43a886d107200140a88894834302f47aa8f4902ce3d1415294451cd64ecc23f86010886219c4318f531eae3d042d9865d1e8e45ec9ac8747268a05f67a78445095902f61e78f4902ce3d1415294451cd655dc02582b1017a10042338f5b02fa3d1c04b82b901ce01bc79e81a1111e0c460328839271229943b0874727860014a0a8151046106860e481a11e9905f60b38f45288a39ac7a482b11eb60f3c05e806306223d3415f831303423cf48e880951e7e071c0be41a1857e018c0258de90386072c79f8f571e8202540738e7f0e1e068429b81868627059c7a281fb011e119ca228e6b08023d24152957700ca018c025883927121d843a393c309ca5054118815106250c460b38f4503f6023c23394451cd610047a482a52aee0194031804b06224e243b093c309ca08c417f831382c23cf2188c467288a39ac2008f4902ce3d1415280630096072479e82b504621ea49ac8747117e001c0b084e524950ad60e48f3d05f6426a0b3c167056a3d1c7a4957721f20d7c7a1416780e2012c0b38f5526da3d4c18983111ea10c4e0b38f5500e2012c23d80e7005a00847ac861b24190c460b38f5500e23d2402583111eae11f44e280e700423d647a3957706be4e1a188c1671eaa3d24a228e6b00c6012c188840327663d6c18982a92aee5114735806512c10c46236809102ce3d540388f492aee511473583111eb24ecc7ad82a90836299401e938686270d0c0e5942e86233d24a228e6b00960084073847f1eb617f41548867047b15dc7a5416780e23d24a228e6b009643647ac80210816039c0b384191ea221047ad8317091612141228f571ea60bec1a1831309d2280c4de80030ffa1d441fb4167a88a39ac7ac8f492aee018c025859f1ea2189c243848107da3d6c7ab8f53048608f40b3844b0621167e7a488410d1a3d6a2bbd4470897072c79e43e1807e0f821fbc4012ae10f8620389d084df100c301423585fe50ba0bed40b1ead02f67a88f45017a3d0c1fb8f5b056221042bb40bd854a01acabf846300c6012c98a8f5b090a122c7a98f5701220e3431280bd26d64f9c41c93890c024d1c3a393851eb20f7c3d682fb04de0f8205ec0630096072c7a08f3d046a02f473589bd0ff61ff49a3875102fa09ba1fbc0e50096190c73583f71e810c5e7ad848b1eae01acabf8463040208247a18f4705460c5c20dc34325b910667a49577083208041048f4306be3d1a20cc4811ea6121c7ab84891eb655dc03182450686535c188c40b06210d0e0e581cd28810c4603280910552118c7318a65293600dc1c992b282fb0bec0af415981223d4a0a7c16102be13e428291d281830e4c17e40bd80c6012cab040639bd203047a880631e7e047408f80bd08ea11cc23684671eb63d5c7a98f550cb21b0438f85af043102f60118029009605f47ab834308323d6c24580e72ad23d041a184191eb655e40be8f57062205640a78f4501823d4405e8f3d00ce4adc11a951f1cd63d243b0841b0ff61ff49a387510a0e0534a0a441b81823d44a8f84191eb605f47ab82351cd602f479e92b700ce05641a183112af21d8424580631e7e00c44de83df1ea60e2429e842b1e9e112c42b44199e9203047a8814f1e8a05f47ab8343004600a47a08235269e39ac1588f54868705640a78f4501823d4405e8f3d256e0d0c20c841b1eb6181411c8f4d056e3d247a392c322f63d543d487fd297a3fe47a992871e9d106e0ac814f1e8a02f479e92b7020a0afc15c8f4d1e8e) (ReplayFast.packedGroup 6 0x189e04d8af121320a1c8544625813609f44984621a4a20a5230fc01d005e04fa30ecc4518760ec461e461b81f202da30bc67d0e65184e23c842a8c0711bca4a45f987ee119c975459f837601540dc45799d6e26f22bbc34f27c5061e08981cf030d15a607c853780aa02ca0b5c12502d644c497c42d98d920b6436045358cfa1cba286c56313e1142633686691811141e6bb866d181511d62c0817e889700cc13b82b902ed106e211916e883317540a644119df6481420391fe87db16540f087d287c71944700805f22f90f3e111829e873353b48ec929120ed09b6340826c86870efc0fe432d869a103c02d9094864f099c1a24325aab636d218bc3530442420218ac34d06270cbc1be431186d246fa187c031003e04f2185c2ff16de049462d42ff824e04ac59542b58132120ca5442b1a186412c0b48f0c84ff073ca84426f83b644b211ec6b70d7e0c9a11cc351289108dea2983990cc108d6097932709ad08c62a6821b8d924e4a104c6691a2906862148660833f0d7416981510e8505f6166918510e249aa0bcc6ef0dc614820b3c1e10b3905362118666818f02c407d92d8817b03ec05840778d7a1ad41924063844a37fa025c469039a20e2009c2bf2955003e0a08970801b041c17f873a80170d441c04009869a4252003c0592439001622480b6800710749a140019e8200047a482a71e9a0a8c7a382a91eb60a947a280c7000a3cf4a228e6b000e3d4400187470c2e139427486131ead000e0018f49000e3d4400082a51e8a1fd4951400780020a9c7a682a31e8e0aa47ad82a51e8a0c3c2fc4001800202f42348f57091a001c7a88003288a040c27d8a60800f000c2339568800318747a4800301d251147358065000a3cf47a681c900024e249e1936910721d1c06980091e9e001c7a282ff29aa21b42838175017a17ec03b800f07ee28347a884e504fd001e00380051e7a3d340e494451cd6019400180e9000220e43a380091e9e002c01b803d1e86080400180d1019a032ca228e6b00c609142fd8035243a0e4c7a9824b1ea2219c7ac400b800a3cf47a681c9288a39ac032800301d2000441c874700123d3c7a08f4b2932091c0258f4280033d340028f3d00060334031808f0122002c7a38f5300023d0c10190351e9e00243a3935902ea43e47a2400980065114735817d2ad100060488f530012001479e8f4d00063d040008f4505fe10443d29359256a1d1c50687f509ca524a000c003000e3d04a4c8101288a39ac0478f47001a000407480871e96093c7ac840b00fe1d1c3f988350d35001e7a68003000e3d14009814d1e9e55a4031808f1e8e08240488f530006033481a8f43011a3cfc004800105f6001479e80d3288a1234081804b0e8e4d7450684e526de3d444d78f5702b316c42bc404ba88a39ac00180e901a601fc3fa804a829b3d24009808f1e8e000cab4800301d205343a787bd058a09e42fb414da88a05f47354013800a3cf40e4800301d25114735806510721d1c05e801302fa3d3a05ed5690005004e0028f3d039251147358065000603a441c874701a6033406580631bd212340818f4b06160c540098f43007a1fd4532804b9ea2102c286401384022662003c2fb000a3cf47a681c9000603a406994451cd63d04a4c8f49000e004c7a7936f1ea210041888001001647e445f4013807e05f42038a650e8e002c9ac8230800f000c0028f3d1e8208b47a681c901d2018c02584e50de6217411c832d1e7e17ec35f818525f6153c00384fb1275001ea228e6b000652640028f3d01d23d44a3f8401062214f40ac4005843606847a480bd1e8a0a9410d84e5000e1d1c3f99359000a05340bc946900260f8a0a6c21b09ca001c3a387f3000a3d2405e8f45054a5114001935900c63d54081846707be004c11882fb0f0500160038747017a3d1410d84e5288a39ac2008f5502f213fc0028f56800f018c025815f1e9202f47a2821b09ca0bec83682a5288a39ac00184731e825264a8f83f70a0e001c92587a8817b018c025856902bd001623987f30006511473583e5080255a2001c0031ea2067c0028487047a3d5a002c0031ea23d240b38f45033e001479e81c91e9a02f402581c31e7e025403981cb1eae43fc7ad8a2d1eb2522c7a382a52aee05343a787bd10063d2c12a8f428437018c0258160829b086c0a68f5500063d44a228e6b02fa3fca10dc19f00063d4410d8f3d0396537a10dc0030343140c7a8419f829a3d5405e80031ea201cc7a481671e8a0a94a228e6b2aee018c025819f1e8e06847a7803f080e05f453287470122002c9ac8f530462120417d948b046a3d320d0c0031ea20e4c0cf8f47012e05347aa80031ea201cc7a4804b03420fc4a4580e7052a3d3415c88848343511473580651e9255dc0b38f45054a000c7a884811ea6121c7ab94b72775067e0a68f55017a000c7a88f4902ce3d1415294451cd655dc032808f24b24e242fd93c102fa3d3c1c98fc3277a3d6a0bec03f080e55c20a6c0bd00063d440398f4902ce3d1415294451cd655dc032804b08f605349d9802101ce0ae47a3808f02fa4e2492c93c10bf64d149468f4e82fb05340018f5100e611ec02593b30042039c15f8f4d039a07147ab89471e7d05360018f5108f601cca228e6b1e92059c7a295770096086c0d0948b1e8e08dc2fd928d1e9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89c8364a4193be290482f8023002e148c839d25f027d0d562ae8354948300545208333067242344c289550da604ac83989a0a0cf01c40378ef5215e0d541ac921913c5417e29189df00e201b492f8015139223e412d905f042a3cb44aa505f80e601bc1a682f5070a1afc35c8f7f0a3d3a66039806d26aa419c82f83fd1d3142160959072a10301cc037944293bb1b641ae89dca0ef0ff48b3503f80e201b481f4977a99a457c4bb507583de05ac47c460f948200544e580cd00e601bc01180170286293406f901b025607bc3b2860e901b152c406506d93ae19ac8b6504d8af624ea7d2c2cd1f49410e10a8f16879b0d5c1e640bb817601f281fc22104b5183e7f2904709d241321aac07300e201bc307947e827704ec1aa94f70d7e0bd280dc06f00da25c484650138a2e144c06f4e8b8046005c09f8e8b2339182e2e0860aa01f12c4a854eb980e601c42e6868b1d713ff6a7586bb28a127960f589e487df12ec1f74ff9a6420df215cc6610cce0ae4a574cf98cd233aa5e7ccf90cda2f3a7fac66b17893fce5e2866d19c11cbe334866b178d08261048cf68b270dc42c946858d0a4c843974b8f886621325bccb7f16f215c45c74f83a4420132534c09514d1187630e8c5f0756314a632cc651f0631ba7f5cfeb1f7a03d47d74feb81da03bc9024fe79b5e158c6dc4f8f890254040db427b84f63e3a7bdc72706e5230e461812f1d353dae04580911ef514e629c84830741330e3688cc29ecf49941fa4da79b4e4b2a263c4c9098e00d2315cf670c563dac21e90e0893b11ac24e4fd588ae4d927dac4ab0d393ece27081409f4f3e9c0e181c921e53e9e83a81c521153df67be8f049f1b2cac9af92ac8f3b025c3ce487f811a21fa6b4cd2f1ad20ebc6bf4f8398f615c46334f818ac6157c6a44f75a5b24324a284f61a31e1be27adc6c7225d398e2358e629eb3404c00044f79486173427b41b5836a06fc2a792269eaf023c15193889eab023c0458fa69ea70da41894f5188ba030c22c4a7994f236043368c1694f319ac53c4f4f842a4f6a7a6c4851ed909ce13985d524a9084e2ea82128e371b542b1871a9e9719a46bb4eb5a2fe16a26d6d4f91fc5047e0c581891d6a047c01880e307e2143a59bc1db031124b69bd8dac90e73f8c97f8dee908b04ac79e4795966e19a459e477d88264392352c2a70acb224c9b8938c886319a4562434784ce45ba0b6c17326521e443c6879510e61df441593b7108a1bf437f816d02de16942d486a30d4a102c07985650ac214cc1a3834b012210c44964f49a39600d42ea8938855719a461d41fb855607ec1354a6b890a10aa46bc8d714d62dd40928c629e8f00a409e4f45842a5462090c15b0241210609788409e8730e45a8812f1a093d0602f8fb2985f0874111803486170c2c575812f15412d1e6178b47152d30be0928127185d267e0b98125133d3cfe9bd8d8c9e7b4c9c7f14f21896604bc978499f933e4f92577caef2a4e049c0928c6095df2bbc53b812f15513b668078ed9212d3c7e252869e90834dcc4204b479e3e2d1c0958a6c9e3f04bc0928abc9e1f509c1fa4ec7a2261a72156c2af055a468a0bac2a503ee4b140ba4eb7810e091415e89869d3753e41734e9783b24ae273fc4ff259a2352735cd9d1e5e2e4a71dc5892ab2450437592cd0d1624ea709c67d2ab1197e32f85449bd30d749ee4de586ba4c0a661c6d30d9a330a42bc10110ad22fe0e688be82eb0abc0ba4db58dae3f9a20fc41f286d30f61a89084981711ac7874c0986a24c224e8c0e113a12fc623694dc96df10bc3204b2b88ce55f2578c5572289298e199951694c303aca3a4a5b8072533a2b9c6f70ae515a62a59416834f069c2b441878336061a2c8c6eb0b2128b60458f748be719542f94a0d81f654e2501d3252351280616e91fa93e3118c8f749ef8dae45624e8c36b221515ce3668572938b0e4c1ce83f4937311ec3d149af9a7e35442b38d4a93333a5c90b4961836e0cdc22e479b8cc2199c244879a928f2fc4131493f81f24d92175c0f905d509be29e826e91df016c985410b8386042a45fc2b3281d22b60ec948a8c1f1adc307489da89648ca44ac567230d223e199837c910b0d4443ac1eb07091ea634c87a90d3d01e6169807890db1a0c399486782a21cfa431c35127c51cfe1ae82d30e7d217e1ab942c90bb506c34e485b85a6270242cc1b708b1215e23f8012909f154c7c644ed8dae12c427688291d8d21060978192907f0f0c1e48059254920d6338889c8b1f163ca35480381ce1634347946a8ff74a9c2a147f58fa6039c2c790f48fa716348cc47ad8d164d0a1a9c65324e106ce110835305f20a7c0d9821a8f5311fc1a7837d070a040400947a58ca6292a314c4e10c511e8e2dd88808c4f189c5788f608eeb05440b54773859e0b9a3b1c65524811d8612d875f8576091218ac36906291d3e1ae8bd08e871cbc331832786b20c9a39bc2d310c91a862df86a11f02198a38ac14d0d7647da0b6c06700ca05b2383d18f26191b6e77586668d5b0afc39281e106a24ed41c2469389fe50c2348c5c10db61ab2346c4bb0846544c1fa40c78b8e053450f890700ae0a440634685a642164c0f646798dd2161434987268cef221c3eb882d265d197e0c2818b03b614fa321cf2108663c7a315cf6721a118a602e8ee70791) (ReplayFast.packedGroup 6 0x174c78540cd8afe514203cd0b100f20334096c0150cfa5384211841b01be163c13892f31005037e33e8423083653ac10886b5056e4ffa066c12d00f2538406f8315019a0cf433e834f0d3a1a6444084ad01f60e1412a8efc81bb06dc31a40cda9c2037c70986171ab634b46a18ca10da20b4c2ee867d069e1a7434c84ad01f618dc066829b0df20d6413380dd10e10c5633e857f0a9227a418a45e1802a0d442a7867d29c21c3c35786b10fa64ffc3938661264214f40f594db13ca52c49d4869c8bb70d442a785db0e1d037e00a80e501a6038c06f45dd8cda2f7a2edc01512a615fc35986af08ea455a2ecc6c92631169e0b885a68b7f00540578a0711d245dc81481bc8b071b4425882d30b0617642f087848b071b4425886f910e2206c39b85dd25a114b61188c1e862b15fc4c18072825b33ac09680790cd233842a6942d0cd60d3c5e2412d80f204b467542278cd23382096cced0cd23384671812d185619ac7978bc50f8a2d0a096c2311fe9043e25294c880f342c44e98079139e34e203cc9d3139201e44e989db021e089c09689e3111e3c843358b9e825b04b449d8b5e825b0c5409682d105a61b4c259897d0c6e14b437c412d869a12cc2168b5b1aa63d4c0b98ca10da625f431b812c844f01e44e989db021e12942a99477044e35345ed8b571882085c09782cf11861dcc1d387c7252a1e4c7d8422780f2154ca3b810f13a6276c2c18d5b17c2311c113821712a9160e25980790aa651dc4e989db021e278c2f9861705a2176c2df85c11e7a04bc5ae867d02ee1ba42c18679052a4c02447c66b162917ce2a99477164e185c60f85f3111e0d648df851e93c731142938f3c821f274c4e4807913a6043c4efcd5b13af19ac5f0410f8966043c4eb866b173e185c7548bb493af00542ad83510e1e1abc97089d913ae19f446f93ff0e4e19844e8836d0906039c76a92e693b73fd467549d7894a07bc3a294210015274e223807892774cdc56b4447802a53c433e89a10d3a4afc25484a1088e4c8449d8660939f19ac5eb49cb882653b24e4cd4d0cd62f6a296c871103614b443249a1802a538433e86af0d624ffc39388df10021a740f082b728551f1600a83572506539c47686b10d5e19f49ff880104e21a743e28726930b1734980497786a243522f9ca81153229bc2f9812f12ab36b43b9488f82e6010ca2e943a8e870da444745618e6e14b62ee8722825b4f4c37c812d10e2206c4168723260a4e0c2b08fde874300549cc869c868f0adc10883a1291101e6858807881b745bc06d88de80f314b403c8d26862f0b4c1678c97062a30ea03ccd2919c21eb46988d2d096634bc03c8c970dda1b3c2e0867d0cd62f54597872706b215741a382cf062e30ea1a3c84923fa1f642098347068901e636785c100f114b667c86691a9a19f429686e90b9a53b494890308a5b19f47ae867d1ab2356c30b8ca10da60b4c69c84b30a5a354c4f388710fae219434e85bf091a1d0c96b8d428a5b005433e8d3913b21a747da84a326424ffca4086b50aba16cc330915f0016104c293852c83671a7419c81b28f5b19343d6493b8d6a4ffa43ac01510ea3fe247ccb8b0cc11eb67df92910f590e8635b83a10a724662459c3c113fa0fd23f1c0b911ce01541fa47398a9a108ca5385428c8734ec4f58d5a8c1f005426387e3006917ce54c821715a90d563608331802a3baa113d52d1a7504462bf872681bf109c40140db8ba62e2a066c67d27fe0e0434e86b529d62202039c51f0dd62354916893a80df19f45b2406d8a9a108ca28854324fe13240c24027a49206fa012c11102c1008e8f58160802f190c73c4015804a005419d834d002e0be401185171d15005601180250a2a009419f80150046009428b822680470094011833b12ee0094011833b002e0d3417989ed0aba420417c80db019a294c28d813b03e5008e01280271252195c0124017804a0cfc0128017004614544fc4023802a00944f6855d13a601b4011801700e601bc4c289cb0a261b942879081139212bc2609471139e048c26885631032278c4d082d31d72276c36e87390b8217cc4eb406d8046005c10a802500e601bc4fc85150a261b944f6855d0a1e12bc00a88b3139226144aa812b204e53e47694023802e009419886e72026008c28a88f900da272a011c025066227b41aa80de802f005c012851713a627b42af860f004623fe2ac9476804700944f6855d01b6008c0c280150ffe273a307c0172026009200bc023002e183c7f88015116623fc839918291ff16dca3b460f802a183a47cd4b5004901b601283f32012005c011814311fe3a6403689768c1f1394113c60f116501c61c483b280db036c0669462804b290401289df0a221544a3b807100da00548468a4d1396089c4c28333215e096c4f189a1042a1c1a113d26b10de1f2c3688015059a283c0a889c111f241d41ac800a804b2904012801513be0ccc19c898501be293436984b9059a41c400a8333130a1b4c8468339149a283c47c807100da53dc113825f2a0a0ef41e689d71f9a45b2113c0150666261419c904314990096520807100da417c29084b9044e098c12d901b01b6033401281f329ee49a4a464227869a0be481f8227002a41b282fc9df0a420054091807100da098c12d8637042a419c4c2926710e21f047698a4d207e)) (q (ReplayFast.packedGroup 6 0x49b4aaa9302833f0d7416985351a9e0b8411382312a51037603c8d631ab633b406e8b5f033e14b66a7857713ad067e1ae81730a2244f46a340dd96be34ec4eb852d1a9e15241a7870f0d621abc359819f188e0b4c1ae86d914261efc3e4926d0f964edc18293d1045a05c48cb85411a8e157425886910e3a357c33880dc8a5b0b4c36c817309664f443ec87db109220c42e0852d27050c5e0218ca319da0c5c6aa80791ac6356c2ba8c4713ae01e46b1835d062a23b41e68267042a43022bac57511fe34ea2bac2d306ba14d46a7854f0bb114d636c930f0ac612cc4438fc1105a1704744852d9396357a18bc351008601e46ad85550a5a517c18b452d9ac633b49018c4719460d742968be114823cec0b887bf232e1f2c6a3885b15ad14b60f7903902961acc23a8373056e47b218bc0431a7633b49018c471a9e3cf40219203055742b4623419f8cd219ac698853517c105f60e9933903e5010e0be82ab0a5a067c02142278cd60cf49d08b9e833f01e4986887110de21e43eb8837062e15d41ae89d5223a50ec2ae8acf0ce205cc568819f1a7e14441138aae8aeb4c3443c883719d615d4674866b178a15dc6f78ce68aeb1544363866b257e2f1218bd30d10de2d0c4ea8317159e507a18bca6f033e14445aa40438a5a0aac0be87ad0086148c98688710fae53ec13393d102e605c4169886f0f961b4c1ae830513aa447423b90030396157493685a1062e15d42a48541095e1a8439b45759a6a19ac2c181fb0aea1fc43da43178f8234e418b8a130a9251dc622404382fa0aac29687ad261a21c440d87c119d6338c5098c2b0cd62f1455c81270086135c67383b1046233823d6c07916b62d0c1ae89d5223a19c434c88450c6e507c3348b53274215343d648458d3a1294422452d855605f403c8cef1aba14b436386690cd634cc5f185618aae4afa296c07916c235743698d3d0dfa21c433487c1103634cc5098c4927423544168c4b30ac10aae0be8079194a3284155852d00f20b44652452d82fa01e46528ca1055615443638ca10cd64afc5da42ab966a322464c8c1f261a0aac43886690cd61f0464b8bb5273614b260fcb351932322498688710cd219ac3e08c97176a4e6c2a9821b183d2abe0b881730ffe352a422c66916a505f67d0817c85a33284155857705a10aae64f930d10de49b43668c9d0ac653f47c290b4844f16a4246869c82fb148c1a8855528be2abc0be8227108a07bc4ea855d109e480caa1930d10e21f5c1ae86d3055642143838fcd219608545408d4184ce1e9a422cd390da62b5484292031889089e6758d4103de4cc42ae822682fb01e46778d3d15b235041699203189205f4422812b1a92354417291970f7e05c476d4aaf80f22abc6444d4186b21f52557cca50d9a2abc9018c1e985f26bc2b185711a81089e427822697bb15744274aaf993242145574bdbaa56221a567c35d24da4edc981855d2876274e0b887fe9097154495f47d583de002a3d6c35d0d9a4fac334888310e221bc2ae87d70f964f44a7d817104ce150425787370b821eb47e6884b21451eb638a8c3a8a6b154c10d43179df235320d9c3c9072a4a9206ec0dd268505b69ff836b06da19f497989d280f342c403c40db8dc219f49ff8f8903c2043c33e94e127fe036c15b83a080f305b46ad89d702da356c03c834f1eb654a20b6c07902da19ac33481b3062e0cf406f8bda862f15dc1a78f5b1a5106ce0b6866b0cd201e47d08da703660cf45e285570c2e05cca3b8bb5173e043c5ee911b185e2f620d9c52502da19ac33480791f42369c1a78a63122e3d6c3d68ce11a56325c0d986390d9e05cc18b8c3b0faa0d6488d86870a6a2b3a6d3cb15088e2d4a697d1c913d651aa67cc67d0d8e1bac25c85350e4e522406d41b38cfa06ca617c5351a4e0d643ea416d80f23e845ad8ceb19f231146178d5315aa04946d3816d1b5a353267ccc2f1aa601e41a68cf927c63d6c47f8d4d1a5a499c5ad817310e221e43c788370b5210fc0ca4c2f80f21b1c2a885110e1e51dc1a88c2e8f5b19a43d68d2e9c7719ac5404dad8a9638ea6d3cc2f19d5349e31b897c868f4ffc393834701b533e61a68f53194130be6ad8b5b1a862b5462286d113552f5e0e8816496bb2d745eacbd5086610bc7db4bd5a45210f47dd4017802e3cc4217843d1cf92d767de923b086e48aa5abc36901062552013c02703792c9e1a88742948333b452093b894d34beca584a5986d6079a529c4b90a41293644683289483311c10b8be08c3f076484442f78c3e0bda342c5910d09005600a8f668f3b00543ce4a07802a29a2263c015098d27f600a8da693f300547a448ef802a23ba4f6c015185d1e6e00a879a90af005442b48ad802a22b23fac0150fe91ea600a87a88db7005436d42b5802a0ad21e8c01507a10b6600a82d884db00541364685802a1a124f5c01526d9001e00a800693d3005481a4013802a004a4f1c01514b1274e00a8f62939f005487a49cd802a50a24e4c01529c9255600a9320927700549a84937802a4e3a474c015205107b600a81ec9187005490e488f802a2732253c015094d223600a91ca83cf00540f34803802a22323e9c015126d1dce00a948a8cf300549bc4635802a4e622f9c015269d163e00a90fe81cf00540734035802a00d220dc01524c90c56a948d5a8423) (q (ReplayFast.packedGroup 6 0xb562b18d2884833df485d42219b220eac6bd420b875a0ebc6b24137826e0ce409d834d0416103c1c286f305aa144476e82f3006213141948f7f0496090c905420b869a0ce409b838503d21b2477b834d026e0ce41c281f103d2228409d868506fa3c541b94137826e476c09d41378a4604dc2ab9476826f04ec8ed834d06720df41c281d3027607cc06585230416002419682d5127204dc198420b8276148c25c834d06720e14617837d03a61b241b986eb0442082c120875e844304ec19c834d06fa3a64291838503a630bc1b9914104b6088467c493395a22b642b18ad2921f243c499497b8b1e1a72487ca2712c90be6739890f07fa25ec17c43d19d0e0f4401a4a3394863f0ca294a2782d20be219dca271466417217cd00507fa401a17ac03107910b5eaab82f8836b06d41c0413b82760b5c7838f0d0676195c17a4fcb8ab2156c1e1413b85ae3c1c19d813b1e1b480c28d4f0785ae480c2904eb192aa0e0216bc2d7069a3d6c8af8917257a220434f86570a41223644694cc85eb0d341f986b909c20bd2757cf071dc901ee03d90b892673abc78689331d613f0661783829a6319b46984fbf902e29940758fbc9f773eec2ff860124713eee8d885fd23753c1e8d88401236910962128660947b198c332809906610b5e1a68a3d05ae457c19c82f9a74e0be216bc34d147a0b5c207833904ca19347834a3d869a28f41299557070928f67dd851f067628f49208e9a9def4a3c77b4fbb8cae147a7d8c2a500f52236a78888c9ee3464c20091949aaf101c7de407b81e20b24a0c807a959b48048ff83fd1df52a06540866d1599186630c8620985f034407081f2935f30bc4d78f811aad3dae01d803900013c3620383fd21b53c1e3b0837c848f091c83e489d913a3c1ca888f0c9e6307dc798953c9e0f4d4c1fc8f069ecf03949d8416783c2059c072837285e70bcc17a805b252d3d8e03c8c4885a3206c16841ff842a07fa7a9c0f300f93d2635b872a9e8b0a9c83445f9871217e22d3c54d0b4d34f603c8d3c9e770a5c14f808724b927961a789e4893b03d424e441f8a9a107a6aec0791ab92bc60468f6a897b12f45784f31854a4b12006c06900191cee034873a9dbb0b5476e4f2189165072731c2a91cc517e620085f89e171b4c507468d8a9a1a32324c6491e8a3c5a559cab3024a2cf277cc0ad053d090619c834d06fa457c0e9864d04813bd61d783ad19e11f3e3e7834a89e3054427889c09dd707bc2aa924f022652c276dc2d306953b5623e847f1ef532fe36886d3197d3b4e1528bee99ab1b4c3678cd49d730d3c6714ea99ce6180473acffb1cea43aa74dc26504c6043415e86989d333a5c0ec814705e90bde06880cf03d60dcc00542d785ae0bda42bc69928f61a7c42b83849d1719ac5884e89a22624da671cce3052d3a160978fee9ad30eac6b44e7d9b4e4822021c6f7008536b60b9834a9b4f03ec14d4cdd8aae33726bfc0fb1e6935c625c854b0a7e15144eb858b2571359e658866d17851a0e64c8c0e84831a64120868306e51c6636687189abf3c5c5cf4d4d8da60b347b84ce7873e010a120c0d1048245922f6c6c50bda339a6a5c58501cd2cbe056845c8d130dbc3448b2e8bb3155496f45bf8452087c01a45ada7e243ec2d6439f873e16fc2ec4d35973e21263368c3a8b7f2d942df82bf109130ae36285c7238d1ea631b917c8bb30e7c61580210c6e0ccc5b287a909ce1a7c904847f110203fc2ec838504c6171c8be891f09c60c6418f89d71ed92d4e58a866d16a534b6590866d16d12d8669e8f2f16c1339e26c86c099c73cd414d4ca586b218cc88e4c2b8dee0e7c31b8523077a45f24fed4cd004218dc446c6990d3e215c77944a9911a27f2250c4a90942039a1b8c6ed06e2161c39545dd8bba34b260acc2b1829306660c866d1b05327e5b3866d163d32765fd866d1acd32663368d7a991319b46b84a0194023d42615c66d1afd174631b869e873f0e7c2e8836510930d9c01086370f6b1a7c34c847f109102d600d80b48ba30e7c2dfc0210c6e0ccc34c869f070611fc08081e901ce0af48b2439f804218dc7ae839f0b7e457c42b869e8b7f1bdc3da8f5d073e1484010863706661ea41b383650a461a7c25c86c70de6008431b847f01ce03fc7af82631f9616fc18e801f0ba23a121cfcf5d0dee18dc199837d1de60e0c34f8351020207cc0ea81d11dea08f42fb839f233e14822f9c5f32071307e31e8dc08b3f167c05a94b086ff07941bf4bc591020e0a5a1c80d28b21ffa59ac4bb0a962abe32f81130a8929be8ba92cd2abd290606780d30b352806067912093af1b1c25d86c09397013c1fa4997932e221a424c4ab01cd211625180e6907f129441f94ee8fe31b342b190b48fb312ac34f47b58c6e1bc4121890c8f5b0b3c10a93e08d43078407346918226062a33bc1f10bb30ccc1c1457d8afa109c29f45bf8d8e41447e54583854e012a2baca01242914d61b380e6896312c40978e9b09a114b62b38a2889d7223436043d189860f4218bc1f107090c561669064846319c491e419f8ab616fa06ec0790086358c6ad8ca319da0c5c5af80dd1aaa067c296822786ba4c3c2b181730ced067e02180791ac6356c6518ced062e2d7c06e8d551a76067c623835d05a614d46a780791ac60d7469d84eb1a8e130450983150f7e) (ReplayFast.packedGroup 6 0xaec7bb94e30d76096c7ef9289003624aa030c0611d8e018414581e907021c3434e813718da139c02183d70a22062c0b185af03c5058e8f2887702c5062e348818b10ef00bc00d87e9a84e3c1a206c6690cd627dc5e38f01162d0f5e54186f910e2206c5f289650a0240647f1922480c30184145813709ce1a742468c1918da1be4437926d10e21f047398a8314060884284904305f3158c64c4061a0de0182160c1371d2509d65838b93190222ac66c406187061a641278fb52aa21a7425180e705820964145818905f214440b294c11f4e53fc63686f910ee1fa443887d70f82099c15084e70086181c2a8813718322a0c13a806102460f5c5e78eff29f630921ebd0070cd63c94a7d8b9c80c31a742468ec9116a0b243db8061074e486c2068af107ae20e4696911f08da1f7a030c0611e0d0be62f1828b03121a7434c828b09ce16ec8018137028231b41c182590df221c440d82f888832efc58f42f991420be2145c13709ce11041458ec7097631b42c08fdf02e21be4438886f0fae1e5660c8a8313ee2f3c5678795135630924fbc6690cd62eda145cec7026e050406780b718da1bdc2a481e907061a6428f8e7f049e096437c887110362a0c280828b20563b22220c4e70882152c36389f70e1e131e636869d091a131c37c855d10de49b4501cc6d0dee306485a8a0317d62cea4fbc6c71eee1a742d784c78ffe27dc5a14441a01e11040f983810e1a41b2220c69d0b76403caa8869d0946039c15084e707861a6409b8141016e0e0c12782590582018413a84c70b5e31b47ef922d0df221c440d828b82822f945418ec9116a0b243dc87550a02000426b828b008a1104051506f8b761a72836c69d239212b479387faa01f1bdc7da85229e6f06fc08992269d633cdc3934bad929e07bc1a8874509563ac25d2cba9174a446c5d3457d97362e745d68ba517460b4c2e0900e8677253c2aa857d0675419e9f58879106e417c2bb9067171237bc5c05067a7d621c43eb87c120ce4f949d281252801419e68a8ebf1a214196a668ef3257a03e43e94a7194e22aec9cd8adaa0bf0b844ae8ebb169a3cbc681505d9de60adca668ef303d219e41ac84a31ed33da4939484b8d8e212a826cc4f1f0b53f47c287f09a7b1e9c13393eb10e21f5c3348c2129f630b2473c67129e9181e47386070c36543c05b880d09e90ec61d883ad1a792fee76f83fd23252efe9f588710f822f943368b6718a6284c6554b1f97f62eac58f8a13177d410e58f88ab177d08865d5866d18a5082e10582208a87025404c854292cb1be4438881b12c940c6284866b229d3ba61a891009b1f05a48474a238ce2288a682cd0518c6363c7748b7486171bcc2a48e7f20610bfe26b872305fe0c2c539503f86663bca05ac0b514d1167e0f7855506a2167a27ac5510b7a14448ad43eb89ea16f21e8c3d1006a1afc1f5850e8b3b1674867848b0d39077e8cd81df064540d67af92089dd716244c14a6983de15547758a68a063152482650298a9e4a0280dcd0f0e463402756c12f138f271c75686f89d63128c7584d6d86b240e2678cd6d29f633c2809c1f104d94046a448382a01332a46278f0b15bd3c1690f922308023c125f9c47f1ea12ede5db8bf327a22f1a803c6690cd62eda75fc5631d7d3f7e2a48540991315c45fecc89180926660e5899897eb261ca29827701ca3db23aec0b9016e006c7ef41fb8eba4e5c0fd472588fe11f439643a18e4a0e8239bcbfb17ee2ff45fa873699c7034415b8ce30536115434e4c898cd63222801c6070d393ffe45387fe9ffb0db40c24ffb894e4a92786cf0d04bd190e6b286429ff3368c98d8d9a9feb12143934f0f89723c3a7f8c01d04893f7e06781849e93198c33285d308553b267ff8ec902d2421a1fbc03d07ed23e67ac90108e3f1c7c47c437186e207b274cc26d0cc50be61e18be5067a0be44b283ab075e2d9a60cc5cf183135ae1988d6b0069068651e80970662068401a4985868e1482347ce990d1d1ba6374868b268606dc4c243478cfa1bac70983468e7319f41a340cd8afe033439c8f488e6f170439b4fcd84aa25f27e4c66b17813dfe3358b0697d719a43358bea9efb099c0b8871492cb25945f2866b0cd21c8c5f4496597ca1c8c284c5091ae918ae4b2906f080e41da23ac55d0ce23ff219dc47501cd005e19d801702d218aa3cfca430f3e1982738c1b72685189e31381691ce13a66017865e9b5336a4586815119bd35a6a5294c10d2d228652188a100663a623ecc7d9294132766b28c9d0c7a35a278ac86b04c93c36a36869e9403433c5004f0788360fd2765c6691609289e7658a2722913b762e98d6b88960bca6b0cd611ac618e46ae4c9d8c7a18fc6cc4be5993a19a43358be48bbb227419ec33d0bb935966b28d6b1b353a662e9868e932b1b247bb48dd932a2372739c66b0b9e19a458b8bc7176e2fac1138be89ad70eac1d78d809acb0eb41d78d6a9a5319ac548441b8d76558c20d4cf9a3e2484413e8fc8944f0ff48a548ff8a36148c372931291430fc47e18a4301ca2342317c64d23b21734a76867b0c5d1a3e8ea86608853230c8ea8236884b00c42a584290cbd0d36aa28b0486731a3c21243298396445a179c4210ccd0b5e8498540827719b46c241378672457c09b834d05ad04de09b92030276476c09b88ff0a45)))) (q (q (ReplayFast.packedGroup 6 0x5c49e88a7e90eb1b345d989ab14f9133e9f5886f24da21c440d8b9b17522e7c7c28ba710ea12bc25d84cf174521d69f588710fae47dc0b893d117391f3e0a3831527d621bc93688710fae2c745908b11161e17047f08f85095e2c6c8fb817127a22c4a3cac4bb0be753aca28867123850c560a38fad094a1a7433884c717ba0e42188c56716ed051e09b8146853753c434e8ef3299a19fc0f88012828f051c3348311028e0a6c369831500c10a6e0a3866900c2556c10a8cad0d9e0a6c9d7431180c218e410a8f172ab632b214dc2cf1915051e33481470c720c420a3c669028e308436986fb10e21f5c3358ba105364764a76867b04ce3c9c34e8c2d05a622046b68344853719a40a38061042a308436986fb10e219ac5d0834f108e21bc93687d712b631542e085e90f2a3164a648d7f053630b4133827105a60d141ac85f329011e566288c3b075e3e146258577189d051e3348061042a0c4431c8f330b82051c4258c4b10e2211c2f483af18751dce02d902502791a4683f88248c3b1934446460faab62e5a2b9c12503250ba603c8d32858304bc17485e71e4509d609288f28443038415b8e9880c3556c030861704e90186273806104ea0b042b982208a87150c63b422199aa349c09b82210df221c43e08eff026e257436386f713090b06160827500c215ce3d38efd0cfa532413880fb222634ba17cc58d084e51aa160c275026e139c30b82f8851b1f043358b1d151622ac5de4275826e139c1608275073e0a34640856f9726336436982cd0d0e2c1a2a1caff171222ac666428d8d9a09d41cf863700c2139c16081370d3e15bc24681b10df909d627382c104ea0a345c984e7026e320460c834f2ab60a5c2bb8d1f1b82099c6d882cf13ce05cc3e7428d84ea0b0403084e70a8635ec14684e70aee3afc6ba428d8a86139c1608bed16ce04dc62993eb10e22a0c3c78125051a06622a1c54327d621bc93687a704ce09d42bb8efd09ce0184160813720ca0ccc2b78f8520ce31c22b7caff171231dc7858ccc8a87018427382c127d619b443c8c0f106e28ec5ef4441826e556c64242c1858218e43348311073e556c5728b691e1632b2188c1372ab63152160c2c106221104334806116da0d3c5748f0b19623bf414b84f186664192220c31109ce3062188d3eb10de49b416082750cd619a418885771dfa1e9c09b806120ca0ccc2208f8520122d8a220c6cd06ea2b844d58cf68623139c3668440858309d409b80611d2604dc9f5886f0cd2051c9368c510aee413213ac5e300c3139c030840f09e209d4288850906220884160857315062f3c4d58c9e8a130ccc1b489830b620e0a188c31109ce018413a8511058213c42b9866b088319a45418df9162d0b0632694be84eb01842788333073e103c273814104ea25741e190450582187213ac6f704ea147a188c06109e2103c0a3427580c213c41cf840f08820184188827489e30ccca7887a7069e3bcca66831706ce1f4c13684a30d39110627382c18a02271c5f2427580c20ccc1cf840f1d26051c77e905d0f4d051e3358669174101ce94c80bf009e2032030c4e7028e018433d946f00c301cc27380610f4e0d3c77e8f3b04ea19f4a78869d1f6a128c4aa872d0b6640e213ac4410ce231b41a786f904ea0d64278427590e21f5c3e08267026e49cc13a82c12196245c46b92f9192913c6a789039098f07a48094441869e1a744c585b50b760e049fb94e280c3018433e8061088216bc34e44418e5a3ed434e84a316ad109662f92f9196d01ce2738073028f18dc010897d0d3e1a6425584a30ce219ec34080e703d2062c88e8d6d028d062e37b8d610c7e307a0a3c6f701ba18fc31e8c1480e7556c0a385770a921bdc0c5857f00e5051e0a3867b28de051e27386f700c219f42bf85490e5a15bc758836d030a051ca13880d0a3d0d5e25d8424833f0d5c0cf43398ba60ce2179c5d305e5103634a8b2c87af1b7c27843b1869e21d2006c047001905b6a70816c867b150c307428b8dae22520f1c18f168d062e63686f910e21f0403087a7010e3bf4026834f04f204dc27385771eee05041e1818b04ea235c6e48dfb1bfa37dc01f83b1226e3b4a0c5c061069e3ddc2738577078604dc0a080430316417c4ae8c5f18a60eac6fe418b80c231b437c88710fae1f043d38267026e19a469e8a71203233c4653416397862c945d88a0f15250186030867109ce062c0f18c1902c60e420f1c06109ce31b437c88710fae1f044378671026e078c17c8275072215744e9879483170184273828b0ce204dc63686f910e2206c3e082f904ea062c1c885090ae214445fe42f9950619a4803866b17423c2c58b428b89ce04dc030867118da1be4438881b0fae1f044378c1903160e4425d855d1fbe05c43ca416385f20cf42848563181d01860b1806106b204dc273828b18da1be443887c118322a0c44182f9067a410c110433d97d619a42b18be885f319ac17c85088517058c27381e30d8e152c3878ec7098d078e63686f910e2206c3e0813703170cf45f285010316135a0b1c16300c20d6463684e70df221c43eb81e30a2230642068883191214220f1c13718da0f5c021418b98322f941d7844082c7018437b816303c207648cb87ff0a3d058e030854906b2139c60c88dd0d3a3ed444184a30ee6157407391ed0cc6) (ReplayFast.packedGroup 6 0xee432987d909cd077e376836903be260a1dcc3330772098c329802487730094329831f047e0ccc1dc87b486e31c3442b431f8ec61482124c8512995053635b8574804b00941b889ca804b274c4e58f8b14060c7c1248333299a0d9c1b2838524be1c344bd80851f6a03fc2de869f0a3e456c12b84bb004a05343a58a3f1e410536199925f27de05340308a78804b12ec918832102c200948fb85cf0fd10c7e124836706ca0ccca66838524be096c38693d912f612ac2de81030a3e456c3038419112d0926199836706ca0c7c1288249070a1c347af897a863f147c2a88333299a0c7c18c836706ca0d6492f897b09ea3ed425589d70ce2040c32c8607166a13145078875223a3dfa43ac33310ea2c12507ca91223a2a4a501c9d306ee272c2db954f0e1d27fe017801b045527de8d88473236d274e4e583330ced272e7c5852093934a6405f89ca938f191c1f949978b2e1c9a188c56306212196379886482430b74090497b81ce128c4bd85bc89eb12ac27a4985887a0662262c3710aa21312378c6450de1259632985cb09ce30ac90989e922f917262a684230cbd130e37986c509ce25941d184c30b920ae24b2cc2b0b7d2586a518e988cb7196c32e920692b7501ca29494b8b8e53aa275c22b104a41021e0c4a108c10eee37386c3078213641dd84ea921b4ba40cc48f79b3e04bc5ca48ed97fe04bc59146f18de247642fb890c916b00047ac828720590dfe1bf8351070a0df40f583650e6d22560498019012e00ac176894b045623e243bcb23024a2a4243ad25f0a22154436383b91f160dc42eb867706ca123c39b84ab09ea0d5c4068875098a34a243ac607078e014c0814677877219dc1c1826d20dd219616e92e2883b034c20e8bf311a108f60ae81d5047a51fa3e7c0cf1ea11dbe18784bc8e6f039c1368f2711a1087616d821c8e2b0214053810285af48c416b44c5a4be212c252869d098e0e0c42784c50b1e12ec21191f7155e337491880f712e113161c1860d06ca129c2de84f509890dfe1a8836706fd084e16d823b040e531410945758d761afc2ba46e9875e312a210c9971b69090e378824308411ab602b80bc88bf1b541ec856725d909ce0db896108bd087610e827286e31ccc1b4867706e1179e02d822a8a5f15c429744c5a6fe3d42210c64d121904862628120877307a430642f38aae0bcc1dc84210522117a0f0c67d29924ffc39381e10941173e01782db047648522bec04b0ea5158613888ec899f08ac101876e867b4ff452d4043826e010a118c54f21a60cf20bbc4c10be5010e0218230815f02bc77e855b06a205dc92243a186a23d6a118c14706a208c41d086c724f511d615a8ff4865311d4194907888eb070c0e390c4888f3bcc12a869f13921a620bbc1eb03ca02bc77e88ed04e2039c20e91771f2224dc0bb90228743178c0a3823103de213c252869d0d5a1f5205ac59f016a4bea118c1471f4208c217fcfcd181108c637b8523028e08c43ea836d06d6253c1d08bac846308c4363925b028d08c60a383510462539c37b85e32ab60d442aa81ef0faa052c35986af0d62200417f8c090152491217fc5550442039c8e8861f03c23b9c1f8850f0a3d08c60a386f70b9e148c3ea823106a2471435887d50cc63ed49c0859e85a307b4aa94293869e0dd2146d27308ea220a0b1cf9d0c0a3f42056cfad094a154c211837525b2117402c80ad05261a7438a86db030609b20a3c147008718fc2eb8042828f04dc14686c702c615840a3428d82c60bfc0a38447028e0d3ca788375051a133c36982d0899f2d047568cba85a30a3437d8871099e3ab416844cf8fae1f048de8d05042a3502168cb5116ea2d041688b8686eb153421192f70d661ac429f937529d6076c340826d09422cba17fc163069e051c146844713fe30a463186fb10e230e43eb82d305a231d497b86b30d6247dc0a6817104ce0d2a0b6c44729e2129434e84c70d0240e49e6884e82c70bfc1ba84cf028e020c0b1816d0cfa1adc35a86cb25e6198420e895529021574335869d091a11140fe8123216a4c8c5e64163851a179c369866b02c5133e0a3810f05fe0dd41468511099e19ac5e9827515250dd60a383750afa04b40b686eb0cd62c3c5ce8ba702e62e922bec28d0f9d0dd60a3828d021e1f3a17fc28d06ea15f4041828d028e175c17f86d310ea19ac432867d25e61a143748ead0df22f2439b887090eb0a340a3812d0cd621967978c0085ff19ac17f45e78cd62f0a2bec28d0106051c2f386d30f9e19f497986850dd219ac2be47cf8cd62ec22f3c66b17350dd674583750da619ac37d8b1316322c6c168887086eb0dd40a344cf964a2ccc5a88cc3042e3d821bac66b025a2c9218ad4fd144623da146c1372ab60a3217fcb111d5a2ee2146c28d062a0bfc0a3834f099e3d6c18a93eb10de49b4438881b0fae1f041ba93ad042a179c3d3826729f6406c7c28cff14262d221bad3eb10de49b43e78f8506ea3ab465a47cf99663cbc59c42ff828e0d3c2678f5b27d621bc93682ff18ba3e1462d42ff828e0d3c7ad84cf27d621bc936887110360bfc7c285dfa266310a17fcc41075e0bfa267d2f70d661ac42f9428d8cd60c540a393eb10e21f0436687cf099e21d49d682cd1156177c43284af10ee4fac437926d10e20a347c28a8890ef4fac43887d723ee)) (q (ReplayFast.packedGroup 6 0x367c584819306a218d46de90c7204e43c46d984af074e44043628dbf1eea133231ac63503251b7619994cc8d43048c00495211b3e19de7d081938cee36140c982358cda306a0c9cd21026e320c33b8d85172a2c2409293e50f8e1e4c41b819302e205cc6d985771b3e449c6d291971b7a16a44c282348cef04dc6908c830cee0d3c3508db31eb6367c47b8f3c8d4319dc52f82928cef08e4a4f465b972a196c1d383bd046a367a32dcb95143e031c10a8db327b605cc25a87bf1c1620ac133877d0a65130e3298f1f09861482323c137190518e63358dbe8c6b0ccc92f46318bde0f0a307c6dd0daa337a305c5670fca36d22dfc53d1715168e23e86a08ad72a94277c6691535110626c83c888731b3c3058f328853128403043eb8cd629ea18bc627061722d447c42ed803a52ea14dc39f008508e61a98763005a259429040d5872645f2016c137005a0c7c06a836706ca0ccc14d896504710a6e1a7829b062e211211cc1370666497c016831f0a22050406a83672ab60c2c0c481210de614541b28737062e12ac0f8870b0e1a1a7c1f582130472095c44b8102847304dc11c871500c20f0c3219148847305041988d6b085201843218aef208900b609b802b003200a4016894f124604f4a78822b1f163eb4ab183c700c21aec93c88bd1129035611c8333026e0c7c04b8029013203540b092570ccd08e61998677026e00ac1998ef31246006411580290a2a08e428888bd027a234c80a806105d90eee4768bae864f3a7c7fd8a4086031b8c4e342478b8a191c371824684871f0440d83ba8453206c3e082c0817b0c0405e832700de350a05ec3271a8635242b58b5508822d9427386531fae172c10a80bd19363ce43df926d276e19c4121843919ca0d749e8871d02e205cc2ae8d3f0b8e1ffc20640bd864e350c7eb856b0882139c11480bd0ca6172c5b28bd906663e2c32d8d47073e13ba2b5c32725de350a220c32706a6350a1ddc2e50d56409a193cce5059e090c2eb80791a9210e46a283bb1a8e037431c86fb22e219ac438821517b20ccc3eb834f06fa0c9c3d343bb8cd62f641b1c33f0cae2232180c137187d090e33d824300c7018c317424385b2090c06e42d98b9a39c475142c998924f6c67742af8ca601ea10fca7b0cda2a6a100cf6b00f9060e3a78bc082f30584447815e80f71a7c04c84790b8e45f49e382d91eda0e5403d84ab026a1dec3ff89eb030616fa03dd17d278e017c1ca84791eda0b642e380990d8a04d425d87ff023a01ec100821f02f23ada10fc6c50776087a03dc6c50b8e45f49e384791eda04d425d82d90ffe047402f8395013201ec373821f911e148203dd17d072a11e436285c7278e3db409a84bb05b21ffc08e92bb0e8212b407f85cf00de01ec37a8703128d01ee9e3821f00de1b142e3917d278e11e47b6813509760b643ff811d0dca4bbc377839525761b2c0b884ad01fe03ec07488810b9e08544f48113022e53fc03d81370f4a528c5b28671055e3b2476c82c906020d8c9dc8441245e320c6138bdb2959110688e863d08810d8e1b1911d0c7a348a180cd3527723fca164c137054e0b243db856b060225ec69a8f170cda2ed22b5c363245e0d74657866d17810d8e67d8c93169e2f443bf8c3686034b040e6863d088620e41b1856b0602345a1b1c60f06c63c2c22043018ad60d7466742af95020abc1808ab7155a2ad43838a9486030c042d1863d0df221c443787c11e722a5c5678aaa8b472b1c1ae8b0a86032c341ae8ac8855f283c67c82af15524ee456442af8c7a4474585407ba4e20c0403d8ec91db20a9c16487bb27823b5c7b5807f080645a203dca8100f6475c7778403239901ee76b82af1ed63b0403d4301a0b23c6c8e0920f1f8e43340b480411f6104763608207023a27a216cd17d278e017c36284791eda02641ca85c7111601bc31a90cf111e220433792ef141a04d429e85390aba13f48f484fb09c21b0416c82cb133a292c3188215091a1a6433889d729b239d418081a513a631ec78b8cd2860348bc18085a31a320d746684301907a20ec3e0926d05c61c5c1808c2693af54fca9789d398da42d24cec5c71d6e1e9431746358ef618d24bdcd33192e0d74670488b88f245f47b6858122251c6e152903c8d0706fc0dd8113282513b6936871a872f2fac341414f8ca20e5c36190ef0a361c0c34f850f2226053a101c2030ef609da210c203026e08aa096c97b09da3344445812d19be108c4ce8cd71296439432d89d3005e10842e4499d9f9225ee4ce829291172674149888a89db108ca768cdb015a13b4445c9d71781108625d84c1197233042b38db50842222c1d3883728364b62276c9bb1982033466f84230a9a129405694ef254a3d445e08059202e16f47da855d194619c41ec84ed19724b6c4bd49d78cd64bbc66b48878ac605cc38b88870fae20b4996834a93a719c44a549cb842e04dc613497b8cd6335a47dc7e922ba0caa02bc057114644046bf431590e221bc416926d062921d630a94a490a303b47ab47e988ca10bc43047b58fd60caa303d35d0fe613a423988fb0f150bd600d82f48b9f034489c457586c20f6c069957a89eb3ee473b83fd1f6d131675e91150802444220ccfb91cee10047de430f80ca01ac784404fa58e013c1878a4c87730724532436997f6464218fc025063e) (q (ReplayFast.packedGroup 6 0x34c33c8f97011603f47728039234e18e48da8023236e11a407b8a5b1f7e1d2415482a30eaa46ec8d182770cba09e45c791b280ff033c06880d30cf23e5c04580fd1dca00e48d38639236a008c8db846901ee45e452d8fbf050e1d2415482a30eaa46ec8d18b8f0cba46ca02dc52500fe027c88186731f2e0644894901d01fa051402d825a828b09ac292807f013e440c3398f970322407408a80230ffe051204fc07f031e09ac06792b880ff18e48da8023236e09ac07b80e90ce63e5c045912901fa3b948d38065007201fc0bc91b1041e0a3c85083f72966440c190833d013e46b42c1875287ef191c3c3433da34e03f4772826b01ee3a5c190819b10aa05a480e428f8232140c466420f804605e48d891b704d6071c0e581cd220642848d6831b266501fe3398f97004601fa103c2072365008e0119128827f0e548d94023827e09ac35e86b9019e38c407e8ee5051e46bc1078023214205a42d8901d09c2146a107c28f235e032c06980d1234e033c33c8f9701fa3b9413586b90d7e03dc31c91b51c6229843a387ab067a10b421991b3072a16fc881832110aa064480e811500ba00d4477820f22f24e7c8d1433d81ee29843a4875504d603444d2889304f20cf2147c0cf01a2034c33c8f9701fa3b948d3826b051e0ee613c8287067b09f48bc91a3040a09da147c639236a10f4147432184d61ae435f80d11c6209e413e8320827f19dc272813f235e18e48da8ee509f646c401f85f8827f18e48da813f08ce1e5c8d84321a95e468a09fc4e504d618e48da832109f613fc8d890a1027e19dc77289b722524ad4085910303d63a5a09fc67704d63b948948169203a045402e84e103d604fa0a2c18f026e0512190d1ad2252469c15386731f2e03f47728039011603dc07484ff07724282135c6770ce63e5c31c91b5067a46c42338ee5064219cc7728f9701ee191c216826b0ce63e5c31c91b5086646cc21e91af072a16fc881853901a60cf48d89129234e119c03583f7299224521fbce3109fa13fc36090a10cb2070c4c891ba867b09ac31c8e3101a60cf427d8a4f0c42188c34d433d89f61864527426b8c7246d406980cf01a246dc234912901fa19e47728f9704d60c8607b8639236a03a4a478a5a84d711ac0bc91b1019e03440698639236a44a433c8f971c6210cc21e91b3235e13dc9b74179819e03440698639236e44a433c8f9701fa3b9401c91a701ee09ac8d9832102f246ec1548bef236a10f48d791a704f20a1c13e91792346017c347432184d646cc06780d101a618e48da91290cf23e5c04580fd1dca01948d3846901ee0c8413e91a30cba46ec1548e6310d215b433a88148643033c06880d3225219e47cb80fd1dca0a3e07b833d109909ae31c91b52252033c06880d30cf23e5c07e8ee508d20e3431c91b5086603dc20b8647100d081e07e8ee50072081c31c91b508d203dc4fa8179a34e03f4772808b00d618e48da846901ee03a406980cf019638c4216843d0cba19648d791a3072a3db4151826b0f5e4e54a0693c1280628741fb81c72142017c881811702f109ae13e82a300d609ac9cf81f522f227a43238851038e072c88181172141081e8dd91a7011601ac31c91b508d203dc07480d3019e38c4154849d10262044407912927821d5441c804b10fe03f41fb81cb235a440c772828f214200e48d981170eda10b421e815f246246bc1909501040e27a2347c73108410fde77283f722f1191e9e08a5a88d71c5403fc639236a46dc23480f701d244a407e8ee5234e00e484f807e851f3b9401c8639236a11a4a9880f78c7246d407b91b908161bd207bc68f0c7246d4069846b018218548d7828f148603dc8d98bd5234e3e5c32387530fd62dba235c68f01a61b9c38191af0b324dbc2fd85032142469c23587159f2e19ce07c912888d718e48da91bb055246dc23580e9011628743d986728e0718e48da84070deb19dc77246e78c7246d434780d30f2e13ec8d78295080e007c77286a1a53644a2347c6391d5e19de07e91288c8f224c12b91788c73040489444cd89fe4282147cee5236a3abc2038599235d08d6702870e832708542734181830213248fb413b8ca645f2066cd21019a0d4c323813b1b66033411a92691b3e064c66d9125161108d65ca82351b3e04ec6d99337161108d60668dbf069e3d6ca91413b819a36fc52f82932a45033660d86390cee026c09d82351b0a34842ab80cd1b7a13345ca819319b60ef42308f5b018e45f450f8db30d2a089c4c38dc513a20a3a33bc137190613345ca819319b62c24173c125121a22aa09dc6471b3e064c66d813b1b4a3e94584413ba93a36fc26688f71b3e306c09d84cd019a36f40c98cdb14be13546e286d90cb636cc17385631d4a2224209895a8cb7171c2a6842309821a3a26ac6850cfa4bca066cc1b0c72306c690813b099a03346d281370cb6320a173c4b3059a1f0c40e902105ce3aac26a40cd819a36cc09b8c83099a2e540c98cdb1612049445587c7103e14447f18d9e819b04dc64184cd172a306c0c98cdb019a465c4dd81711b0a1dfc58440cd9a4204dc64184cd1836064c66d8da516122e5445587bf0f8e1f2c40f885b123a0d746cf8dc5097603348fa8d8502e21dfa31ac6c50bb1133660d813b0ab6306c94086388327191c3508d2127ca1f1c41b881f0cee) (ReplayFast.packedGroup 6 0x4761ca84812576290c0db80231c6206a49488f8f0a4a173408e821b236a12b46ff85110785086e272803f203a00e401184690a0642844cc8495034e44a47cb819d26c906a60db84e50902111422691b51f2e03bc23481a70a0642820d3c08b007e407401c8023020e072c3fb82a1140e44a20aacee52a3606dc272803f203a00ec01c910302aa10b4222844d236a0c0c7cb80ef214206440d480a082ab290c2e692910ffe0f0c3228902822b00fc80e910303223b9401c91af11fa46d423c87a280bb008c85b91c927e501169ce94250fd100fe190803f1c62069c10d8155235e01742708393008a3e1c9c881150aa609ccaae85c51d0d055601f82c5034e008c4358ee502aa11a423291b72a3646ca10dc03f058a00fc01183210a6e154c0d3848d043614442708858843700fc01183210a6e154c82d821b0281069e011803f10d63b942d091b1067a46d4757846701e605548d784e1071210b424b81a710250e260aa91af01e60c8401f85a10072008c9b293911f2e0e5453091b30ea210cc316433d84fa00fa0aac321007e168401c8155273a50944304321a25207bc01f43038a063aba16bd1bb0552469a162d1b504fb16ec894420f94c203ac8d241ab8916039a0d4d3490215069e77280391fed0556011842d087a14dc7cb403f807e23fa038c023085a10dc88985cf13d646ca022c13712e900fe02291b5034e01148da84e1235e06a4265803900462b4c4358ee5007e4e743a3874926ba1e6403883b3076e46c4008838b0bae46cc03c81b72a362b642728503236e15b40aa90a08353008c203886b1dc9069e270843b235d011601c8023008a13840d390b7095a472423f91b70ad2251445b81a9135e3e2429041a98b2224ca0d3c045004649320c6d45714c1011621684cb0072008c718894509c23b948d7803f225201148d888b700e21f843a8807d027f03c48d3404589b611ec7ad81a923c230bc0e981371de61dbc95d920d295e476201cc20f1dca44a40118045236a16ec01c81f303a630bc09f8f97222610b477991a7031a2134449827d22f2528c8d1418da252008c02291b50b7600e40f981d3235a083c77281d1214205a480e8137234e0a9c0a084e1235e1d948db81c1027e3e5c075806501161d5c3a993c110724d1423b91b90d2a46ea01cd1291c6200e40d481ab0e1d00e68948045236a16ec7188351034e00e487e888080730d44894820f1dca40740b490a103a204fc7cb803901d601148da80d908fa11ec23c91b1236609ac27291750af2100c8dc82c5031a06f2162c6531f9509ae09b831f02c9069e8948045236a05862dd8161034d083e02291b5040b44a4011946d128a16eca50814502f2069e181852282f316ec0b0c8ff26261adca7b41458b7607cc889903b143104fe894813f008a46d4894802328c608cc7728065008a46d450691af225207040e781d503a6074488191b7235a42840468169203a069c8d3842d089203c415391b3071611bca2a8602808b01140bc9129004605142db81f2828b011489481d328f5011610285a102f205148d88467008a12348948e3103d2081c7728eaf01e6083c9e7861b202e4074216801b00b205a424b91af2142204c1c48161270a13941ef420f9c624afa103d2bf271508160bc8145236201ac0229129004607cc0e081cf03aa074c88191b7235a0234102938b04f23d148d34205a252008c0bc81f303a242840e980451dca05a480e8ef3279d046e0e8940b09fe1a4c08d81df05ae16520c3cee5011a38c424791ad234e0a9c40b4179808a44a409fc1ad035e04fa0a2c045046601142469129004638c4772814502f240740d393cf030e113c95f4187834e214c22c4179a2523b940b490a103a2140c0a291af051e23340189231220638c40b2814d080e06dc88783db017a46cc24390a5236e151c03c852b1aa2159c47d4145808a44a47188393028a40740b490a103a2140c147879702ca48c40a681b722d614ec8db91030a8e46cc308852b23720e7c20583f31a9d05160d393cf08ae4afa09fce310e1d017e0649128808b01148d791290192017a07bc0ef0932028202fc045235e098c12d85ef00be3b940a281371f2e44a40118e310c5240740b490a103a203dc8d8846702f210b4219813f078d05e601c95710e921d5407780a113ea063c2d081f281ef0e4c1478503088203da0a2c48d2252008c7189165017e3b94757825b07263d0426c84e1203a05a4850828f0a0603da022cf9701de008c21e804507f2101c20291b11dca46e412b929922f2007c8d3828711260bf43ac91bb0f7a0aa41624045808a3b948d38f970c8e10f43ab880710262134605827d2376468c32e8641236503de30883da808b3e5c350801f00a245e4022809f8046459203fc8cd2141011621e804501de469c44987570eb64e143f787ed181646ec17e91b108ce01c45958497099613942d0851a80b7008c05f91af2462139445c8257236208cc8bc91a71f2e0a1c7c64023a25209ac06980cf01a219e47cb91a70772008c3ab80cf01a2034c33c8f9701fa3b9401c805b0c7246d407492ad171e028c8d791b3085a3db2011c07f203a033c06880d30cf23e5c07e8ee5004646dc13580f7270a4f04530816921420464466828f09ca46c40bc89bd040d01fe02d8023236e061c88181c704d601fc10280cf01a2))))) (q (q (q (ReplayFast.packedGroup 6 0xa7a02ec01123660e342368e90802742848d88011236600fc80e80391dca00ec02e8013017626f2009c05d002600fc80e8ee500ae42840838011236646c41c6846d00723abc20191b901da46dc3c5811d9d1a1dc2076c03f203a041c89480112366024401c80231c6203b42298451018a3e5c07587f70392123c8d6405d80263b9402b90a1002246cc8d8846d2252139427491b703aa16c402e8eaf07b2100c0bd90cf237214943888695018a2fc48dd94351011017601f901d007600448d991b108da00e402e91b501e6524202ed1b1225200448d9803902f60174292845317e23e5c40393c114c1004e01f901d1dca00ec02b90a1020e00448d991b108da44a401c91af116e004c0ac91b709ca04748da817b0a4a2fc440393c10101047600891b300724e7407987510fda25ba02ed129004603b202bc03f203a42840838011236646c42369129007238c4216811d236a01748d784371f2e051477288b7002646dc23e85b302b21394950805704b50566024911901771fe43fe92b50ea202ec90b4145a69644a202ed0a1023a46d421691b1225205647cb805d028903b62d991c880bb03ac01f901d020e00448d9846d2252024401c80230b76472402e91b7031a072c20180ed0fed0566850811d236a44a47188e35141904762168011236644a4219842f1f2e46bc02c893f05d606bc08e9102828b0324772411d8386123401f901d002246cc8d8846d225203247728eaf0076061a08bc1a90ef21fb494f4115a16e02cc45191c4820b192c28c40eda372031634a82d680ff1e64402842f06560ed429285d700f21652038c4fb090e16bc256829514ba09842a689c520c61462008d12900e23e5c008847908921e8a008d1b501da086c01c8011235e0314772939d278203cc03280ed004601fc850811703a20594881808d020a071c0e291b7235a120c15a836f12290416233809900464e2415080e7090a0b5a03fc46701da01fc01c8011235e0314772939d0e8e4d749e080f300ca008c3c591b70b6209bc15a9103054202340e1938880ff00fc80e8105020e01fa076c011235e00e40768747273a031477240ed89ca00448d787f326ba2cac8d884fb035246da062c071013708cc7cb4071802246bc01f901d01da1394038809b236203148da805f01de10f4595846707f2063c0c893852206204c285827e818b11e42dd87a311c623fa04dc09b01de04748da409b80e2008ca5080ed0a06428427d91b709021394008803f203a04540c78191028a440c8da8469034d01c607684e50136022c00891af007e407401c80231dca03ac038819122060314240839b09f6140c50391b721420a840d4810703964ad43fb874d08ee4ddc8dd82fd2371031677284e5002246bc01f901d007246c445b82010e8e1fcc9ae9119018a27dc90b84cc80e33b94075803f203a00448d780490072017c2dd8115116e01c4107411580be03b401f901d002246bc02489b909f610b48db80a1269206a2076c011007e407401180ed2206064402f8131022a06dc45b4115804600fc008901d01da440c0c8805f02623b948d780490072083c2168114826316ec95480510a4205e40a240ed811600fc80e8039022e42840838159236e072c09888e9054206dc8d889f709d203b43fb4131822e42840ac91b7007e40740838011235e00e48da8131043706dc8d8413187f2119c009c78b09d21de43fe9118802300fc80e803902623e5c00881b72362004c8da805f01de0644894910301923b9475782010e8e045c850860702b246da08bc117119904c602c8023089a02cca63839524d20f1208ed129137211247cb80ed81da469a07bd45700f9017e8da803f203a0104011811d00be04c48d880f7017e46ba07bc46701ed04c6077803f203a010401c84fb0a0646dc85081a9020e1dc43aa8769125e028409891af085a132c029909080bf04748da80ef007e4074020809b043646c40db91b30866119405087530eb61fac3f6849b00be16840db91b3236a00e48d7845b0656149413091b70abe2b72130ca5d090e0fb42cb421ba36a00fc80e804108ce086c8d780f7887a0fe407b421b80be04768da803f203a010401c8ee5023a10fc107411da36a00e477288fd235e03bc757840b023a0e4c3cb91b9236627c48db949708661d5c3ad93690fda126c2d081a903af45ac3258520835300fc80e803909ca140ca6990a082ab3b948bc803904c2469a008c4e5007e407401c802300220474a8d8503236e42840e59217256a1d3453080bf1dc9004600891b5002711e422287a322510046008805f1dc9004607781552362119c01f901d00820e542728039136e01f43b5935b0e8e1d243a887f30eaa1fb41ef80110352428427f91b72252004c88181c70322250475080a110aa132c292842d04f2429c1e18f4d17e9004e2728395236205540778039007e4074020807d0ea21fb423387470fe60f7c00881a92142075c27f91b709f201ac0458099004648b410d848501ce004c150804b2359086e8d8846709ca00e401f901d008203bc03e87470fe60f94035808b23763eec8dc821b235a0acc025421b807200fc80e804101de01f43a887ed278238c488691a70bd612744c880790ada2b620d4c039136e4ad4233810b0f16440c8db93670b7d05562468023017e3aba08ed51b004646dc08e80bf02a9) (ReplayFast.packedGroup 6 0x155c09c41558cf60b620a9c42d02a62a8c076856a82a72aac54c842d09de2a942498153155219442898a9f0c160a2c338835900f6514a0a9ca990d9a4b4c51d414d82362a940a2c5c71e5104fe554813f097619c408d8aa50cf62a9c31e927307220d642ae9451055e15a209fc6711552046c55280ed1546146c260867b154e18f4995839110f2157441b945114762a6a098c11b155204fc2ab8130827f046c55481398d861c3c1a783ea826b0e9c8be4131953a2a8c54c83af0e7a2a9c22f91db153d04b63348aa4823b046c28a8aa882370fac08e811b15410476021839f14c62aac9f58871103640fc1ac88830ac62a64551913310962a7208dc34f114a0dd42774117844a29ea08ad46d294217d2085cd8f1da1041e09b8c46820b0eac52240f78006454c300914a81e7106426281912a3903b607684a51fad03be817903706be4052076c6530d3e16d49e386c50e1e247c34c89230d3e12ac13685c70ef617c403d81352436168c0ec83dc814f034406780a7078103ae4e58cd6818b074c6179509128d02ee0968cc8813f4af43d1409b9ef602d435b833a810308cc341407f839e07ac0c2407d8b1228e2038d2472a0d017e259831480bb12ec0c0879502720cc202dc05b0dda1a2445281e080b742c44be8aa90086194c55240338066007c1154039a3ba016c6c8803906a62fe202dcd95008601166808d95073e00e45fc8a631b2e4fac43880450fae1f0401c8bf9059e4f6c10a87a704ce0d1402bc359207d00fe0e99508807300fc65a955b1b2647746ca80431b22171c01c403f9a023e2c6ca803f008b04dc62e403f873e09e4167866b1b221bc46c986cf0df621c43e0819305c500e609b8c5d146a08549d6863d1a6d008e2a9855500c1004e2bf8111057e1caa008c6cf0c1d000e02b8ee5002600448d98091007e407401c8003235e008c2728045236e11bc02d8409080e46e48da85032142041c0e580c5027e1fda02dc045236e008c01f901d00ae3b9401d801300721ddc0d44045804613ec0094023802600fc0118045236a016c02e8071236d016e02291b50026016c14a839d06c2000c8d780571dca44a401f8409237216ec4dc81fd0209017601f901d00ae3b9401d8039010202f400891b308de017400191af071600fc80e80571dca00ec01c87470e921fac3cc83b5082a175c2b8807915b1017602291b50026016c14a801f000646bc00891b3004638c42168437022a3e5a022c0112366000c8d7838b007e407402b8ee5007600e40798407273a011421793d70e8e1d242d085d70fd601fc03c832b1f0246da02dc003235e015c7728013002246cc01c847b090e46d48db8407273a011405e87470abe1ed2001c0130726000c2728295090e46dc19b91b520f645ac02b8ee5225200448d980391c62016c147923117ae053488186110a8e14ac8dc840b15a1016e0098487236e015c77284e5066e46d407991bb08c600fc80e803b002246cc04880392142072c8d382a92821000e01f901d00ae3b9401d80130072016c8da80f300061e5c8db8ec30351000e001801303ae027a001c013013e03041c9805d00be45ac001829480bf017402d8011254a144402e8553002644a471880591f0e38d489485ab202d01762d080571dca016c8da80f3002246cc009805d090e46dc03e811700bd01f602d91b5002246cc009809f018210cc7cb8059046d017e01c8adc80bb004c04f8393052a16642888f411bfe0f0a02dc0130046016c13e90b680b7004c216805b23ce428202dce310046004c02d8f9708f600448d9809f018246ec23880571dca017407691b680bb015c77280eb007e407401d80390396069c90b91030ee20644a9b405b88a6016408a4057840a44a4008803f203a00e401180c9253608cc00d8f9716ba116c09b805f1536063c0c8812f22062b6c0e783ef02a62722009d129007e016c02e801328da0582009c05d00b6063c894801303a246c401f901d004638c4772803b00ae100c45b91b90b761a548f091bb027e1f9c7cb807d085a1144050811b037a123c3a991b7245a46b496082fb117d01f6718912900b601747728057116e46c420191b90026074401185bb23c21f9c7cb818f1f4218c40aa4057807e407401d8057002246cc8d880392a8d017602b91b1002246cc01f901d007246d402e89bd0ffa1d4403e8ee500763d4a03ec05b031e017c04d405d80b644a40c7805f1f2e06b40d7819d1d5e4d8494d405b80ae004c8d89129002246cc01f901d007201f48da805b253a3b94757803b01e603da02dc07d236a015c00991b1002246cc01f901d1c62168402e80bb1f2e017c0778433252606441ff910300b646e205dc04d040e115c7c1405d80fa46d400891b3236211b47728eaf00b901f689485bb2252004c0e8802303e501768948011236600fc80e8039007603cc022807d235e1d443f68497085a10cc49f8f9680af1394894801303a22334014826a802746c489480232142004c02b84e509d246dc3b2818f046644a4064803f00463e5c098805e80af015c00891b323620e34236811d002246cc8d890a100ae01741c6846d07ce004c01f901d020e01ac89480910072008c718921702ae1e2c085953303820bec8db9103235a02542c78fbb2372095c8bc8047082e201c39a81f503f2468c3e993810e960ddc2c681891c6a)) (q (ReplayFast.packedGroup 6 0x17c1cf8aad026e3c5c02d405f80ae05dc43c883700be2aec02e8ac501da28ec09a417783362b2c9f58ac880bf01745628ac900be018e02b863d00c62b1a02fc05d158a171c0d68abd03362b2c56493eb03e204d402f8177158107c602e81e8835b01740a28ac480bb04dc0cd8acb159207f49f58879106e21c4458805b0cd629fc02e8a6d04522af409f8511026a0a4c0d6405d959207f40cd8acb00b619ac53f93eb10e21f04423813f00ba2af40f883af00ad07c61e682152a91017656481fd027e066c565866b14fe0d3c9f58879106e22c448b805d026a06b66f78ac0833706b40f88ac50cd629fc1a786eb116219a40fc8abb0336268438741fd8c7e015a0fcc66b0cd229fc3e28aba83eb0e7c37f41f1835a075c55d84e70cda089453f41ad8a4206b40f4c0ed158906b656485210a12010a0aac65700ae0d8c28a8a8702aa2a3c6b4863b07b20cfc91b41558a2a055202bc057035a04dc02b803309ce085402d81e91e2e2b5a0f4c057006607863b1865122fa1decaad833f1fae51b44a340579c7604dc02d85d700f22b641b18ad703c2010c9f58ab910e245c43eb821500ad078637b85d719cd075ea7084d483a3049c43941c98da23c0a0e3c1d3047906dea78829281af035c11040db81c606da024c01301b500ee01d8048800b03ec00241c58dde0f4201ec03d2821070e35a871e836b0d440da411f966e047a0dbc0e51da906b607b818d847200ca0c0cb611ac503de0198653278e45f41129213176a19b464b84450d3d00ce0198cea80a30e7c9f54033831a00cc0c086c313b20d4432b833f10ae1c3a019c181067e06040d693db0f7e357416781b71f1632843e5835d0db20c1411682e120c635641b186570066098c9058051253603da0dbc181035a4f6c3e388370f7e1f2c5ad82cf1aba06dc19a81c31aa607142899479017907161708527028240520e1c5170a2a34e425880bc836f06041678d5d19421b641ae8305045a40ea0d6c2151f161cf432b833f20761a6474d8f5f0d02519412241819aba356c06e839f1d7606045ad812515a906066ae8d5b0d9a03741cf86fb10e21f5c8b8821513b2060402bc7a704ce015c865418d826e3112038c1a918f201c41a98c7700860ccc30e818c83530d8c03841a7866a545a0cec1730269066e1a7867d27fe338c0f041919ee23b7a038c07118f2195c0388c7903221dec9e3819b2482043419f869f04c6045607f8114833701c439e8c78832331dc3358ba880e32ea40c8806f17520644038813a832319ac63b40719752064497783a718f61b341de803900e24cd48c040718cb6108c633921300e106463368c50831b06343358a6317510636aa0839f12d63b8c438881b0cd62ea41a782931eb631bc2ef8038831312ec40689070d1a068c8fb41878b8e484c1d1842b01ca034c071896083030ccc1bf417b9ede2794091817982e23e4a0b1c2df042104d6094813502c6346401c8ce902f2345c31e813718663ab49778b4a82f3058c0bd803902523a9c97783a7169629140bc4135825219440bd816300722b0c09b8c33025604d4410417b842a139c094416b8e0a412a0b1c1631a3204a46748137186605ac64786d302f6345c31e86f910e21f040bfcf2b09cd05ee09b8649186505ae0b185210252139c112896482c73e2c0b141299a2a04a43358bcc825334540948d1900860ccc1048ce90c7e26d453194cd1de6346c0e9835906ca12847b441299a2a3e2c094416382c604a468a41638a2605ac561412982c604dc6198657067e24a4372812882c7010c68c4129958604a40b14179826e30ca0b5cd0919d219447c5926f191e05ac68b83d9026e30cc0bc87bf1e5638020bcc1371866342464787cb10460f5c1ac833f02c505ae18082472a31059e1a78e7d0d3d058e6848c8f02a205e40b58b4a825345cc5618c8f1a1205444da8359234227043e687d10f82461441488ab00722d2c0b390c502f6346c99d8f670ae20d4468784bb0ffe05fc0b188ad01ce0e147f290ab057642cc0ce8129000609a47b2417b9a1246247c48ce910ea05ec85f4167991e342436f855d02ce46242798ce902f70f643278d1682f30d441be416386a2066c1c2416182c63f72024c041009239e204dcaef028e2572009c9530afe026c00981e9127607c49a680e68027004c255931e802715fc009809b16ae5202088cd0d15920544649409b802615fc4c1854901ca034c0718111263e11e424f872508fe026c3fd411181c6034c072857f0a9207bc3fd848508ea1cb4357848e802715fc2a481610bb605e429f84270a9215fc0b085db02f214fc4a9834f0e1e1abc395801302221fd449d865d1b4e4c7a0bcc6b709923ff439541618a9247d435992be81d703ac5e04159a0c243720abc1251719054ea78831e829f10b4030414d93aa2b1209fc669157504b609b805b822e016c08eca9b023a04b209cc4bb0a8220348288eec823b139c112821e822f2aac09c8a9d022e047455280ed15462a640a68aa90d9a1bf42e3805f154204fc4a5414d823a2a9432885c70f4a04c62e58699081a1a7a08ec14d023a04c20a6c11b1552146c32b8f1e822f04e408b856b01da19448be866f0b8e0f8c96783c50726053a08bca9b1552046c55284e70cda045a09cc13902a62a6a09cc139029a2aa209cc139154a0ef4328917c8273) (q (ReplayFast.packedGroup 6 0x1a5487b40a182b62194128897080ff047c0ae802f0472010405292bf0a46556c45092bd185e148437984b9038e084c0f9867909d6032c08080610d3a0d0c25e8cdd0cb212a2020c23902ba556c3868709007e532ca3d81d303e63bdc065831f0a46155c00388a109ba1772017c15d0a4600bca65947b04920404a64933a805f047c0ae81a10ca6148c0de80a52ab64afc05180d1005e0bb42f39534805f028c0ae811f0342194c06e8523037a556c05292bf1142294c1fa8521005e07140eb8346805f033c068848f020203e47828419005e096c0c882452a4a41fc056842d0d4900be080951d01f21064020808b1e0a03a406780d1061e092c41294a30d220ab401791e9085a01fc0af918b01e60ac42be80a08147057408f81a10ca6148c0de955b014a4afc4508a53061e5544290868501460fd406181c5257a30bc3b2817d140e450c46a918b06520904056850f25620a9c35a81c9003a0774a5184cf145a4a1c7f582b100964eea0eec25b010e198c51683170d2a41a415841c9939a54d20e2c38312e20774464815f04b600bc41240a3814a194c05182ed0706179c3b041bd807e06f452989c8837b03fc07e94c903574cec1c141a182ba556c34f8e9b02c703fca368945143248220aed55b1f164c4c32b95510d6e1a7c8778e9b128a0dc4a3683f4823f3e8492f88fe815b40dc85981691df5029636385228147123c326865306fa3bcc1a882ed0bce096c12280e5057a30bc34e93df0f45015600c8f46809b0d9429a403b80b64f940314035826e058a013c6691b5d005e9d383f4800f04dc10082dd000e005c934813c802f001c02a8034800f080416e82db0d7a1bcc1a7801724d2001c01382010d7a12e400b834325221984244801f0de60bf41cc83f0804f005c11182010d7a005c00f84b90686009c05182710a2649a400c8511026e018401d80a5009a016410280ad0cc2473c379889d061a143c0d5862a815b2e2c3099443061a2272051c66314d6199a01dc017006b0d3c1e740278402005c93482dd05b61af4379834f000f35c44069051000e0a7a00bd26904020b6c16e8017004e1af446186670a2213c477e402784020b6c16e834f002e0a7401a84bd097253dc1a7829f016603e436e401784021af4ab182010d7a0b6c16e811f004e144401a801706ae00ec35e82db05ba00d427d83a509060d3c36e81d50e86166a01dc4dd069e517a013c34f09721564a7b803b0379005e08f820105ba0b6c35e834f09721ffc00b855929ee009c01dc8c30522199a00bc201002e0c3418d8ef2802f005c08f87ff04020b6c16e803505e6085428886bd026e1bcc1a784b90d8e143c0e2851307260e6c4e283e90f36198433380e90ce2099c148867d0076028c2e885b90701028e10a80a30b721a5407f917d1db2016c0568e0b113645840b987df086a2b7a051c69f0496072201dc27906320c2401f8003070a27f42dc81a116ba3a74208803b054a0b1c3dc875501463edc6ab8e76802f047c3ff820105b60b7401a82f3042a144435e82cb026e1bcc25c86c7019e05748cf92991e6a071428983930736164c33382670cc219c4889869f0c6e06841038209041e005c67d8c5716d6267c6bb420f819a1b540568b0114ee221c57d42099b0e005c58642078dfe21c43e08209041e081c1c8420f8fae1f041718b33187236b463a42078dfe21e441b85631476081a104c2e300e1081e62781bfa2e233d20d0c057040a005c1038d3305aa34aa08fc20105ba0b6c35e86f309721b1c04a80350342076c0ae919f038a0e4c08f41a184020b6c16e86bd069e061497d85590462068429e866705221e740f581be840f1bfc1c888710f820b2208fc80d29ee047a100c201040e14441a783331dfa0a5c9349064840f0ccc432824b1119080649c85d3069e0804a7389ec84030804379834f09721b1c14e835506663bf4052805904920fd2102cd4f00ae311c676899f16bd08061a786c709be1c3a0fec0d103b6086419341e583ca002a01fd47b007e532a0d7c1af299507e643b8bae835707540d541ad89ca2de42b381ac83e30eac878406980d252120f4d3e525f22eca0e4c255064506b62af8b86833707b434e413f959a159427a40d58cae1a7a031c0d500c62b1206ac05f01aa1b8c3808ac70b8218cc02f80d5027e05dc0cd86e30dca2b1c09a8acb157e1b2c6da8889108618241ec805681ab02b439e805e815b017c56380d5157606b405690d7158902b60bb8acb0daa017c0e48ac10a9a50b41a780ac8393066c09a81770a1a2b2a0d6c6712746017a06ac05f01aa19c421886510d3103560cd813501aa124c02b40d5833604d40bb8acb158e1b543058abf00ae03542ae871712e6415a06ac05f0a2610b406a8669158a19442e3890281ab017c2898abd033604d40bb8acb00ae43a456084c114de143c3348ac50ca20354519419b83d219ac0aa805e82ef42c402f413f80c62b1402f8ab90c761cf4563406383c2017e02e8abf03362b2c564805f02ee21e441b806301da04d42b3906b0ce2514c20981c91582252c55d905700ad018e02f817710f220dc02e8abf03362b2c0319479026902b63358a7e80c72b1402f817710de49b402e8abf03362b2c564866b14fe04fc0568ac1210619c49ef405f9592017c0fe8ac480bf018c564405d9592017456284e7042a) (ReplayFast.packedGroup 6 0x4dc027812b014252d447a404f80821e443e1881d009e04bc502404f80b624744b14041811a022c9d58054806b00d44a480050cd603b452a4035800a0d3c4258a0b006a1f6c4df834f011a023c3d88349069625e41ac82d30626266a01ac03512360014046809101161e4c41893ab270625e44ca8a36806b0104002814b0d6204dc4bc803506b215540f78351011220044df80a102f6048c06b861f01cd01064a480050c6a01ca01ac7d5000b013c002803511b600140278035146e04dc4bc8041141604dc0278005006a28dc4bc8fa11236267c4df40738cd6295201ac137011a026405180351176144c4608057096a157c9fd882f104e4c5c03940358146029c048808d015a14c42ae85330d561a8c35384af24c250e404580350a3628ac7d0898300fe241201ac55d0d86144c3728a1120aa260c51c89a913120d6429487cd060e052428785910d1600d41f840ad905e20cc41387dd0f621cf422180ad135a144c4d440ad896a157c98b89a2814f0234048805b12be144c4b18957096a157c9fd8159105e25344138335262e418c22140a3a866028c02d812711d6029c4bb8958814f02440468e6f0756255a051c091011a4e0c41987dd105e207486387b1115d02664b388c50132285428989fb025626c4050d4610f6102664628967011a02644fd89b10f621f6c3c985731f42242204cd1271361013e0028a47145e013c50d84b5011a024409b8533035220cc3ee87b10269013e09b8513035200e44658041825650ca002c041000a013a03fc2e7131901ce39e8442803b110c045808f013201fc7ca8f990cba17f47cf40058d863ba41b18005248219bc039833f20c6007422188a10ef6028c03e84270141028e08690348143110c046808b011e026403f8f731f2a4e0432e8bc50d2d0266221807d0116023c7d5865d02c101fe04585ff0c023f4c32e8f5480fb02440458fd91f3501ce21194510ad2130428d400586c607843618ee90e0a192c3808443114200142a684231dba01cc03e869525b23d4402c80cf079201b42898a0080fb4bcca7580b10d76006c2e440738122022c0478fa91d3e17dc34a8fcf1f350016774808d0116001400e807300fa3de42649381203e0e0a03ed4af0b9e2882039c08b011e3e8a00ec61b035602da002cee9011a022c04780051f461d7488440059dd217dc00280e106ce46aca5740058bee0234045801d233601dc8d58185057252bc7bc800524850076046808b29121d2c264801d030a02e47bc404f809e29543358949036e19a44f9404f809e40a448d404f809e04dc4bc404f948e01040278949031e299c336866b13e6295432d8423018e2894a7689e1074e0ef4221845f1415013e02785771415013e046808b27561e349db87b1137d0106046808b026e01044bc89bf0f621f6c3c985e112364eac0cb8a0b0246203402786c70a964afc4a4404f8cd6295433683bd13e50106020804e80ab065c093805a809f04dc3618ee911d60224046808b011e06543c693b712a20d2c1a482d306b2253403e831e808304dc020827911b2013c02a807300fe050409b808f1302078c775833503be17dc817407f826e0224289831f130101ce02088d9009e015404687b10fb61e4c3358573119e1d8c4544055809e1b8404582e70cd6435c467404f8dc219ac86b891080831b0c774804111ca0d3c0d393e311e2240444c88f5227608343d84041811a01042a58ef1113e249c788857280830234045804f032e01043c8404f824a04bc45d4041903a1f0c97c82e50d5613444c481a7126900be5b98f3f18c100a67e1890e801f047c014802d005e010432b84a3094a12ac0078ef3299a1f4c75c4041aaa2532434e84c729960e0c2de933b0b1d003e01480ed005a00bc08f869509461294255800f04ae1e8c94c801d00c221ac05b83830e963d24039809b06162a12007d55b005203b4017869509461294020811f04b61a443d185af0b6a0e141c193d90cc63d2435d81390a824b340074041805a021c33185d50ebe1e8c1c1402f805a556c34f86991d361f64255868125323fc412e4029823e556c0ae802f047201040508029111a1a7c34c867f1142013c010831f014e1cdc25089371ebe03fc5e28263063a08ec2f38970809f393c34f85230a42058c37984b904ca084c275402980fe047c0ae802f0472010405292bf0a46556c45080a1009e015404a802b003200a404980992ada106c11580a281430d947e04055805e556c08f804102ba029495f88a1063e029c37982390c2e148c25c8213009e1cdc0698055068612846b581211cda028480681fc80ab3c3c05292bf09721f8c27583f50e1e034406780e904ee24ac02a805301de028c90d8e7f0c4e07e2051c8d10cbe1a5410280f303222c8c59882171721015640186da809f057411c86170082029495f85232ab6228417680550bce0c7c37984e10146277c05680c304a2013a061c89d0202289a056c86b04b6227411f91130e6d028e216818901460814435905b113a2b341b48695027e0aa4463407f823e057401782390c2e010405292bf0a46556c450807f05da01542f3831f00c213840c480a310d6416c12d8461047e1284053c1c70c19028e02a80a7148239b409e407f82ba148403f811f02ba00bc11c8041014a4afc29186f30972404410984eb00c20d0c0508d6b147a)))) (q (q (ReplayFast.packedGroup 6 0xb42914035812a026403c803501520e7c09b8b9f17c62c544ed8ebb024a015a054c02d1f42148a04cc5d7031a026409b85d701ee064c04a83531abd02663298095026e4bbc04c8279014b171c098409984f2175c07b86d30b8e194c9558849059a02645a9409599da02940548be1016204dc62380a917c233b404a8d4f109634ec1558f3c815300d40548ced014b02546a78ca301ba03b46aa806f1ac64bbc1138b5e812b041c04a8be1006a4bbc04a8be11a6202ac65180a516be02d43df92f914263ce409181ff1a7502d667680ab19464edc05a8d6329f63df49e840b5812a037a055c0a50153175c0c640a593be02561a98033036e54a2044c135171a24b40ab80708107347410b8c3680a324c4028827b1f5d002e037811f00160db40f2400b823e02542ad83510e1e1abc970800b011204840808083014a07ac05580e31879029634281ed05a2265a04ac00b012a022408086f7014a1ce204ac6eb0242010c04481370d96040408f86fd10de208c1cb8a831f42025480c8be48017047c0808137001602d47d0836b01a61abc35a87212506198430989eb006207ac0548ee70369034e090811f001602d406d836b29e20ec417f80e6812b30946388c6921ba0472005c095023e048400581eb06a20df41ad819a80170254005811e816b047c005811f1f4202240908101026e07ac779835b03da02bc394872d220e0ce40e14095812a048408f81eb016a55444aa40b5823e02540f580d90335025608f8095016a034c0cd4103992230d46888d03158a1b4c76740e386a23cdca58409586a2025404994e9037502d608f835112aa0e14054810304a63022044c11f06a204044a781ef016a038c04487450b0a29641c04089823e048405a80e3129e04042d7808902721cac06d89ce8273047c2aa83511ca9038e1b687d4816b047c2aa894f06a202d406780e30b0e39544e740b5823e040409c87d514d202d407d94210e8904e608f81ef0202002c4a7836b094e29a43a280ab1a950486593811f92fa193408f825502420182097cc9111562d32090c6f703ae043c290411f826e18dc0078617026e016c0bb82cf0202010c66a8a7515ee05cc37c8f61264621c410a895d0f1e1f5c03086c70696155c95f8a8d05020652080c67d1eba01bc39980430bc2004c09b810100e204d45c4827515fd0406080858900de1ccc0218cbf0df221e441b855d10b904062f08101021b19f439341018d6e1abc35a945100c2004c4be867d2902237c17c93d929921c3c4408255299503e695e8679088e3bf2079c7a90df103be0d68b7906222df2074c5530b5501a634f89370d3100160028068807b001401e400d800a0032025c00500950386002873a81af001452440d1800a0f52065c005131d031e0028766818700149a040b992e2007205bc333001d02c629080070a4502b6427858f27bd029ea6681af1c6a217c05240a3875a1ba2050d0b100a902663438056812304dc8a3408f9e5e2c6a03fc07f1b1502365fb866b1b15022e37d88710f824f6c5a48f2f19fd022606880d303cd01fe7978b8080ab354409b8c7515fa01fc6db8055170e0494044807f1b6e18f41924055811608542738db10cd630341e68054811701fc6db813718ea3c5c665839f0dfe21c43e093db1a2502264798d1280ff04dc57e807d867e003a039c12b048501563348d7880a324c431282812319009609b8024809f483407f957a8083370c0098db8803b00745738ecb0b8e010400ec01d009e0514582404f803a1b1c2ab92bf1a510076291801d01da2c14016816d1a510106573866d0f4a2a4200ec0ed069900261788fb2800b0014004801d00a204dc0278333001e238200ec0410ca6007400480052ab625f48b1401d96ca3f5c1a98653248e1ea42e3955b09a61e7c7e28443003a01f2020c0050086002401989930da6010431b863d124a110a027c005073e002443689e70885010637d8004801321c4039804f026e1f5c020857700fe1f5c0028009008501063eb807f008226a43d8895e8083001402187d70c2e0e7c0208ee90d661ac433480550f62270c2f989a680ab00144bf85f312b101063c78055008223aa02ac7d70f1e023404587b100a9013e4388137009e1b1c43887d7105a04dc04782150f82023404880a10c2e01fc04c8917011226c44e1943902690286002804313263ce44b6408f8fae0014027807f0142010a03fc87d12d9013e41687d7011a0244027808f0f6201fa050c0051f4202647ad806081331f5c1a780098cd60022047c82d0fae26a43d8804e80e71b14438882d0f1e0234048808b00e6023c0768135026e254404c834f14c6270ca1c89b11dd24f8c7894099826e25442738927105a1f040468091042a0b8c33686ab134e14cc90984231361023e09b887100e61b140768617011321c43eb87b100e220b43c7808d0122022c4bf943912ce3ba40ca88ea80e71f5c3e0808d011e04dc03987b11db62532039c13700e6254203fd3831361013e0468091009d01ce0bf898080ab4eac47a404f92be4e0c4b34025800e0092004c5d7011a022c04789270f622484196832f081e00242108fa32212285c0d1933c806b19ac0194005800a00d409b8517009e257c45d94b51202049405089a8809f04dc28a86c3009e01542ec88ea80ab145409b804f00aa52d444c40558a2a) (q (ReplayFast.packedGroup 6 0x36bc01b800d069e3d6c7a54037801a454201ac035006200341a98506806b006c0188061042a0d4c78b8bba8063171c1a986532556029200dc137001a31cc0a38c7106a6006c32980a4803704dc1a98ba7028a19b4627400d826e003403e805a801b003428a85170066006c65e8b771b120b340f08e85075e368200dc00d0062006c5398ab1059a07842588af7042e0552018c00d0a2e04dc03e8aea803704dc03e400d801a144c8ee400d80360034050401b826e006a006c13700620034611805b02a21cfc618400d80621c442ca800d006a049459c8867169100d62b380330e7a0cfc57c83d9246a52949d1400d801a2ac497c87bf24da37a4031400d8ace1b5c01980351672054497c87bf104613cc1ec800c806b1dd4a3c883d0f824f946464031826e06a45bf8cc515ea0b3445587bf0f96015c09a401b80fa2bca006c73d17050016006800500361a6412b82592a9e094472880030a0600c43028e4a8037006c00680b10d39006e00d86c30d8e13ec28f401b801a1a64002801b006a553c02782c2806b17ec002825704b20944018c0050466389c71e80031e6237b200dc69d001b00d40068031000a1c2438586c30d8e1b24129823301022bbc01e8259049a3c3400d4035801a00c400287090e161b0c36386c901fa094c9d392992ada08cc029825900362bbc9b081cf04d9006e385829f0e121b1436182351bea37ec6fe80010bca0a1c60b400d80620014384870b0d8e1b24005803504a6003400d93a70466096414f8df11c8e38b411a82870095006e363800b000a01d436286c9073e0a6c6ce8b0719023364095816f0f024f52006c67100624474002803504a603f401993a7253208cc00d803700a6096412680670f06010c035863d00b20034714822f080a38aa006c0951c7e38246fd8e2f0752003204ac2a7012a38cc6f583ab0ac902560fb953d0f421e24144406b9be2391c7168e3902ea3842033c2fb073e1c4a025ca93180204ac5d84035806a157400586710d8a012c0d2867b0315012e02580350aba002c3388391000a1c2438586c70d92020446b404b809600c202cc6c50d8e18fc31e867b1b31012e00287090e161b1c364823304a602040a7803d1bf600046fa824d1bee0a942b2403d8d8e1b240a04035826600c400287090e1616f407f8253006a213c030403182661b1436186c700621a5425280331c9e0f0c724867b193900c600287090d3e00c4725861505fa297400f929b0b7900c600280331c9a0fe472480c91c31001601e80050d8e1b0c0258ddd006600c46ed83f9012a3782018c6c50d8e0f0c01e804b1bba01ac6ea803100ce114c02c83cb0d3a37841e480d32a7602d46ef84651baa1ac4054844b0ccd02a6002870b04f23be414b80c303821e72033c031007a1b1436383c3085a37546e380671bce0aa42b2953b1b9d019e6e386c50d8e0f0c2168dd50e121a5422e83952046373c2b282a30cba374a018c03d00621a7a01ec03d0097001436186c7009613ec2d785188097001434f869d09f621d201ec033000a157436286c30d8e00f41e180a90096101c1fe8d651cbe16bca8a820a809700cc36286c707860014361809500cd00f601e804a812b16bc291404b8d8e1b0c29180050b62387201ec033000a100409984a50b62387a002c6c70d8a00f43618005018e0f0a01ec005012a08bc05e803300961b1c36480c107fa102409984a31c3a385c71180ab01e21a547038e2503960aa423b80cb1c2a00f40b488911dce37ca065c0330812095471140c7894a148a060c22f1c3502f6002822f1c41025600286c30d8e244c70c404b800a00c636186c70a4616ec6e640058096375c025954f0062372c2818ddd1bc200146ed806587f200ca002c04b0062372c6f08de308d2034c38486c50d861b1c29183c305ea16842de842d2792126ca398dd9101e37440e680048097553c018869d0d3e1b1436186c700ca552c05e80cb0066100420380c707860bd4060842d012a39847208523279211a42d08e530096126a065c69f0a06397c0198e6908e63934722954b0e121b1436186c707fa148c72d85bd05ea51cc9e487831c6e395c17d80cb27861c6c12a8e2a818f140c03340bd9c1e0b0c01980c1080e3832025c80f054e012a018c0312a9d019e72c8e5b0802376a018c69f0c9a05241618a4301b2019c01881cb1cd2378c1f08e6680cf39146ea83e11c8500c636387090d3e19340a482c314861a7406084590d8a1b0c06c864300160bf41c3801f006213940198067017a37846f18ddf01a610bc06380b5854a02d46e840c788d2030c06380d11016105433585631b0502f636386c9080e39a4732846f017a38dc06b81690286380a06cc69d0d3e052416182fd003e00c406084e51cb6376c71f8e5d08d2072c06c80d71c66093c72440d98d8e1b240b481431bf9034eaa580f51ba902f61278e4c816b093c6eb40b18d861b1c291851f0b5e0b0a055c6c30d8e140c28f40a981523b846ee40a987f6100c6ed409986ba30d204ace4d0802392a03cc1271e39015e36b835d25e900ce019813700fa015a01ac23310d63f6a019c09901ba02640548137006601e401a834f012a19a47b181811eb60ba204ac035069e025404c8033005a02a40fa8871026e19a4055807116b234ac1148f5b007102ae04a80ab0a5a02f2055c035000e) (ReplayFast.packedGroup 6 0x267c686403d98d604945bd40399f0a00962a6800c8003008c2e387a50046194c01180011fae45f49e384452425000601184e700020094318822509c5009609d80228003008c1a980230062008c076806f25de194c34c8fd708fe220488984e7042a123409b80010072009461481b124cd00e67eb848d0ca61a643388ca5034a1fc41c0807b0aba003438687fa804b3c5c6b3400180de139c10a8fd70d5a03b4038953f004a2c0c6698d7d182604943698f39013a1f24000887b09c203ca012c7070269008e09b8025004600f4021800b007233645838d4d1b3900e6021800b009e21c43e0805306a200e4546866d15c601562ad804b800a1c3a01cc6cd0086002c02788710f82014c43c8837009600347678cb7071e048c02a8def007101560218cb706a2002c02788710fae15540f781b902e24f44081405392ba3acc212404b800a002c021804f10e21bdc0398cb7071e3ba404d403d80a6009401e80050086002c2ec856e807b014c025800d0086008c012930d10e221bc3e087d71046015479c8511007a27bc2b8814c807b301401e8d0a80ab1f040218eff1f422aca029c00500860094029805524b62aca02ac00500860094011804b001a002c0278879106e21c402a8def24b615ba02ac7c11e721f5c6dd8c0f007a04d2029c00b0086013c43887c127ca0e3c0218c908097010c012800b009e21c43e0804b27ca0e3c648404b8016010c027804b10e1013e9868be680970094021800b0f82218c2b7804b10de4c32025c6f700962acc567856e809b00142ec404b825e017a01bc0e50839009e895819c804700940198023004e00dc03082150016010c0258061042a010c98688710f8201347968f39199a32ac65b84930aee1fc4006404d80c2085478b8b3c806f009c00580430046009409b856f261a00dc43887c10a8500de026800d069e15dc005804312ba39ac98688710f82206c2128fe3006e0032026d30d10de49b47c24037800a4bda013c025004600dc1e68215009a1c1c09a930d10de49b4013404d8016010c025cf1719b100de012800b008600dc66c86d30dfa21c440d8d8300662c1c0f892691b3900de00280250046010c3668ee9001a1bf4437926d004e2bfc76792690071008e002814b004500d6002814a804700141a780250086002c019884b0e1e3ddc2a98023001a085401a86cd006e2dc485e8b66806f00141a7870f00460854425802500863cb478b8cb6806b2e4c6ce81051b05009609b8043004a2eac0058c81184a00cc01a955b18fa18f4336803718a500d65d5807100163204aad8c7d0c7a4cac437926d0cda314c01a8f85001900d604c828c804b04dc0058043190200ccaad8c7d265621c4437881b24da009401a80711f0a00342bb81b718be314c1d5895d09ad00de9ef88e7186900d6002834f1eee0034021816d1096314c78c8c5e804f00141a88f8522020032012c00506a21c3c7d091010ab6317c0068f1918a50036006813700fa0092006c00d0cd200d2006c027004a52d40064027804a476c28d8025001a25dc0128513004e32a467a8d7315be35bc43380a0806b00d401240279f160096013800d026e012c0128c71006e49a40268eb31b1500de025803720610096013866b004a010c1998137001e2a22012c053026e013c0138043009600348a381370049014e027802700860e7c0258137001601540068053042a45c43348cf5004b00940574053800a0034013804306660d4477e81af0e1d013e0138043073e04dc005805512d226cc3359171127a085414c404d826e31c4006926915ee04ac6c5404ba5de003201ec28329f5009e01b8d77004e0d4c2838037800a49f4006403583c22bda00dc3af0065003601b803d001a00d400d8c070cda35cc3358dab1462130a01ec02d0019006e01a801b00160154006839f009e00f40258061042a19a40df403d809e013401a801b00160154006839f1a222e0401e8eba8097001428e804a809f0014025834f026e0d4c63892770121013601a801b009603a4030821500160154366800d073e212c045404b806e28c409b8071001a00d400d81f510de49b40058055073e40fc1ac836706ca1c6409a867122e21a7410a8428806f0014026834f009616840068035003607d443887c10016015409b804f18ca159c01b83531b421c3c74a86690aae35ba027c00d006a006c0fa8879106e002c02a839f072219c442e404d80a6012c01a801b0016015402691351452300a026c04b001a00d400d81f510f220dc00580550cd651e46d0404b809a00d400d81370096018448581872061012e025804d00ae003401a801b001601543668edd009e01643358d11170226ac57b4059806a006c00580550d9a2c6c5e589ab1511013e491804e8097003411c804d00ae00d400d804b011a19ac047404d800a015c00680350036002c02a86cd073e0d3c00394f10116085438780611df23bf422a869d0cfe0ccc026837c80af014c09b800d006a006c6388333001e046a029c2390019013e61585c70972155c45989f8809700d403f801a806f1c4407785672736341a01acf8b0019006e0068137016e0072006c0350036003401b804b170a33246d78d8d059a00cc1d78e84809700dc01a801b028e01fa01bc035003600dc005814700aa331c5c086cd059a1a1c57b403d824a2bda01bc035001a))) (q (ReplayFast.packedGroup 6 0x6402d8b6509ce010490482391d6e03fc4a3802b0012024404e8ea880bb001c31b85cb25de28342e7813700fe4a34010805f00ba2d942738041241208e475b80ff00c2251c004801d1d52049404ec17120a5026e7c5863728da026619f8e9a812f145c076800780fe001c000403387fe00ca04ac401006502262038032810f100c0194079880a00ca039c3fb006501c61ec8032801b1514006406988460032033c5810019015e2c5800c809f15ec006404989820032020c5cf1d1100d601a859e8073009c17b400f826e003a018c363003d00be00f80190cda017c33580310001009e858801f004e019c2904029859e0b3401c40278092007c0878049004703b403a401f803e01bc011869d06a6002c1e18079003e00d409b94f1098e01cc0a0900480470d3c02b801f8a46002e09b800b0666003c00e400b869e245c0059269026e00cc1a794f1003a003c1bc8023056e009c77e8233005e1934020869d00963d6c33e867f267647447ea80b30a6e007c01440418016009c77e834f29e203ec7ad84ad0a421a147b3402f9dfa49a42bb869f04be262ca768086804f002c09b801d001e008c15b834f04aa1a7c34c8f5b0cfa444c1b94023869e1e9c12a8f5b02cd002e93494f120723bcc0058c2f00d2008c12a87a6804703e481c400ba07200740ea80cf24d215dc006813729e20d4c013802f00165204011400b80a2267c0054023808200b44cf80228083158c4ee4027826e01640948039004e1dd4455804f0f8e1a1441b8def008100be044807080030004017404f8002013a01ec0010079024e00080ba8113000404440838002020a048c00103f1023e00080b8803b000400e408d800203aa045c0010221021600083ba810300040c1407f8002033203dc00110ed01e6000864280ef00046d44075800229e2039c00115dd01b60008c6a80c30004657405f8002315a02ec00116d5016e0008b2280b3000461b40518002309a023c00117fd01160008c108087000460e40418002349201dc00117a100e60008c92805b0004643402b80022f02013c001169d008e0008b98803300045d7401580022cc2005c001167d001e31d8032800712ec0064001802a3e84001800d002a12ec00c8023000207d443887d70666002c09b86f7001e001c20f818923ee51441df8171259a076c2ce89e300ba0d645048116800f009c09b80010666003c0038a828007000c013c2390001000e09b80010666003c01181f510de49b4005800315fe3e14583401980020ccc0038015026e000c01580970032024c46e8919045601444a14023805a0002003c001002a001c09b8152802b000411c80230006005409b8333001e2bb200ac015009a178a00ac003026e2574759800b026e045c00783330001000e3348039000649a40a3801503ea21c443c8837105a00e40018007001615dc006813700762d1467e8cf30ae2212c01392fc807700340a381f510e220b401c8003000e005401d8c59189a14bc594403b802a051c03087ad03e900e60218033000607d4438881b0f82211c1cf8015026e00e410a80410bd2502401d404181464f6c77a403b8d5240ca01cc34f00c20a7c1998035014d0056001804303ea21c41cf803b0082085482481230d520e9c10e8223002a002c0238033075e1f049ed82e110de49b437b8f43069e016c0258039008900562ab92e50029011e2b0819e8083000c021806f1dfa1e9c02c84f08077010c1998137001e04b2001c043026e0ccc007812d008607d4023802d066604dc43c883710de49b41cf8003007601540208f85001a1534211828d06b201dc33894f30b52157424687cf00d900ee02181370666003c5284003808607d443887c11f42000c0308f4f0e5d000e02181f510e2011c335802d2ab604dc199800f0d9a21bc93687d70f820e7c37b805f151e00ec54593db00063e1411685f7001a20d421c405586a20152023c66b026e010c199800f00162a4a001c04705f6000c0fd93a5219605c4084835901c246ac2e191f727d212dc00640538a7e0032020c66b03ea21c440d87c10dee01c402282c1163900be017804d005e0104039402f9a3a01cc1678db9003a00bc0298b91024a267c172800d00ea1f1c2bb8d810f26207c41b8d9b033243c421e85a880a700bc039801d1a3a0b3c029800d2a0649a46cd402f803a36e40178fa100e6007468e8b9100ea29e203bc42329d619942fb807680cf1bac70981d700cd014e2a7807c80832c145c880411a3a267c006404180a616845828b91024a0b8452b80411a3a4f943df8acf19ae144418f4053960a2e440928d9b00f2152468e93e5224e1efc3e38da3276e1e4c8cb8171274a4eac0298285182d01e6582800d1a3a366c5c881251e7901d6167812505ca1f1c41b881f0f2636e44cf8573001a05c403a88a7297101d66dc8fff1ff100be6cd807f1722049c53c8075026e31fc68e9127108200bc2d38da280eb16846e1807903a2368c00684c12742347463f807500f501fe1a8805514f101f61a8804a80f70b842d2883b24da379405b8cd680eb1574a288fe71b861bac0864073826e31fa037c55300a501ae119808503661182009c0130019001600282ee80cf001439c4063800a538a02dc00524ed0166002928280af001473d4053800a4afa017c00d001604dc0178f3d266e2cc2027cc6b16f6) (q (ReplayFast.packedGroup 5 0x240138007000219ac00f804700863b7441f841300d212cc000801b0cd618bc03f85c10daa39bc3c28173059e00bc901805a8013001c000866b003e00ea003c0ed0a450016289801f001a00440028007026e09544ff84b92aa2080c7d087730d3e003c4718343088a1b6a002c137000a1234008800f0d3a1a7c02f82590aae144c00f8027000e00340318fa10ede0bf400580091d8a0254891400b9d9a02548aa4005826e001c2898fa1001e0014000800d003e1294335802f00f6011475a81e8800b003c2ab81370a2600440018013004e002c2898007000219ac017804b00f600141bd900a80270e840074009811a0004004821701060d7401640118a260102007c0070a260082003c65322fa144c977800f2906144400e80111fae001c08a809f1db10046008800d0a0a057c08c85ed278d004600794830a22444c7eb400f8ca613848be400d8a260074199800e800b048c00c805b00764dec03a8037001a01a41e98057290d000e0018004801b01a401c4005801a00c401140038aa6000c018801d001e0014427400d8062007a001c031003e00c40118055007a0ccc2ae81370062000c01380ed003e4f7c78f86710c9a01fc008800d002a00b4028805902e60d749e893f90e3900360008011005600a43df926d0cd61c5c0214003807a0ccc033804f02ca01a40188333012601bc0098553026e0074015955b1e3e53bc25288a10a3e09647d98033000601dc0458151001a0d740bc806c807b00c4020402980520b9201ac137005d00ce7f48e81012a3fb2018c5150a2e1cf419f8137005600cc86b86550d6a00c40a085ad110a4a140898034806300c48274033867e497c28a85170e7a0cfc09b802b028200c4827803d208a0124019816a8093019404490470aea3a3a01ec517026e050419f802b0e7a1454018904f078645ac2a99047007a05ac04a8e8f00d602fa01ec517067e00ac09b8141006716ec8004031806241148b59047010e00cc747946d209500c603c807320965304823402b8056013409b80ed0062140201cc04900a500ae09185510a2e007c01e924f03de0d440dc802b0b7a3f1493c84bf03b20792015c123007a145c0f7802b0aa20d440dc894f249e007c24883f506661f5401c80ad298d00f628b80ed003e01d428b8511026e007401e805d0082017e1bd8f5a80bb145c00e84a5024612f428885510b7a438c020833327be3c7ca18867b04b201fc038810a8083003c00e402b8a2e14442a8924f03de0d4411981b92462023a003d55b000d008600580748013020402140078136025c00383bd06a6001c9778a0d0b9e04dc03f928d004218dc2e5805d0cda) (ReplayFast.packedGroup 3 0x20cfc002800311fd0016003800528da00047c580010e7a195c04c40078002195c0008fa1026e490419f892923121adc35a800700120e0ca6585f107ea4cec3b98f14801300047d08517185e24a435b873d067e49044a3803f002d001e000873d067e49047d08517299a0314779400581aa0006000800500061482000c001003e494c03a4001803e002c0048027000e000433580470086011400d800d29da01fc2e0800f004a004409b802f1fde01f40424011859e00d2007c6d50966158c391878521be20641a084ec801b104c74180688017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37985 : (runProg 6 (evenMask 217) (s37985,get4 s37985 0) p37985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h93 h96 h100 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37985 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R (R Z7072 u16 16) u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4564,(R (R Z7690 u28 28) u88 88),(R u65 Z840 65)⟩,⟨Z1825,Z5276,Z1825,Z1825⟩,⟨Z2623,Z6146,Z2623,Z2623⟩⟩,⟨⟨(R Z165 u20 20),Z3875,Z7183,(R Z165 u20 20)⟩,⟨Z1082,(R (R Z4772 u76 76) u100 100),Z1082,Z1082⟩,⟨(R u71 Z2016 71),Z5407,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6731,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4083,Z7320,(R u71 Z369 71)⟩,⟨Z1359,(R Z4887 u76 76),Z1359,Z1359⟩,⟨(R u108 Z2223 108),(R Z5544 u93 93),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),(R Z6833 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z632,(R Z4315 u93 93),(R Z7502 u28 28),Z632⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5030,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨Z2431,Z5741,Z2431,Z2431⟩,⟨Z3439,(R Z6937 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3715,Z7099,(R u65 Z24 65)⟩,⟨(R u84 Z901 84),Z4603,(R Z7735 u28 28),(R u84 Z901 84)⟩,⟨(R u117 Z1903 117),Z5316,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2655,(R Z6338 u16 16),Z2655,Z2655⟩⟩,⟨⟨Z269,(R Z3984 u76 76),(R Z7217 u28 28),Z269⟩,⟨Z1129,(R Z4791 u76 76),Z1129,Z1129⟩,⟨(R u120 Z2059 120),(R Z5448 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2939 57),Z6748,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,Z4191,(R Z7402 u16 16),Z436⟩,⟨Z1386,Z4932,Z1386,Z1386⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z5579 u93 93),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3255,Z6858,Z3255,Z3255⟩⟩,⟨⟨Z682,(R (R Z4374 u93 93) u100 100),(R Z7567 u88 88),Z682⟩,⟨(R u65 Z1703 65),Z5197,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z5790,Z2454,Z2454⟩,⟨Z3500,(R Z6971 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7123 u88 88),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z4654,(R Z7760 u28 28),(R u84 Z950 84)⟩,⟨(R u54 Z1943 54),(R Z5355 u100 100),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z6506 u88 88),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4015 u76 76),(R Z7251 u28 28),(R u7 Z309 7)⟩,⟨(R Z1177 u88 88),(R (R Z4818 u76 76) u93 93),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2121 121),Z5479,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6772,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z489 u76 76),Z4230,(R (R Z7437 u16 16) u88 88),(R Z489 u76 76)⟩,⟨Z1459,Z4965,Z1459,Z1459⟩,⟨(R Z2344 u125 125),(R Z5673 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3337,(R Z6886 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z705,(R Z4416 u93 93),Z7602,Z705⟩,⟨Z1758,Z5220,Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z5856,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,(R Z6999 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z87,Z3830,Z7150,Z87⟩,⟨(R u84 Z1020 84),Z4707,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1976 u118 118),Z5380,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6642,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4047 u76 76),Z7278,(R u71 Z330 71)⟩,⟨Z1288,(R Z4852 u76 76),Z1288,Z1288⟩,⟨(R u108 Z2177 108),(R (R Z5521 u93 93) u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3045 121),Z6799,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4276,(R Z7466 u16 16),(R Z541 u76 76)⟩,⟨(R Z1577 u32 32),(R Z5001 u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2403,(R Z5701 u100 100),Z2403,Z2403⟩,⟨Z3385,Z6905,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),(R Z4507 u100 100),(R Z7641 u88 88),(R u71 Z751 71)⟩,⟨Z1788,(R Z5256 u100 100),Z1788,Z1788⟩,⟨(R u54 Z2572 54),Z6010,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3608,(R Z7038 u16 16),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,(R Z7076 u16 16),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4582,(R (R Z7695 u28 28) u88 88),(R u65 Z849 65)⟩,⟨Z1834,Z5286,Z1834,Z1834⟩,⟨Z2634,(R Z6190 u88 88),Z2634,Z2634⟩⟩,⟨⟨Z194,Z3883,(R (R Z7192 u16 16) u28 28),Z194⟩,⟨(R u54 Z1089 54),(R Z4776 u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2022 71),(R (R Z5419 u93 93) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2860 120),Z6735,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4091,(R Z7333 u28 28),(R u1 Z392 1)⟩,⟨Z1368,(R Z4896 u76 76),Z1368,Z1368⟩,⟨Z2233,(R Z5552 u93 93),Z2233,Z2233⟩,⟨(R u126 Z3205 126),(R Z6841 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4331,Z7510,(R Z649 u93 93)⟩,⟨(R u1 Z1663 1),Z5036,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2439,Z5753,Z2439,Z2439⟩,⟨Z3446,(R Z6941 u16 16),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,Z7104,(R u65 Z28 65)⟩,⟨(R u84 Z906 84),Z4618,(R Z7742 u28 28),(R u84 Z906 84)⟩,⟨(R u117 Z1914 117),Z5326,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2659,Z6370,Z2659,Z2659⟩⟩,⟨⟨Z287,(R Z3991 u76 76),(R Z7227 u88 88),Z287⟩,⟨(R u7 Z1139 7),(R Z4797 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2072 120),Z5456,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2946 57),(R Z6753 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z454,(R Z4200 u93 93),(R (R Z7413 u16 16) u28 28),Z454⟩,⟨Z1391,Z4941,Z1391,Z1391⟩,⟨Z2308,(R Z5655 u100 100),Z2308,Z2308⟩,⟨(R (R Z3259 u125 125) u128 128),Z6863,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z690,(R Z4383 u93 93),(R Z7581 u88 88),Z690⟩,⟨Z1714,Z5201,Z1714,Z1714⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z5816,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3506,Z6976,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3787,(R Z7131 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),Z4670,Z7770,(R u84 Z999 84)⟩,⟨Z1954,(R Z5362 u100 100),Z1954,Z1954⟩,⟨(R u84 Z2696 84),(R Z6538 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4022 u76 76),Z7258,(R u7 Z317 7)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R Z4824 u76 76) u93 93),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R u121 Z2128 121),Z5486,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6782 u16 16) u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z493,Z4247,(R (R Z7445 u16 16) u28 28),Z493⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4971 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z5679 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,(R Z6890 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R Z4474 u100 100),Z7612,(R u7 Z722 7)⟩,⟨(R Z1762 u100 100),(R Z5225 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2541 121),Z5958,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,Z7007,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,Z7155,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z4732,Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z5384,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6678,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z334,Z4058,(R Z7293 u16 16),Z334⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4858 u76 76),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R (R Z5525 u93 93) u100 100),Z2207,Z2207⟩,⟨(R u121 Z3055 121),Z6811,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z548,Z4284,(R Z7471 u16 16),Z548⟩,⟨(R u96 Z1586 96),Z5007,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2408,Z5712,Z2408,Z2408⟩,⟨Z3413,Z6910,Z3413,Z3413⟩⟩,⟨⟨(R u96 Z794 96),Z4524,(R Z7647 u28 28),(R u96 Z794 96)⟩,⟨Z1802,Z5260,Z1802,Z1802⟩,⟨(R Z2584 u58 58),Z6030,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3613,Z7046,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,Z7083,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4587,(R Z7703 u88 88),(R u65 Z856 65)⟩,⟨(R Z1844 u44 44),Z5296,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2642,Z6226,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3931,(R Z7196 u16 16),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z4782 u76 76),Z1108,Z1108⟩,⟨Z2035,(R Z5425 u93 93),Z2035,Z2035⟩,⟨(R u117 Z2866 117),Z6739,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4099,(R Z7355 u28 28),(R u65 Z415 65)⟩,⟨Z1373,Z4922,Z1373,Z1373⟩,⟨(R u108 Z2269 108),(R Z5560 u93 93),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3211,(R Z6846 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z657,Z4342,(R Z7523 u28 28),Z657⟩,⟨(R u1 Z1675 1),Z5045,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2444,Z5768,Z2444,Z2444⟩,⟨Z3454,Z6950,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7109,(R u65 Z32 65)⟩,⟨(R Z938 u20 20),Z4624,(R Z7748 u28 28),(R Z938 u20 20)⟩,⟨(R u54 Z1927 54),(R Z5332 u93 93),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2663,(R Z6410 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z294,(R (R Z3996 u76 76) u93 93),Z7235,Z294⟩,⟨(R u7 Z1148 7),(R Z4805 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z5463,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),Z6757,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z462,Z4212,(R Z7418 u16 16),Z462⟩,⟨Z1424,Z4950,Z1424,Z1424⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5661 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3318,Z6869,Z3318,Z3318⟩⟩,⟨⟨Z695,(R Z4391 u93 93),(R Z7590 u28 28),Z695⟩,⟨Z1729,Z5207,Z1729,Z1729⟩,⟨(R u108 Z2487 108),Z5827,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3522,(R Z6983 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R Z7136 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1006 84),Z4676,Z7784,(R u84 Z1006 84)⟩,⟨Z1961,Z5366,Z1961,Z1961⟩,⟨(R u120 Z2703 120),(R Z6566 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4028 u76 76),Z7266,(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),(R (R Z4841 u76 76) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5492,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R Z6786 u16 16),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z503,(R Z4259 u93 93),(R (R Z7450 u16 16) u28 28),Z503⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z4978 u93 93),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2386 126),(R Z5686 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,Z6894,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z736 71),(R Z4484 u100 100),Z7620,(R u71 Z736 71)⟩,⟨Z1767,(R Z5233 u93 93),Z1767,Z1767⟩,⟨(R u121 Z2548 121),Z5978,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3578,Z7020,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,Z7165,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4740 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1993 7),Z5391,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z6717,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4063,(R (R Z7297 u16 16) u28 28),(R u7 Z340 7)⟩,⟨Z1328,(R Z4867 u76 76),Z1328,Z1328⟩,⟨(R Z2213 u44 44),(R Z5532 u93 93),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3059 121),Z6816,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4294,(R Z7477 u16 16),Z599⟩,⟨Z1598,Z5015,Z1598,Z1598⟩,⟨Z2413,Z5719,Z2413,Z2413⟩,⟨Z3424,Z6918,Z3424,Z3424⟩⟩,⟨⟨(R u96 Z804 96),Z4535,Z7658,(R u96 Z804 96)⟩,⟨(R Z1814 u100 100),Z5266,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2607 u118 118),Z6094,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3641,Z7056,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,Z7090,(R u65 Z20 65)⟩,⟨(R Z885 u20 20),Z4594,(R Z7713 u88 88),(R Z885 u20 20)⟩,⟨(R Z1895 u53 53),Z5302,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2647,(R (R Z6310 u16 16) u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3975 u76 76),Z7203,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z4787 u76 76) u100 100),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2053 u56 56),(R Z5444 u100 100),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128),Z6743,(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4104,Z7364,(R u65 Z427 65)⟩,⟨Z1378,Z4927,Z1378,Z1378⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5570 u93 93),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6850,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4362,Z7533,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5056,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2450,Z5774,Z2450,Z2450⟩,⟨Z3489,Z6964,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,(R Z7119 u88 88),(R u1 Z36 1)⟩,⟨Z943,Z4644,(R Z7753 u28 28),Z943⟩,⟨(R u54 Z1934 54),(R Z5339 u93 93),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2668,Z6442,Z2668,Z2668⟩⟩,⟨⟨Z298,(R Z4010 u76 76),(R Z7245 u88 88),Z298⟩,⟨(R u71 Z1171 71),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z5471,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z6762,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z4218,(R Z7428 u16 16),Z484⟩,⟨(R u96 (R u84 Z1431 84) 96),Z4958,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2332,(R Z5666 u100 100),Z2332,Z2332⟩,⟨Z3323,Z6881,Z3323,Z3323⟩⟩,⟨⟨Z701,(R Z4400 u93 93),(R Z7595 u28 28),Z701⟩,⟨Z1743,Z5212,Z1743,Z1743⟩,⟨Z2495,Z5841,Z2495,Z2495⟩,⟨Z3546,(R Z6994 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3822,Z7142,(R u65 Z68 65)⟩,⟨(R u84 Z1016 84),Z4692,Z7809,(R u84 Z1016 84)⟩,⟨(R Z1971 u118 118),Z5372,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2757 117),Z6602,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4042 u76 76),Z7272,(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R (R Z4848 u76 76) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2164 108),Z5498,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3031 57),(R Z6791 u16 16),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z519,Z4271,(R Z7459 u16 16),Z519⟩,⟨Z1553,(R Z4995 u100 100),Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z5693 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,Z6899,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),(R Z4492 u100 100),(R (R Z7633 u28 28) u88 88),(R u71 Z745 71)⟩,⟨Z1773,(R Z5249 u100 100),Z1773,Z1773⟩,⟨(R u54 Z2561 54),Z5994,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3593,Z7025,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z159,Z3863,(R Z7178 u28 28),Z159⟩,⟨Z1076,(R Z4750 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5401,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2851 u53 53),Z6723,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4074 u100 100),(R Z7301 u16 16),(R u71 Z362 71)⟩,⟨Z1340,(R Z4878 u76 76),Z1340,Z1340⟩,⟨(R u108 Z2219 108),(R Z5536 u93 93),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6827,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4307,(R Z7491 u28 28),Z621⟩,⟨(R u96 Z1638 96),Z5022,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2427,Z5731,Z2427,Z2427⟩,⟨Z3430,(R Z6922 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),Z4558,Z7675,(R u1 Z817 1)⟩,⟨Z1819,Z5270,Z1819,Z1819⟩,⟨(R Z2612 u118 118),Z6122,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3647,(R Z7068 u16 16),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R Z7073 u16 16),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4568,(R (R Z7691 u28 28) u88 88),(R u65 Z843 65)⟩,⟨Z1828,Z5277,Z1828,Z1828⟩,⟨Z2629,Z6150,Z2629,Z2629⟩⟩,⟨⟨(R Z166 u20 20),Z3880,(R Z7188 u16 16),(R Z166 u20 20)⟩,⟨(R u54 Z1083 54),(R Z4773 u76 76),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2018 71),Z5410,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2856 120),Z6732,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z386 u88 88),Z4084,(R Z7322 u28 28),(R Z386 u88 88)⟩,⟨Z1361,(R Z4888 u76 76),Z1361,Z1361⟩,⟨(R u108 Z2224 108),(R Z5545 u93 93),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),(R Z6834 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z638,(R Z4316 u93 93),Z7503,Z638⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z5031,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨Z2433,Z5742,Z2433,Z2433⟩,⟨Z3441,(R Z6938 u16 16),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,Z7100,(R u65 Z25 65)⟩,⟨(R u84 Z902 84),Z4614,(R Z7736 u28 28),(R u84 Z902 84)⟩,⟨(R u117 Z1905 117),Z5319,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2656,(R Z6342 u16 16),Z2656,Z2656⟩⟩,⟨⟨Z270,(R Z3986 u76 76),Z7219,Z270⟩,⟨(R u7 Z1132 7),(R Z4792 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2064 120),(R Z5452 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2940 57),(R Z6749 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4192,(R Z7404 u16 16),Z440⟩,⟨Z1388,Z4935,Z1388,Z1388⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5580 u93 93),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3256,Z6860,Z3256,Z3256⟩⟩,⟨⟨Z683,(R (R Z4375 u93 93) u100 100),(R Z7568 u28 28),Z683⟩,⟨(R u65 Z1704 65),Z5198,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5805,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3501,(R Z6972 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7128 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z4655,(R Z7761 u28 28),(R u84 Z952 84)⟩,⟨(R Z1946 u46 46),(R Z5356 u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6510 u88 88),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4018 u76 76),(R Z7252 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z4819 u76 76) u93 93),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),Z5480,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6773,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4232,(R (R Z7438 u16 16) u88 88),(R Z490 u76 76)⟩,⟨Z1461,(R (R Z4967 u93 93) u100 100),Z1461,Z1461⟩,⟨(R Z2345 u125 125),(R Z5674 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,Z6887,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z716 7),(R Z4419 u93 93),Z7605,(R u7 Z716 7)⟩,⟨(R Z1759 u100 100),Z5221,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2515 57),Z5862,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3566,Z7001,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7151,Z88⟩,⟨(R (R u84 Z1021 84) u88 88),Z4708,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z1977,Z5381,Z1977,Z1977⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6646,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4054,Z7280,(R u71 Z331 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4853 u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2187,(R (R Z5522 u93 93) u100 100),Z2187,Z2187⟩,⟨(R u121 Z3046 121),(R Z6807 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4279,(R Z7467 u16 16),(R Z543 u76 76)⟩,⟨(R Z1578 u32 32),Z5004,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2404,(R Z5707 u100 100),Z2404,Z2404⟩,⟨Z3386,(R Z6906 u88 88),Z3386,Z3386⟩⟩,⟨⟨Z754,(R Z4510 u100 100),(R Z7642 u88 88),Z754⟩,⟨Z1789,(R Z5257 u100 100),Z1789,Z1789⟩,⟨(R u54 Z2573 54),Z6018,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3609,Z7041,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R Z7077 u16 16),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4583,(R Z7698 u88 88),(R u65 Z851 65)⟩,⟨Z1837,Z5290,Z1837,Z1837⟩,⟨Z2635,(R Z6194 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3885,(R Z7193 u16 16),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1092 54),(R Z4777 u76 76),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2023 71),(R Z5420 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2862 117),Z6736,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4092,Z7334,(R u1 Z398 1)⟩,⟨Z1369,(R Z4897 u76 76),Z1369,Z1369⟩,⟨Z2234,(R Z5553 u93 93),Z2234,Z2234⟩,⟨(R u126 Z3206 126),(R Z6842 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4334,Z7511,(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),Z5037,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2440,Z5762,Z2440,Z2440⟩,⟨Z3447,(R Z6943 u16 16),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,Z7106,(R u65 Z29 65)⟩,⟨Z915,Z4619,(R Z7743 u28 28),Z915⟩,⟨Z1919,(R (R Z5328 u93 93) u100 100),Z1919,Z1919⟩,⟨Z2660,Z6382,Z2660,Z2660⟩⟩,⟨⟨Z288,(R Z3992 u76 76),(R Z7228 u28 28),Z288⟩,⟨(R u7 Z1141 7),(R Z4798 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2076 120),Z5458,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2947 57),(R Z6754 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,(R Z4206 u100 100),(R Z7415 u16 16),Z456⟩,⟨Z1392,Z4944,Z1392,Z1392⟩,⟨Z2310,(R Z5656 u100 100),Z2310,Z2310⟩,⟨(R (R Z3260 u125 125) u128 128),Z6864,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z691,(R Z4384 u93 93),(R Z7582 u88 88),Z691⟩,⟨Z1723,Z5202,Z1723,Z1723⟩,⟨(R u108 Z2481 108),Z5817,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3517,Z6980,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R Z7132 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z1000 84),Z4672,Z7776,(R u84 Z1000 84)⟩,⟨Z1955,Z5363,Z1955,Z1955⟩,⟨(R u120 Z2697 120),(R Z6542 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4023 u76 76),Z7259,(R u71 Z318 71)⟩,⟨Z1235,(R (R Z4825 u76 76) u93 93),Z1235,Z1235⟩,⟨Z2136,Z5487,Z2136,Z2136⟩,⟨Z3018,(R (R Z6783 u16 16) u28 28),Z3018,Z3018⟩⟩,⟨⟨Z496,Z4248,(R (R Z7446 u16 16) u28 28),Z496⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4972 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z5680 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3353,(R Z6891 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R Z4478 u100 100),Z7613,(R u7 Z723 7)⟩,⟨Z1763,(R Z5227 u93 93),Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z5962,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z7010,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3841,Z7156,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4734 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),Z5388,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6713,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4059,(R Z7294 u16 16),(R u7 Z335 7)⟩,⟨Z1315,(R Z4860 u76 76),Z1315,Z1315⟩,⟨Z2209,(R (R Z5526 u93 93) u100 100),Z2209,Z2209⟩,⟨(R u121 Z3056 121),Z6812,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4288,(R Z7472 u16 16),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u96 Z1588 96),Z5010,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2409,Z5715,Z2409,Z2409⟩,⟨Z3417,Z6911,Z3417,Z3417⟩⟩,⟨⟨(R u96 Z798 96),Z4528,(R Z7649 u28 28),(R u96 Z798 96)⟩,⟨Z1805,Z5261,Z1805,Z1805⟩,⟨Z2589,Z6050,Z2589,Z2589⟩,⟨Z3620,Z7047,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R Z7084 u88 88),(R u1 Z17 1)⟩,⟨Z859,Z4590,(R Z7707 u88 88),Z859⟩,⟨Z1871,Z5297,Z1871,Z1871⟩,⟨Z2643,Z6270,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3939,(R Z7197 u16 16),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R Z4783 u76 76),Z1110,Z1110⟩,⟨Z2041,(R Z5429 u93 93),Z2041,Z2041⟩,⟨Z2868,Z6740,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z418 65),Z4100,(R Z7356 u28 28),(R u65 Z418 65)⟩,⟨Z1375,(R Z4923 u93 93),Z1375,Z1375⟩,⟨(R u108 Z2271 108),(R Z5565 u93 93),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3230,(R Z6847 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4347,(R Z7524 u28 28),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5046,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2446,Z5769,Z2446,Z2446⟩,⟨Z3456,Z6953,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,Z7110,(R u65 Z33 65)⟩,⟨(R Z940 u20 20),Z4628,(R Z7749 u28 28),(R Z940 u20 20)⟩,⟨Z1928,(R Z5333 u93 93),Z1928,Z1928⟩,⟨Z2664,Z6418,Z2664,Z2664⟩⟩,⟨⟨Z295,(R (R Z4002 u76 76) u100 100),(R (R Z7238 u28 28) u88 88),Z295⟩,⟨(R u7 Z1149 7),(R Z4807 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5465,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),Z6758,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z464,Z4214,(R Z7420 u16 16),Z464⟩,⟨(R u96 (R u84 Z1425 84) 96),Z4951,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5662 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3319,Z6872,Z3319,Z3319⟩⟩,⟨⟨Z696,(R Z4392 u93 93),(R Z7591 u28 28),Z696⟩,⟨Z1734,(R Z5208 u93 93),Z1734,Z1734⟩,⟨Z2489,Z5830,Z2489,Z2489⟩,⟨Z3524,(R Z6986 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,Z7138,(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),Z4686,Z7798,(R u84 Z1010 84)⟩,⟨Z1963,Z5367,Z1963,Z1963⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6574,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4030 u76 76),Z7267,(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R (R Z4842 u76 76) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5493,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3022 57),(R Z6787 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,(R Z4260 u93 93),(R (R Z7451 u16 16) u28 28),Z514⟩,⟨(R u126 Z1544 126),(R Z4991 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2388 126),(R Z5687 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z6895,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),(R Z4486 u100 100),Z7624,(R u71 Z739 71)⟩,⟨Z1768,(R Z5234 u93 93),Z1768,Z1768⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5982,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3579,Z7021,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,Z7170,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4743 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1995 7),Z5395,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6719,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4064,(R Z7298 u16 16),(R u7 Z341 7)⟩,⟨Z1336,(R Z4868 u76 76),Z1336,Z1336⟩,⟨(R Z2214 u44 44),(R Z5533 u93 93),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z3060 121),(R Z6818 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z609,Z4295,(R Z7481 u16 16),Z609⟩,⟨(R Z1605 u93 93),Z5019,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2415,Z5725,Z2415,Z2415⟩,⟨Z3425,Z6919,Z3425,Z3425⟩⟩,⟨⟨(R Z806 u76 76),Z4547,Z7661,(R Z806 u76 76)⟩,⟨(R Z1815 u100 100),Z5267,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2608 u118 118),(R Z6110 u16 16),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3642,(R Z7057 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7095,(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z4595,(R Z7716 u88 88),(R Z887 u20 20)⟩,⟨(R Z1897 u53 53),Z5305,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2649,(R Z6318 u16 16),Z2649,Z2649⟩⟩,⟨⟨Z247,(R Z3976 u76 76),(R Z7204 u88 88),Z247⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4788 u76 76),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2054 u56 56),(R Z5445 u100 100),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 (R (R Z2927 u88 88) u118 118) 120),Z6745,(R u120 (R (R Z2927 u88 88) u118 118) 120),(R u120 (R (R Z2927 u88 88) u118 118) 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4115,Z7370,(R u65 Z428 65)⟩,⟨Z1379,Z4929,Z1379,Z1379⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z5571 u93 93),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6853,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z679,Z4363,Z7541,Z679⟩,⟨(R u65 Z1698 65),Z5193,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2451,Z5777,Z2451,Z2451⟩,⟨Z3491,Z6965,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R Z7120 u88 88),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),Z4646,(R Z7754 u28 28),(R u84 Z945 84)⟩,⟨(R u54 Z1936 54),(R Z5352 u100 100),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2669,Z6470,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z304 7),(R Z4011 u76 76),(R Z7248 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R (R Z4815 u76 76) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z5472,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z6764 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z485,Z4220,(R Z7432 u16 16),Z485⟩,⟨(R u96 Z1433 96),Z4959,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2334,(R Z5670 u100 100),Z2334,Z2334⟩,⟨Z3325,Z6883,Z3325,Z3325⟩⟩,⟨⟨Z702,(R Z4403 u93 93),(R Z7596 u28 28),Z702⟩,⟨Z1746,Z5214,Z1746,Z1746⟩,⟨(R u108 Z2498 108),Z5842,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3547,(R Z6995 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z7145,(R u65 Z69 65)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4702,Z7810,(R (R u84 Z1017 84) u88 88)⟩,⟨(R Z1973 u118 118),Z5374,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2758 117),Z6610,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4043 u76 76),Z7273,(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z4849 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2166 108),Z5501,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3032 57),Z6794,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,Z4272,(R Z7461 u16 16),Z535⟩,⟨Z1564,(R Z4996 u100 100),Z1564,Z1564⟩,⟨(R u126 Z2394 126),(R Z5696 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,Z6900,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),(R Z4494 u100 100),(R Z7634 u88 88),(R u71 Z746 71)⟩,⟨Z1777,(R Z5250 u100 100),Z1777,Z1777⟩,⟨Z2563,Z5998,Z2563,Z2563⟩,⟨Z3595,Z7026,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,Z7180,(R Z162 u20 20)⟩,⟨Z1077,(R Z4768 u76 76),Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z5402,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6724,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4076 u100 100),Z7308,(R u71 Z364 71)⟩,⟨Z1341,(R Z4881 u76 76),Z1341,Z1341⟩,⟨(R u108 Z2220 108),(R Z5540 u93 93),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6829 u28 28) u88 88),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z623,Z4308,Z7494,Z623⟩,⟨(R u96 Z1644 96),Z5027,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2428,Z5732,Z2428,Z2428⟩,⟨Z3433,Z6926,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z823 1),Z4559,Z7676,(R u1 Z823 1)⟩,⟨Z1821,Z5271,Z1821,Z1821⟩,⟨Z2613,(R Z6126 u88 88),Z2613,Z2613⟩,⟨Z3649,(R Z7069 u16 16),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R Z7074 u16 16),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4570,(R (R Z7692 u28 28) u88 88),(R u65 Z845 65)⟩,⟨Z1830,Z5279,Z1830,Z1830⟩,⟨Z2632,Z6162,Z2632,Z2632⟩⟩,⟨⟨(R u84 Z179 84),Z3881,(R Z7189 u16 16),(R u84 Z179 84)⟩,⟨(R u54 Z1086 54),(R Z4774 u76 76),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2019 71),Z5411,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2858 120),(R Z6733 u16 16),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z387,Z4087,Z7326,Z387⟩,⟨(R Z1363 u28 28),(R Z4892 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2225 108),(R Z5550 u93 93),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3117 108),(R Z6839 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4322 u100 100),Z7505,(R Z646 u93 93)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5034,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨Z2435,Z5745,Z2435,Z2435⟩,⟨Z3443,(R Z6939 u16 16),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,Z7101,(R u65 Z26 65)⟩,⟨(R u84 Z903 84),Z4615,(R Z7738 u28 28),(R u84 Z903 84)⟩,⟨(R u117 Z1909 117),Z5321,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2657,(R Z6346 u16 16),Z2657,Z2657⟩⟩,⟨⟨Z285,(R Z3988 u76 76),Z7220,Z285⟩,⟨(R u7 Z1135 7),(R Z4793 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2070 120),(R Z5453 u100 100),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2941 57),Z6750,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z452,Z4196,(R Z7405 u16 16),Z452⟩,⟨Z1389,Z4936,Z1389,Z1389⟩,⟨Z2295,(R Z5586 u93 93),Z2295,Z2295⟩,⟨Z3257,Z6861,Z3257,Z3257⟩⟩,⟨⟨Z684,(R (R Z4376 u93 93) u100 100),Z7572,Z684⟩,⟨Z1706,Z5199,Z1706,Z1706⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z5809,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3503,Z6973,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R Z7129 u28 28),(R u1 Z42 1)⟩,⟨Z969,Z4666,(R Z7766 u28 28),Z969⟩,⟨Z1951,(R Z5357 u100 100),Z1951,Z1951⟩,⟨(R u120 Z2693 120),(R Z6514 u88 88),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4019 u76 76),(R Z7254 u28 28),(R u7 Z315 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4820 u76 76) u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2125 121),Z5481,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6779 u16 16),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z491,Z4235,(R (R Z7439 u16 16) u88 88),Z491⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4968 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),(R Z5675 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,Z6888,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),(R Z4470 u100 100),Z7607,(R u7 Z719 7)⟩,⟨(R Z1760 u100 100),(R (R Z5223 u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2535 121),Z5868,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z7003,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,Z7152,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4730,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R u7 Z1981 7),Z5382,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6654,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4055,Z7281,(R u71 Z332 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4854 u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2189,(R (R Z5523 u93 93) u100 100),Z2189,Z2189⟩,⟨(R u121 Z3047 121),(R Z6808 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4282,(R Z7468 u16 16),(R Z544 u76 76)⟩,⟨(R u96 Z1584 96),Z5005,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2405,Z5710,Z2405,Z2405⟩,⟨Z3388,(R Z6907 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u96 Z787 96),Z4518,(R Z7645 u28 28),(R u96 Z787 96)⟩,⟨Z1790,Z5258,Z1790,Z1790⟩,⟨Z2576,Z6022,Z2576,Z2576⟩,⟨Z3610,(R Z7043 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R Z7079 u16 16),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4584,(R Z7699 u88 88),(R u65 Z853 65)⟩,⟨(R Z1839 u44 44),Z5291,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2639,Z6202,Z2639,Z2639⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3895 u76 76),(R Z7194 u16 16),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1095 54),(R Z4778 u76 76),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2030,(R Z5423 u93 93),Z2030,Z2030⟩,⟨(R u117 Z2863 117),(R Z6737 u88 88),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4096,Z7337,(R u1 Z401 1)⟩,⟨Z1370,(R Z4903 u76 76),Z1370,Z1370⟩,⟨Z2235,(R Z5557 u93 93),Z2235,Z2235⟩,⟨(R u126 Z3209 126),(R Z6843 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4335,(R (R Z7512 u28 28) u88 88),(R Z651 u93 93)⟩,⟨(R u1 Z1672 1),Z5040,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2441,Z5766,Z2441,Z2441⟩,⟨Z3451,Z6947,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7107 u88 88),(R u65 Z30 65)⟩,⟨Z917,Z4620,(R Z7746 u28 28),Z917⟩,⟨Z1924,(R Z5329 u93 93),Z1924,Z1924⟩,⟨Z2661,Z6394,Z2661,Z2661⟩⟩,⟨⟨Z289,(R (R Z3994 u76 76) u93 93),Z7231,Z289⟩,⟨(R u7 Z1143 7),(R (R Z4799 u76 76) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u100 100),Z5459,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6755,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z458,(R Z4208 u100 100),(R Z7416 u16 16),Z458⟩,⟨Z1393,Z4945,Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5657 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6866,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z692,(R Z4387 u93 93),(R Z7588 u28 28),Z692⟩,⟨Z1724,Z5203,Z1724,Z1724⟩,⟨Z2484,Z5821,Z2484,Z2484⟩,⟨Z3519,Z6981,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R Z7134 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z4674,Z7777,(R u84 Z1004 84)⟩,⟨Z1957,Z5364,Z1957,Z1957⟩,⟨(R u120 (R u84 Z2699 84) 120),(R Z6550 u28 28),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4026 u76 76),Z7262,(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R (R Z4838 u76 76) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z5488,Z2145,Z2145⟩,⟨(R u57 Z3019 57),(R Z6784 u16 16),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z499,Z4255,(R (R Z7447 u16 16) u28 28),Z499⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z4973 u93 93),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2382 126),(R Z5681 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,Z6892,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),(R Z4480 u100 100),Z7615,(R u7 Z725 7)⟩,⟨(R Z1764 u100 100),(R Z5228 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5970 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3574,Z7011,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,Z7158,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1047 u53 53),(R (R Z4737 u76 76) u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1990 7),Z5389,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6714,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4060,(R Z7295 u16 16),(R u7 Z337 7)⟩,⟨Z1325,(R Z4862 u76 76),Z1325,Z1325⟩,⟨(R Z2210 u44 44),(R (R Z5530 u93 93) u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3057 121),Z6813,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4291,(R Z7474 u16 16),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u96 Z1589 96),Z5011,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2411,Z5716,Z2411,Z2411⟩,⟨Z3418,Z6912,Z3418,Z3418⟩⟩,⟨⟨Z799,Z4530,(R Z7650 u28 28),Z799⟩,⟨Z1808,Z5262,Z1808,Z1808⟩,⟨Z2596,(R Z6062 u28 28),Z2596,Z2596⟩,⟨Z3633,Z7048,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R Z7085 u28 28),(R u1 Z18 1)⟩,⟨Z864,Z4591,(R Z7710 u88 88),Z864⟩,⟨Z1893,Z5298,Z1893,Z1893⟩,⟨Z2645,(R Z6294 u16 16),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3947,(R Z7199 u16 16),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,(R Z4784 u76 76),Z1119,Z1119⟩,⟨Z2048,(R Z5430 u93 93),Z2048,Z2048⟩,⟨(R u120 Z2910 120),Z6741,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4102,(R Z7357 u28 28),(R u65 Z421 65)⟩,⟨Z1376,(R Z4925 u100 100),Z1376,Z1376⟩,⟨(R u108 Z2274 108),(R Z5566 u93 93),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3231,Z6848,Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4348,(R Z7526 u28 28),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5049,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2448,Z5772,Z2448,Z2448⟩,⟨Z3458,Z6959,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,Z7112,(R u65 Z34 65)⟩,⟨(R Z941 u20 20),Z4631,(R Z7751 u28 28),(R Z941 u20 20)⟩,⟨(R u54 Z1930 54),(R Z5334 u93 93),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2665,Z6426,Z2665,Z2665⟩⟩,⟨⟨Z296,(R Z4006 u76 76),(R Z7241 u88 88),Z296⟩,⟨(R u71 Z1167 71),(R Z4811 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z5466,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z6759,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z472,Z4215,(R Z7421 u16 16),Z472⟩,⟨(R u96 Z1427 96),(R Z4954 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2323,(R Z5664 u100 100),Z2323,Z2323⟩,⟨Z3321,Z6875,Z3321,Z3321⟩⟩,⟨⟨Z699,(R Z4396 u93 93),(R Z7592 u28 28),Z699⟩,⟨Z1735,(R Z5210 u100 100),Z1735,Z1735⟩,⟨(R u108 Z2491 108),Z5831,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3525,(R Z6987 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,Z7139,(R u65 Z66 65)⟩,⟨(R u84 Z1011 84),Z4687,Z7800,(R u84 Z1011 84)⟩,⟨Z1965,Z5368,Z1965,Z1965⟩,⟨(R u84 Z2707 84),Z6578,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4031 u76 76),Z7270,(R u71 Z324 71)⟩,⟨(R u121 Z1265 121),(R (R Z4843 u76 76) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5494,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),(R Z6788 u16 16),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z515,(R Z4266 u100 100),(R Z7454 u16 16),Z515⟩,⟨(R u126 Z1545 126),(R Z4993 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2390 126),(R Z5691 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z6896,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),(R Z4488 u100 100),Z7625,(R u71 Z740 71)⟩,⟨Z1770,(R Z5247 u100 100),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5986 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,Z7022,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7173 u16 16),Z141⟩,⟨(R u117 Z1062 117),(R Z4745 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1996 7),Z5396,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6720 u88 88),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4067 u93 93),(R Z7299 u16 16),(R u7 Z344 7)⟩,⟨Z1337,(R Z4876 u76 76),Z1337,Z1337⟩,⟨(R u108 Z2216 108),(R Z5534 u93 93),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3069,(R Z6819 u28 28),Z3069,Z3069⟩⟩,⟨⟨Z615,Z4296,(R Z7486 u16 16),Z615⟩,⟨(R u96 Z1633 96),Z5020,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2423,Z5726,Z2423,Z2423⟩,⟨Z3427,Z6920,Z3427,Z3427⟩⟩,⟨⟨Z811,Z4548,Z7667,Z811⟩,⟨(R Z1816 u100 100),Z5268,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2610,Z6114,Z2610,Z2610⟩,⟨Z3644,Z7061,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R Z7097 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z4596,(R Z7724 u88 88),(R u84 Z891 84)⟩,⟨(R u117 Z1900 117),Z5312,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2651,(R Z6322 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z267,(R Z3982 u76 76),Z7208,Z267⟩,⟨(R Z1127 u118 118),(R Z4789 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2055 u56 56),(R Z5446 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128),Z6746,(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4116,Z7372,(R u65 Z430 65)⟩,⟨Z1384,Z4930,Z1384,Z1384⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5575 u93 93),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R Z3237 u61 61),Z6856,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z680,Z4364,Z7547,Z680⟩,⟨(R u65 Z1700 65),(R Z5194 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2452,Z5778,Z2452,Z2452⟩,⟨Z3495,Z6969,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7121 u88 88),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z4648,(R Z7757 u28 28),(R u84 Z947 84)⟩,⟨Z1937,(R Z5353 u100 100),Z1937,Z1937⟩,⟨Z2674,(R (R Z6494 u28 28) u88 88),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z306 7),(R Z4012 u76 76),(R Z7249 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z4816 u76 76) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5473,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z6769 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4224,(R (R (R Z7434 u16 16) u28 28) u88 88),(R Z487 u76 76)⟩,⟨(R u84 Z1435 84),Z4960,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,(R Z5671 u100 100),Z2336,Z2336⟩,⟨Z3326,Z6884,Z3326,Z3326⟩⟩,⟨⟨Z703,(R Z4414 u93 93),Z7598,Z703⟩,⟨Z1755,Z5215,Z1755,Z1755⟩,⟨(R Z2504 u128 128),Z5845,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3550,(R Z6996 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,Z7146,(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u88 88),Z4703,Z7824,(R (R u84 Z1018 84) u88 88)⟩,⟨(R Z1974 u118 118),Z5375,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2761 117),Z6618,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4044 u76 76),Z7275,(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z4850 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2173 108),Z5502,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3033 57),(R Z6795 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z538,Z4274,(R Z7463 u16 16),Z538⟩,⟨Z1566,(R Z4997 u100 100),Z1566,Z1566⟩,⟨Z2401,(R Z5697 u100 100),Z2401,Z2401⟩,⟨Z3382,(R Z6902 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),(R Z4495 u100 100),(R Z7636 u88 88),(R u71 Z748 71)⟩,⟨Z1779,(R Z5251 u100 100),Z1779,Z1779⟩,⟨(R u54 Z2566 54),Z6002,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3596,Z7036,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z163,Z3866,Z7181,Z163⟩,⟨Z1079,(R Z4769 u76 76),Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z5403,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6725,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4078,(R Z7309 u88 88),(R u71 Z365 71)⟩,⟨Z1355,(R Z4882 u76 76),Z1355,Z1355⟩,⟨(R u108 Z2221 108),(R Z5541 u93 93),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6831 u88 88),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4310,Z7495,Z625⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5028,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2429,Z5737,Z2429,Z2429⟩,⟨Z3434,(R Z6933 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z825 1),Z4560,Z7677,(R u1 Z825 1)⟩,⟨Z1822,Z5272,Z1822,Z1822⟩,⟨Z2619,Z6138,Z2619,Z2619⟩,⟨Z3651,(R Z7070 u16 16),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R Z7075 u16 16),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4571,(R (R Z7694 u28 28) u88 88),(R u65 Z847 65)⟩,⟨Z1831,Z5285,Z1831,Z1831⟩,⟨Z2633,(R Z6174 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3882,(R (R Z7191 u16 16) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1088,(R Z4775 u76 76),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5417,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2859 120),Z6734,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4088,(R Z7332 u88 88),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z4893 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2226,(R Z5551 u93 93),Z2226,Z2226⟩,⟨(R Z3119 u128 128),(R Z6840 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z647,Z4330,Z7506,Z647⟩,⟨Z1659,Z5035,Z1659,Z1659⟩,⟨Z2437,Z5752,Z2437,Z2437⟩,⟨Z3445,(R Z6940 u16 16),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,Z7102,(R u65 Z27 65)⟩,⟨(R u84 Z905 84),Z4616,(R Z7741 u28 28),(R u84 Z905 84)⟩,⟨(R u117 Z1911 117),Z5325,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2658,(R Z6362 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z286,(R Z3990 u76 76),Z7221,Z286⟩,⟨(R u7 Z1137 7),(R Z4794 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z5454,Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z6751,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,(R Z4199 u93 93),(R Z7406 u16 16),Z453⟩,⟨Z1390,(R Z4940 u100 100),Z1390,Z1390⟩,⟨Z2306,(R Z5653 u100 100),Z2306,Z2306⟩,⟨(R (R Z3258 u125 125) u128 128),Z6862,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z689,(R Z4379 u93 93),(R (R Z7578 u28 28) u88 88),Z689⟩,⟨Z1712,Z5200,Z1712,Z1712⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5810,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3505,Z6975,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R Z7130 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),Z4667,Z7769,(R u84 Z998 84)⟩,⟨Z1952,(R Z5361 u100 100),Z1952,Z1952⟩,⟨Z2694,(R Z6526 u88 88),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z316 7),(R Z4020 u76 76),(R Z7256 u28 28),(R u7 Z316 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z4821 u76 76) u93 93),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2126 121),Z5482,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6780 u16 16),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4246,(R (R Z7441 u16 16) u88 88),(R Z492 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4969 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),(R Z5678 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,Z6889,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R Z4472 u100 100),Z7610,(R u7 Z720 7)⟩,⟨(R Z1761 u100 100),(R Z5224 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5954,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3569,Z7006,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,Z7153,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4731,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5383,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6662,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4056,Z7282,(R u71 Z333 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4857 u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2202,(R (R Z5524 u93 93) u100 100),Z2202,Z2202⟩,⟨(R u121 Z3048 121),Z6810,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z545,Z4283,(R Z7469 u16 16),Z545⟩,⟨(R u96 Z1585 96),Z5006,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2407,Z5711,Z2407,Z2407⟩,⟨Z3390,Z6909,Z3390,Z3390⟩⟩,⟨⟨Z788,Z4520,(R Z7646 u28 28),Z788⟩,⟨Z1791,Z5259,Z1791,Z1791⟩,⟨(R u54 Z2579 54),Z6026,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3611,Z7044,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R Z7080 u16 16),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4586,(R Z7702 u88 88),(R u65 Z854 65)⟩,⟨(R Z1840 u44 44),Z5292,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2640,Z6214,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3927 u100 100),(R Z7195 u16 16),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R Z4779 u76 76),Z1107,Z1107⟩,⟨Z2031,(R Z5424 u93 93),Z2031,Z2031⟩,⟨(R u117 Z2865 117),(R Z6738 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4098,(R Z7347 u88 88),(R u1 Z402 1)⟩,⟨Z1372,Z4921,Z1372,Z1372⟩,⟨Z2241,(R Z5559 u93 93),Z2241,Z2241⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6845 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z652,Z4340,(R Z7513 u88 88),Z652⟩,⟨(R u1 Z1674 1),Z5041,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2443,Z5767,Z2443,Z2443⟩,⟨Z3452,(R Z6949 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R Z7108 u28 28),(R u65 Z31 65)⟩,⟨Z932,Z4623,(R Z7747 u28 28),Z932⟩,⟨Z1925,(R Z5330 u93 93),Z1925,Z1925⟩,⟨Z2662,(R Z6406 u88 88),Z2662,Z2662⟩⟩,⟨⟨Z293,(R (R Z3995 u76 76) u93 93),Z7232,Z293⟩,⟨(R u7 Z1146 7),(R (R Z4801 u76 76) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5462,Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z6756,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,Z4210,(R Z7417 u16 16),Z459⟩,⟨(R u96 Z1421 96),Z4946,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5658 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3317,Z6867,Z3317,Z3317⟩⟩,⟨⟨Z693,(R Z4390 u93 93),(R Z7589 u28 28),Z693⟩,⟨Z1726,Z5206,Z1726,Z1726⟩,⟨(R u108 Z2485 108),Z5826,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3521,(R (R Z6982 u28 28) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R Z7135 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1005 84),Z4675,Z7780,(R u84 Z1005 84)⟩,⟨Z1959,Z5365,Z1959,Z1959⟩,⟨(R u84 Z2701 84),(R Z6562 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4027 u76 76),Z7265,(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R (R Z4840 u76 76) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5489,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z6785 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z500,Z4256,(R (R Z7448 u16 16) u28 28),Z500⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z4977 u93 93),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2384 126),(R Z5685 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,Z6893,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),(R Z4482 u100 100),Z7616,(R u71 Z733 71)⟩,⟨Z1765,(R Z5229 u93 93),Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z5974,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7016,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z7164,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z4739 u76 76) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1992 7),Z5390,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u54 (R Z2795 u53 53) 54) u56 56),(R Z6716 u16 16),(R (R u54 (R Z2795 u53 53) 54) u56 56),(R (R u54 (R Z2795 u53 53) 54) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4062,(R (R Z7296 u16 16) u88 88),(R u7 Z338 7)⟩,⟨Z1326,(R Z4866 u76 76),Z1326,Z1326⟩,⟨(R Z2212 u44 44),(R (R Z5531 u93 93) u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3058 121),Z6815,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4292,(R Z7476 u16 16),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1597,Z5013,Z1597,Z1597⟩,⟨Z2412,Z5717,Z2412,Z2412⟩,⟨Z3422,(R Z6917 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u96 Z800 96),Z4532,Z7654,(R u96 Z800 96)⟩,⟨(R Z1813 u100 100),Z5263,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2602,Z6078,Z2602,Z2602⟩,⟨Z3635,Z7051,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,Z7088,(R u65 Z19 65)⟩,⟨Z882,Z4592,(R Z7712 u88 88),Z882⟩,⟨(R Z1894 u53 53),Z5301,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2646,(R (R Z6306 u16 16) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3974 u76 76),(R Z7200 u16 16),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z4785 u76 76) u93 93),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2052,(R Z5443 u100 100),Z2052,Z2052⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z6742,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4103,(R Z7359 u28 28),(R u65 Z424 65)⟩,⟨Z1377,Z4926,Z1377,Z1377⟩,⟨(R u108 Z2280 108),(R Z5567 u93 93),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6849,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4351,(R Z7529 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5050,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2449,Z5773,Z2449,Z2449⟩,⟨Z3488,(R Z6961 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R (R Z7118 u28 28) u88 88),Z35⟩,⟨(R Z942 u20 20),Z4643,(R Z7752 u28 28),(R Z942 u20 20)⟩,⟨Z1931,(R Z5338 u93 93),Z1931,Z1931⟩,⟨Z2666,Z6430,Z2666,Z2666⟩⟩,⟨⟨Z297,(R Z4008 u76 76),(R Z7242 u88 88),Z297⟩,⟨(R u71 Z1169 71),(R Z4812 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),Z5467,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2956 121),Z6761,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z476,Z4216,(R Z7427 u16 16),Z476⟩,⟨(R u84 Z1429 84),Z4955,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2325,(R Z5665 u100 100),Z2325,Z2325⟩,⟨Z3322,Z6876,Z3322,Z3322⟩⟩,⟨⟨Z700,(R Z4399 u93 93),(R Z7594 u28 28),Z700⟩,⟨Z1738,Z5211,Z1738,Z1738⟩,⟨(R u108 Z2493 108),Z5837,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3545,(R Z6993 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,Z7140,(R u65 Z67 65)⟩,⟨(R u84 Z1012 84),Z4688,Z7801,(R u84 Z1012 84)⟩,⟨Z1968,Z5371,Z1968,Z1968⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6582,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4032 u76 76),Z7271,(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R (R Z4847 u76 76) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5497,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z6790 u16 16),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z517,(R Z4267 u100 100),(R Z7455 u16 16),Z517⟩,⟨(R u126 Z1546 126),(R Z4994 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2391 126),(R Z5692 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,Z6898,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),(R Z4490 u100 100),Z7630,(R u71 Z742 71)⟩,⟨Z1771,(R Z5248 u100 100),Z1771,Z1771⟩,⟨Z2560,(R Z5990 u28 28),Z2560,Z2560⟩,⟨Z3591,Z7024,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z156,Z3862,Z7176,Z156⟩,⟨(R Z1070 u93 93),(R Z4749 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1997 7),Z5397,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2850 u56 56),(R Z6721 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4068 u93 93),(R Z7300 u16 16),(R u71 Z361 71)⟩,⟨Z1339,(R Z4877 u76 76),Z1339,Z1339⟩,⟨(R u108 Z2217 108),(R Z5535 u93 93),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3071,Z6823,Z3071,Z3071⟩⟩,⟨⟨Z620,Z4306,Z7489,Z620⟩,⟨(R u96 Z1635 96),Z5021,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2425,Z5730,Z2425,Z2425⟩,⟨Z3428,(R Z6921 u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),Z4556,Z7673,(R u1 Z814 1)⟩,⟨Z1817,Z5269,Z1817,Z1817⟩,⟨(R Z2611 u118 118),Z6118,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3645,Z7062,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,Z7098,(R u65 Z23 65)⟩,⟨(R u84 Z894 84),Z4602,(R Z7734 u28 28),(R u84 Z894 84)⟩,⟨Z1902,(R Z5315 u100 100),Z1902,Z1902⟩,⟨Z2652,(R Z6330 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z268,(R Z3983 u76 76),Z7209,Z268⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4790 u76 76),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2058,(R Z5447 u100 100),Z2058,Z2058⟩,⟨(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128),Z6747,(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4120,Z7387,(R u65 Z431 65)⟩,⟨Z1385,Z4931,Z1385,Z1385⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5576 u93 93),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3254,Z6857,Z3254,Z3254⟩⟩,⟨⟨Z681,Z4366,Z7558,Z681⟩,⟨(R u65 Z1701 65),(R Z5196 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2453,Z5781,Z2453,Z2453⟩,⟨Z3498,Z6970,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R Z7122 u88 88),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),Z4650,(R Z7758 u28 28),(R u84 Z948 84)⟩,⟨(R u54 Z1940 54),(R Z5354 u100 100),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2680,(R Z6502 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z308 7),(R Z4014 u76 76),(R Z7250 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R Z4817 u76 76) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z5475,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6771,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4226,(R (R Z7436 u16 16) u88 88),(R Z488 u76 76)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z4964,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R Z2342 u125 125),(R Z5672 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,Z6885,Z3333,Z3333⟩⟩,⟨⟨Z704,(R Z4415 u93 93),Z7599,Z704⟩,⟨Z1756,Z5216,Z1756,Z1756⟩,⟨Z2507,Z5855,Z2507,Z2507⟩,⟨Z3563,(R Z6998 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,Z7147,(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u88 88),Z4704,Z7825,(R (R u84 Z1019 84) u88 88)⟩,⟨(R Z1975 u118 118),Z5376,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2764 117),Z6634,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4046 u76 76),Z7276,(R u71 Z329 71)⟩,⟨(R Z1282 u93 93),(R Z4851 u76 76),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2175 108),Z5508,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z3034 57),(R Z6796 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4275,(R Z7465 u16 16),(R Z540 u76 76)⟩,⟨(R Z1574 u32 32),(R Z5000 u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2402,(R Z5700 u100 100),Z2402,Z2402⟩,⟨Z3384,Z6903,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),(R Z4506 u100 100),(R Z7637 u88 88),(R u71 Z749 71)⟩,⟨Z1787,(R Z5252 u100 100),Z1787,Z1787⟩,⟨(R u54 Z2567 54),Z6006,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3606,Z7037,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,Z7182,(R Z164 u20 20)⟩,⟨(R u54 Z1080 54),(R (R Z4770 u76 76) u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2013 71),Z5406,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6726,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4082,Z7314,(R u71 Z367 71)⟩,⟨Z1358,(R Z4883 u76 76),Z1358,Z1358⟩,⟨(R u108 Z2222 108),(R Z5543 u93 93),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6832 u88 88),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z629,Z4311,(R Z7501 u88 88),Z629⟩,⟨(R (R u96 Z1655 96) u128 128),Z5029,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2430,Z5738,Z2430,Z2430⟩,⟨Z3437,(R Z6934 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z827 1),Z4562,(R (R Z7689 u28 28) u88 88),(R u1 Z827 1)⟩,⟨Z1824,Z5275,Z1824,Z1824⟩,⟨Z2620,Z6142,Z2620,Z2620⟩,⟨Z3654,(R (R Z7071 u16 16) u88 88),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37985 ok37985)
