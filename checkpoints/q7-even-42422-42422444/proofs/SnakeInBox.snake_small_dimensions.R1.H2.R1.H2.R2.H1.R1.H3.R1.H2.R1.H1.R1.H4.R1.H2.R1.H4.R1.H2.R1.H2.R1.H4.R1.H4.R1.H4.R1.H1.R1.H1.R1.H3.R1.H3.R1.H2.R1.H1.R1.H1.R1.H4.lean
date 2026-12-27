import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s41615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864774695634010119) (lf 909828290939273254) (lf 57349)) (node (lf 11611185315) (lf 8264961083723387158552) (lf 11611185315) (lf 11611185315)) (node (lf 1646787) (lf 8486466143189543338036) (lf 1646787) (lf 1646787)) (node (lf 62129856913489) (lf 7305604282303086018568) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 139271) (lf 900818886352863239) (lf 114361558171728) (lf 139271)) (node (lf 95119232770189) (lf 7379472334386467536924) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 1026920777712959542) (lf 14027448519) (lf 14027448519)) (node (lf 210014640652382) (lf 675616915825278988) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84023517438318590189256710) (lf 900825483422728199) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 1116978477548535836) (lf 12282405043) (lf 12282405043)) (node (lf 12691792317210438467608) (lf 1035933474257207360) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3391789) (lf 8191075027137100775446) (lf 3391789) (lf 3391789))) (node (node (lf 10805829787) (lf 1117015860944044039) (lf 10805829787) (lf 10805829787)) (node (lf 34638576050203) (lf 1035922479140929580) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616135) (lf 125351439925324) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342687) (lf 738678305724858400) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335435) (lf 1080947480969019403) (lf 91266445148198) (lf 1335435)) (node (lf 12282290339) (lf 7379562404179991855128) (lf 12282290339) (lf 12282290339)) (node (lf 127008023060679) (lf 1080962874132480052) (lf 127008023060679) (lf 127008023060679)) (node (lf 1085498367919390896) (lf 738665112659066888) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695879) (lf 1035926877187244043) (lf 104460584681534) (lf 1695879)) (node (lf 3288719399) (lf 8412526031313100505116) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 1080969471201902650) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3514795) (lf 6272640659568023879692) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 105560230330379) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163571364) (lf 1035913683316555804) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12913153249393488019486) (lf 1026926275271098432) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3359031) (lf 765694405930991638) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 136348770959466) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356211743) (lf 9150611975841031946284) (lf 35738356211743) (lf 35738356211743)) (node (lf 1108016365720846534) (lf 8855464093750886432854) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391851) (lf 855785095008075808) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 1008892087498440732) (lf 891806190613872682) (lf 1368199)) (node (lf 12416491657) (lf 9150485864056349065240) (lf 12416491657) (lf 12416491657)) (node (lf 57730333810761) (lf 8412580088802280210486) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121147495) (lf 792708307113869320) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 900819990092513334) (lf 1071971067906162768) (lf 9731940489)) (node (lf 16040452263) (lf 864776894657544220) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721043) (lf 136347495530554) (lf 52232775721043) (lf 52232775721043)) (node (lf 3260687) (lf 7674638245168773726220) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 1080973870792310856) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 7084369473998944649260) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288929) (lf 8265105225299742343240) (lf 6510288929) (lf 6510288929)) (node (lf 3522881) (lf 855766399552307222) (lf 3522881) (lf 3522881))) (node (node (lf 123705863938193) (lf 8855139800492854706200) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356162593) (lf 1008905279020417076) (lf 35738356162593) (lf 35738356162593)) (node (lf 13282196226605860044872) (lf 9150666047623862812768) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3539315) (lf 936836690403262496) (lf 3539315) (lf 3539315)))) (node (node (node (lf 352267) (lf 94567060308012) (lf 1071953475720118320) (lf 352267)) (node (lf 783720904639398026) (lf 1008889886529028120) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448843) (lf 1035927976699068470) (lf 5436448843) (lf 5436448843)) (node (lf 2039929) (lf 8191246156226359771144) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 105557411708939) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 864776897476165660) (lf 132504104607919) (lf 132504104607919)) (node (lf 135254830145734) (lf 1080990361923141690) (lf 135254830145734) (lf 135254830145734)) (node (lf 3244321) (lf 8781541968785162420236) (lf 3244321) (lf 3244321))) (node (node (lf 103914386186381) (lf 1035945571099918422) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526455) (lf 1116987273641410604) (lf 12953526455) (lf 12953526455)) (node (lf 15369789635) (lf 8855473093253559795784) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 828753601236353050) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 810731499703140376) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695649) (lf 7896107282434980642868) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584211023) (lf 7453115184498247565320) (lf 7584211023) (lf 7584211023)) (node (lf 3473791) (lf 792723701350400036) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548869) (lf 900803497686532120) (lf 101166210678822) (lf 548869)) (node (lf 12148121765) (lf 8855256894083166552088) (lf 12148121765) (lf 12148121765)) (node (lf 15302459586) (lf 8412724202890844700724) (lf 15302459586) (lf 15302459586)) (node (lf 1657386792662138960) (lf 6125039683181291503624) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647215) (lf 98965106819124) (lf 130854232637528) (lf 647215)) (node (lf 130304007577765) (lf 8412490002516081475612) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 8855473083357955145782) (lf 14966972619) (lf 14966972619)) (node (lf 17249018097) (lf 7010456379322219577356) (lf 17249018097) (lf 17249018097))) (node (node (lf 118207768879251) (lf 105558217064459) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388627) (lf 963856089278496796) (lf 12282388627) (lf 12282388627)) (node (lf 1818826) (lf 8265105220901695832128) (lf 1818826) (lf 1818826)) (node (lf 3178801) (lf 6493992586751244533782) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 1035953267681312868) (lf 10671579287) (lf 10671579287)) (node (lf 1414162721943142426) (lf 8265105209906579554348) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 56631493189671) (lf 1080990361923141708) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424613) (lf 747685504979615776) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597603) (lf 774704900767711243) (lf 828759099868315690) (lf 1597603)) (node (lf 15503646887) (lf 8412580072309605793816) (lf 15503646887) (lf 15503646887)) (node (lf 7896134315035445444742) (lf 100060658876470) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 974947) (lf 7305658325498614562824) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 98965375500340) (lf 909835982286176326) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 9150395794262824747036) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 1008916274136809530) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211529) (lf 8191102043237306908684) (lf 3211529) (lf 3211529))) (node (node (lf 1261056276323049494) (lf 1116998268757737483) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 34638307581975) (lf 1116978477548781596) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025162959) (lf 8855473088855513284672) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522871) (lf 792716004769005590) (lf 3522871) (lf 3522871))) (node (node (lf 87046200935750735069642768) (lf 6346382606463792283672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228341791) (lf 1116987273641803820) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365720617126) (lf 1080981565830152278) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539307) (lf 999900283084193824) (lf 3539307) (lf 3539307)))) (node (node (node (lf 79791760533807327459983364) (lf 1035913685262712860) (lf 891813893100847152) (lf 79791760533807327459983364)) (node (lf 96768164659336) (lf 1035911484024651800) (lf 96768164659336) (lf 96768164659336)) (node (lf 12101532535098593321030) (lf 9150449851752004452406) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 974935) (lf 936849886690279432) (lf 974935) (lf 974935))) (node (node (lf 10805715081) (lf 1008906381149601846) (lf 130849266532440) (lf 10805715081)) (node (lf 35737416605713) (lf 1008892084880883740) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775720983) (lf 1080981565829988410) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 909828289194442764) (lf 3211543) (lf 3211543))) (node (node (lf 10537361555) (lf 125353386082380) (lf 10537361555) (lf 10537361555)) (node (lf 135802505322663) (lf 8412535047308448284716) (lf 135802505322663) (lf 135802505322663)) (node (lf 141302345375905) (lf 8855401035659521736776) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227975) (lf 891795196571336726) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454617) (lf 774702702684110872) (lf 123708011454617) (lf 123708011454617)) (node (lf 175926222913568) (lf 1080962874132086836) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545428901930) (lf 1080989262411546724) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424633) (lf 1071944679627096096) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1400971) (lf 1008900883591462956) (lf 999903583229689918) (lf 1400971)) (node (lf 1417261) (lf 1026904285038542872) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 8265105215404137693238) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 206716307046488) (lf 936823495189987336) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12147990675) (lf 117656804573242) (lf 12147990675) (lf 12147990675)) (node (lf 106114751766673) (lf 7896107269240841109532) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553853078) (lf 1117024657037197370) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195173) (lf 1071933684510818316) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413228684) (lf 1080981565829988363) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622839) (lf 8412580083304722071596) (lf 16711622839) (lf 16711622839)) (node (lf 1035953273856082082) (lf 9150666034429723279432) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424599) (lf 828759098794573850) (lf 3424599) (lf 3424599))) (node (node (lf 15235063971) (lf 7896017195049270280216) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 900818888634728500) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927759) (lf 6051207670890045292552) (lf 7449927759) (lf 7449927759)) (node (lf 123154362793995) (lf 855774095059959844) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548875) (lf 1008889885857349643) (lf 8191210143922015158310) (lf 548875)) (node (lf 1026919682631049378) (lf 83567984459800) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98530627489893313900199942) (lf 9150593965840568942644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192107217) (lf 7305631303900850290696) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302673) (lf 1008905279020367879) (lf 891817185730150462) (lf 1302673)) (node (lf 6936768500368374268044) (lf 9150359765465805717532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 9150666024534118629430) (lf 16040845519) (lf 16040845519)) (node (lf 17248952513) (lf 6051252709085342334988) (lf 17248952513) (lf 17248952513))) (node (node (lf 118209782145171) (lf 963875882702389312) (lf 118209782145171) (lf 118209782145171)) (node (lf 20669964338) (lf 8486511165991677591580) (lf 20669964338) (lf 20669964338)) (node (lf 794701) (lf 8855401031261475225664) (lf 794701) (lf 794701)) (node (lf 3309873) (lf 828753600967917590) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 1117018060974129252) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 9150548925446248644652) (lf 12685058221) (lf 12685058221)) (node (lf 108203214755541699262988326) (lf 1117024657037197388) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408231) (lf 7010528447911373914144) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483134469) (lf 819740903148535836) (lf 855785095679164458) (lf 2483134469)) (node (lf 11879637157) (lf 9150449835259330035736) (lf 11879637157) (lf 11879637157)) (node (lf 8486466157489704943750) (lf 1035927976698921014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 679987) (lf 8781397851398063046664) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 1080962875944468532) (lf 999907975236354118) (lf 3288473613)) (node (lf 7449600047) (lf 819740899189112860) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 1080973869248479290) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326217) (lf 7453250294686092181516) (lf 3326217) (lf 3326217))) (node (node (lf 10268893321) (lf 963880280480464968) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578646) (lf 7896017206044386557996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008928926440472734) (lf 9150666030031676768320) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473723) (lf 936849887629803542) (lf 3473723) (lf 3473723))) (node (node (lf 106113677910173) (lf 7084252369413516525592) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372703) (lf 8264961099116549947444) (lf 106115691372703) (lf 106115691372703)) (node (lf 66528037642343) (lf 1026943867457142880) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408241) (lf 7674701306558673305632) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10268844169) (lf 1080949679992307723) (lf 101166881767472) (lf 10268844169)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 8412616117599299239990) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986667575) (lf 1071957875511640072) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071633) (lf 1035927978913873974) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 1080949679992553500) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 123152416636986) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 7305766414088694906892) (lf 3326231) (lf 3326231))) (node (node (lf 2214830107) (lf 131950455947340) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361651925142) (lf 9150404810258172526636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564843680) (lf 1008916274808094792) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408201) (lf 999881586957287446) (lf 3408201) (lf 3408201))) (node (node (lf 8265006124671624773784) (lf 7895981166252251250712) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691389089) (lf 7896071253637961613364) (lf 106115691389089) (lf 106115691389089)) (node (lf 16175177901) (lf 1117019159479009382) (lf 16175177901) (lf 16175177901)) (node (lf 3539321) (lf 828755800930730020) (lf 3539321) (lf 3539321)))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641295879) (lf 108863999901766) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8855473066865280729112) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 8855401025763917086774) (lf 6376005711) (lf 6376005711)) (node (lf 140754200477880) (lf 74773770731528) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1286297) (lf 125353654517818) (lf 1286297) (lf 1286297)) (node (lf 16174686353) (lf 900805694495195164) (lf 16174686353) (lf 16174686353)) (node (lf 66526426882121) (lf 8412616123096857378880) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227943) (lf 693636811892932630) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 1026943869403299936) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184565) (lf 8265042159511796252716) (lf 136902151184565) (lf 136902151184565)) (node (lf 195719848542244) (lf 1080981565829988428) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277145) (lf 101165405372442) (lf 3277145) (lf 3277145))) (node (node (lf 12013887651) (lf 810731502924365848) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1008905279020564532) (lf 1597507) (lf 1597507)) (node (lf 132507192058031) (lf 828744803935240200) (lf 132507192058031) (lf 132507192058031)) (node (lf 810731504870522904) (lf 936838888352776228) (lf 810731504870522904) (lf 810731504870522904))))) (node (node (node (node (lf 1204359) (lf 1026904284635267083) (lf 8191246172719034187814) (lf 1204359)) (node (lf 10847144912192639614982) (lf 1035911484024504344) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118210990497987) (lf 9150611980239078457396) (lf 118210990497987) (lf 118210990497987)) (node (lf 132507057660081) (lf 8781370829800298774536) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433739) (lf 1026919680147488820) (lf 909831584239665214) (lf 1433739)) (node (lf 8707709974640019669132) (lf 7379508363183486566428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418185) (lf 1008911876090232890) (lf 62127843418185) (lf 62127843418185)) (node (lf 3219847) (lf 7010501415318493364236) (lf 3219847) (lf 3219847))) (node (node (lf 7896026202252887867526) (lf 1026926277217255488) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170917) (lf 8486529180390187106332) (lf 12148170917) (lf 12148170917)) (node (lf 1826911) (lf 1008911876761583680) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 8191102048734865047574) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293663) (lf 1117019160485757030) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 135805726941383) (lf 8855446079352376918102) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178857) (lf 7674638256163890004000) (lf 3178857) (lf 3178857)))) (node (node (node (lf 319495) (lf 900805696441352220) (lf 1071957877793341482) (lf 319495)) (node (lf 11879637129) (lf 8412616101106624823320) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859763) (lf 765686709349597192) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 100064618299446) (lf 8781650087062056714310) (lf 5435957257)) (node (lf 11745452199) (lf 8486322014807327686684) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 125351037075514) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326221) (lf 828759097855049740) (lf 3326221) (lf 3326221))) (node (node (lf 10805780617) (lf 1008916277022687304) (lf 10805780617) (lf 10805780617)) (node (lf 101717107957911) (lf 810742498040643628) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338081) (lf 1035937872303718472) (lf 6510338081) (lf 6510338081)) (node (lf 3375425) (lf 1071957876451164182) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454623) (lf 8264843990133075312664) (lf 123708011454623) (lf 123708011454623)) (node (lf 105565935485086) (lf 8855256909476329340980) (lf 105565935485086) (lf 105565935485086)) (node (lf 62129454227529) (lf 8855473106447699329120) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539313) (lf 891800693055733792) (lf 3539313) (lf 3539313)))) (node (node (node (lf 900803498022609030) (lf 819749693805658123) (lf 891809489148756016) (lf 900803498022609030)) (node (lf 90067113590792198824411146) (lf 8855401009271242670104) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829174317131) (lf 9150485880549023481910) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781975) (lf 855758702970912776) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 1116992771199516679) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 7896071240443822080028) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215052822) (lf 125351439925306) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195163) (lf 8781505939988143390732) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 1008923973335646294) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288719541) (lf 1008900880973905964) (lf 106115288719541) (lf 106115288719541)) (node (lf 7181475939) (lf 1026930673317609544) (lf 7181475939) (lf 7181475939)) (node (lf 3375437) (lf 1071939182069088278) (lf 3375437) (lf 3375437))) (node (node (lf 1335331) (lf 774702705905336344) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 864790091615698996) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129856929895) (lf 6051162634893771505672) (lf 62129856929895) (lf 62129856929895)) (node (lf 3359103) (lf 828759099465662500) (lf 3359103) (lf 3359103)))) (node (node (node (lf 774704907479523466) (lf 819754097288069172) (lf 936859785516154954) (lf 774704907479523466)) (node (lf 97318390292645) (lf 9150666008041444212760) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1008906379203444790) (lf 6375989319) (lf 6375989319)) (node (lf 2105533) (lf 6051207673089068548108) (lf 2105533) (lf 2105533))) (node (node (lf 1237015) (lf 136347495383047) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 1026906483658948636) (lf 3691421747) (lf 3691421747)) (node (lf 53332287234073) (lf 9150485886046581620800) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162411) (lf 828750302432985110) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 1035951066443415563) (lf 6375596059) (lf 6375596059)) (node (lf 16711688377) (lf 9150485875051465343020) (lf 16711688377) (lf 16711688377)) (node (lf 15369789605) (lf 123152416637004) (lf 15369789605) (lf 15369789605)) (node (lf 3211615) (lf 891797395594592282) (lf 3211615) (lf 3211615))) (node (node (lf 29140078338083) (lf 7084369463003828371480) (lf 29140078338083) (lf 29140078338083)) (node (lf 1859779) (lf 1080962874132234292) (lf 1859779) (lf 1859779)) (node (lf 131957436039342) (lf 675614716802023432) (lf 131957436039342) (lf 131957436039342)) (node (lf 83566776221703) (lf 828759099599880230) (lf 83566776221703) (lf 83566776221703)))))) (node (node (node (node (node (lf 90117) (lf 864774700399067160) (lf 936849888703545382) (lf 90117)) (node (lf 12148056227) (lf 8412535036313332006936) (lf 12148056227) (lf 12148056227)) (node (lf 15369576643) (lf 963869283418030132) (lf 15369576643) (lf 15369576643)) (node (lf 62129856913457) (lf 693629115311538184) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253963) (lf 900818890580885556) (lf 1071971072872398928) (lf 253963)) (node (lf 130303739125925) (lf 774704902915325980) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 8855464076158700388406) (lf 14966989007) (lf 14966989007)) (node (lf 210014640652350) (lf 8781325796003048243212) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84023517546408279848181766) (lf 900825487650652224) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170915) (lf 8265105201110486532124) (lf 12148170915) (lf 12148170915)) (node (lf 12691900403601495359512) (lf 105560230428736) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3440941) (lf 720658410730946582) (lf 3440941) (lf 3440941))) (node (node (lf 10805829783) (lf 1117015861950873696) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371814629418) (lf 94565114150956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029942616103) (lf 1080989262411497548) (lf 61029942616103) (lf 61029942616103)) (node (lf 3514795) (lf 738678306798600224) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 1116976279532273688) (lf 1071947978161979430) (lf 1597579)) (node (lf 15503515811) (lf 864774696439644184) (lf 15503515811) (lf 15503515811)) (node (lf 118211393151171) (lf 1116991671688314932) (lf 118211393151171) (lf 118211393151171)) (node (lf 9445818464107209818288) (lf 6272640657369000624136) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1433759) (lf 98963160465415) (lf 1071961172301512766) (lf 1433759)) (node (lf 4228259887) (lf 8486313007608072929308) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461164236816) (lf 1116998268757737530) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233367) (lf 1080969472745799744) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 8855473069064303984668) (lf 1499191) (lf 1499191)) (node (lf 15101321431) (lf 8855464081656258527296) (lf 15101321431) (lf 15101321431)) (node (lf 3408183) (lf 765694407004733462) (lf 3408183) (lf 3408183))) (node (node (lf 35736342700049) (lf 1117024657037197319) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362592311) (lf 1035922479409578028) (lf 4362592311) (lf 4362592311)) (node (lf 1108016365720846502) (lf 1035945569153761366) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441003) (lf 891813892027105312) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1630343) (lf 1008892084880637963) (lf 891806191687614506) (lf 1630343)) (node (lf 12416589961) (lf 963853888912982040) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852041) (lf 8486367065097252634678) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147479) (lf 792708308187611144) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 900819990360948790) (lf 999913473465630800) (lf 10805715085)) (node (lf 16040583343) (lf 900805692213379100) (lf 16040583343) (lf 16040583343)) (node (lf 48934106587207) (lf 1008923970718318650) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293455) (lf 792710506137124876) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 1117002667811340360) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 7379517379178834346028) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287299617) (lf 8412679177889687191624) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 8781505945485701529622) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454621) (lf 9150287705672744402968) (lf 123708011454621) (lf 123708011454621)) (node (lf 175926223028272) (lf 1026919677798334516) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 1035953265735155812) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 8781587015776552484896) (lf 3252619) (lf 3252619)))) (node (node (node (lf 614411) (lf 94563100622859) (lf 891817192172601406) (lf 614411)) (node (lf 95669055742090) (lf 8855446045267516456984) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388921869) (lf 100062672289846) (lf 44535388921869) (lf 44535388921869)) (node (lf 1693419988264484952) (lf 891787499989942280) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013723795) (lf 109960223064122) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 8855301932278463594524) (lf 12953460909) (lf 12953460909)) (node (lf 122060220711062) (lf 1117019159478976570) (lf 122060220711062) (lf 122060220711062)) (node (lf 3277089) (lf 909804096448970764) (lf 3277089) (lf 3277089))) (node (node (lf 10805813389) (lf 1035945571368353878) (lf 10805813389) (lf 10805813389)) (node (lf 106115288719513) (lf 7379562415175108132908) (lf 106115288719513) (lf 106115288719513)) (node (lf 15369789603) (lf 9150620998433449492552) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 828755800259641370) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 7084360455804573614104) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 8265042163909842763828) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584210991) (lf 630578720528236552) (lf 7584210991) (lf 7584210991)) (node (lf 3506559) (lf 855785095276511268) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286727) (lf 83571944030232) (lf 1071957877524906022) (lf 286727)) (node (lf 15369347237) (lf 9150404799263056248856) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 8486511179185817124916) (lf 1630279) (lf 1630279)) (node (lf 1657386792662138928) (lf 6493974564656153624584) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81605370723245044590002182) (lf 98961147199499) (lf 122058139566174) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 8486276978811053899804) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 9150620988537844842550) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 7453178237092054122508) (lf 17249018081) (lf 17249018081))) (node (node (lf 100615985504407) (lf 963875879145439239) (lf 100615985504407) (lf 100615985504407)) (node (lf 819754100241744018) (lf 8855401011470265925660) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1818778) (lf 8412679173491640680512) (lf 1818778) (lf 1818778)) (node (lf 3211569) (lf 7305649325995941199894) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 125351439925259) (lf 12819095707) (lf 12819095707)) (node (lf 12953559221) (lf 8412679162496524402732) (lf 12953559221) (lf 12953559221)) (node (lf 61029808136231) (lf 1117019159478976588) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 8191102054232423186464) (lf 3457381) (lf 3457381)))) (node (node (node (lf 873787397950750854) (lf 774704907143184412) (lf 7305703380186586021930) (lf 873787397950750854)) (node (lf 127005875298467) (lf 8486367048604578218008) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 963870381587251254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974899) (lf 747672310840082440) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1080962874132037639) (lf 936857580050448454) (lf 1187857)) (node (lf 7449468971) (lf 819740897981153308) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353737) (lf 1026930672914726970) (lf 132506252353737) (lf 132506252353737)) (node (lf 3227913) (lf 828755799320117260) (lf 3227913) (lf 3227913))) (node (node (lf 10330573015638421454856) (lf 1116998270033264704) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 65424633159703) (lf 9150666010240467468316) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025162911) (lf 9150620994035402981440) (lf 123710025162911) (lf 123710025162911)) (node (lf 3359035) (lf 855785094336987158) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919820304) (lf 6641530511643681980440) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4228309039) (lf 9150666019036560490540) (lf 4228309039) (lf 4228309039)) (node (lf 62129454243941) (lf 1117010363385987158) (lf 62129454243941) (lf 62129454243941)) (node (lf 3285391) (lf 101165808025632) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 1035913683047514123) (lf 936849889374634032) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 83569997873176) (lf 101166211170440) (lf 101166211170440)) (node (lf 12101532530700077023240) (lf 900819986133090358) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 974903) (lf 101164197281800) (lf 974903) (lf 974903))) (node (node (lf 11879456905) (lf 1008906378532012043) (lf 1071978764487688286) (lf 11879456905)) (node (lf 62126769446957) (lf 1026906483658801180) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 1117010363385823290) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 101164465717260) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 126452897726540) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 135802505322647) (lf 8486322023603420708908) (lf 135802505322647) (lf 135802505322647)) (node (lf 140752589668560) (lf 9150548940839411433544) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260743) (lf 8781541974282720559126) (lf 3260743) (lf 3260743))) (node (node (lf 123708011454609) (lf 7084324427007554584600) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421881) (lf 1116991671687921716) (lf 106115691421881) (lf 106115691421881)) (node (lf 1630361895557480490) (lf 1117018059967381604) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3449251) (lf 999887085186564128) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1663115) (lf 1008900880973791243) (lf 104465953521726) (lf 1663115)) (node (lf 26941055131685) (lf 8855464059666025971736) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 8412679167994082541622) (lf 1695823) (lf 1695823)) (node (lf 141303956299961) (lf 936823496263729160) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1286291) (lf 117653516009483) (lf 1286291) (lf 1286291)) (node (lf 132504104607917) (lf 8265042150715703230492) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348809) (lf 900825483691229248) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227941) (lf 8781650055176219508748) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 1117010363385823239) (lf 1302559) (lf 1302559)) (node (lf 136901614297241) (lf 9150449846254446313516) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876069) (lf 1008923970718318668) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 855785094605422618) (lf 3490135) (lf 3490135))) (node (node (lf 11476983971) (lf 8264952076524132401176) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933595480224) (lf 8855337974269622157364) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449927727) (lf 6124994647185017716744) (lf 7449927727) (lf 7449927727)) (node (lf 702645113813434392) (lf 855774096133701668) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 286739) (lf 1008889888743620632) (lf 855775195645329446) (lf 286739)) (node (lf 1368103) (lf 963853888912834584) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8486529193584326639668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141303419363537) (lf 720650713075810312) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1433745) (lf 1008905281637974068) (lf 8191246185913173721150) (lf 1433745)) (node (lf 8707709976289488486564) (lf 6715425576528734748700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 900825483422728250) (lf 1712209) (lf 1712209)) (node (lf 17248821441) (lf 6493974566855176880140) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782210711) (lf 1008911876090232839) (lf 118209782210711) (lf 118209782210711)) (node (lf 169328347856932) (lf 1008892085552283676) (lf 169328347856932) (lf 169328347856932)) (node (lf 794653) (lf 9150548936441364922432) (lf 794653) (lf 794653)) (node (lf 3326257) (lf 7010510428015306260502) (lf 3326257) (lf 3326257))) (node (node (lf 14966841503) (lf 1117018059967332363) (lf 14966841503) (lf 14966841503)) (node (lf 12685058205) (lf 8412724198492798189612) (lf 12685058205) (lf 12685058205)) (node (lf 131407143526599) (lf 8412724221582542372950) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424615) (lf 765699904562872352) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1105927) (lf 85765799510027) (lf 936849888971980842) (lf 1105927)) (node (lf 12416508069) (lf 900803493458673688) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 100062672142390) (lf 1646665) (lf 1646665)) (node (lf 1666396739890462770) (lf 6494019600652427411464) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957261) (lf 1116991672695062580) (lf 108858631192646) (lf 5435957261)) (node (lf 11879702699) (lf 7896026204447548293148) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670280) (lf 1117002666804314170) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3195149) (lf 765688908372852748) (lf 3195149) (lf 3195149))) (node (node (lf 12416393367) (lf 963880277192015883) (lf 12416393367) (lf 12416393367)) (node (lf 11437512780695877238806) (lf 8264952087519248678956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 963880277192048712) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 101165136805910) (lf 3522875) (lf 3522875))) (node (node (lf 123705863954589) (lf 7379400274593406222360) (lf 123705863954589) (lf 123705863954589)) (node (lf 864796144030826654) (lf 8412535051706494795828) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 62129454243913) (lf 8855464099248444571744) (lf 62129454243913) (lf 62129454243913)) (node (lf 3441009) (lf 855771896036704288) (lf 3441009) (lf 3441009)))) (node (node (node (lf 110511187435657) (lf 1116978478555529244) (lf 1071957878195994672) (lf 110511187435657)) (node (lf 58827831877675) (lf 8412679151501408124952) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399305) (lf 8486403093894271664182) (lf 14027399305) (lf 14027399305)) (node (lf 16712130791) (lf 7305766411889671651336) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1035927976698888203) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 1116978477548388380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 1080987063388209210) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408153) (lf 7453340366678639755276) (lf 3408153) (lf 3408153))) (node (node (lf 2214830093) (lf 131948912148491) (lf 2214830093) (lf 2214830093)) (node (lf 9076626847213796245654) (lf 864785690750566444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589553824) (lf 8855446071655795523656) (lf 140752589553824) (lf 140752589553824)) (node (lf 3457353) (lf 82470352125974) (lf 3457353) (lf 3457353))) (node (node (lf 8265006124671624773776) (lf 8264916047727113371672) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691323553) (lf 8265006135112823734324) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676909) (lf 9150666050922397696102) (lf 15906676909) (lf 15906676909)) (node (lf 3187075) (lf 7305676355290286866468) (lf 3187075) (lf 3187075)))) (node (node (node (lf 81000833945388945089052676) (lf 1116987274648551468) (lf 999907981276201030) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 9150620972045170425880) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 9150548930943806783542) (lf 7449747535) (lf 7449747535)) (node (lf 16712122552) (lf 1071931485487562760) (lf 16712122552) (lf 16712122552))) (node (node (lf 1482905) (lf 126450682773515) (lf 1482905) (lf 1482905)) (node (lf 132504104607889) (lf 8855337961075482624028) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106505241) (lf 8486403099391829803072) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260711) (lf 6051252714582900473878) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 1026943867054456843) (lf 6375612447) (lf 6375612447)) (node (lf 12416622745) (lf 8412616112101741101100) (lf 12416622745) (lf 12416622745)) (node (lf 195720049893412) (lf 1117010363385823308) (lf 195720049893412) (lf 195720049893412)) (node (lf 3342681) (lf 7453340374375221149722) (lf 3342681) (lf 3342681))) (node (node (lf 15235113123) (lf 8855247886883911794712) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 1026919677798481972) (lf 5033746499) (lf 5033746499)) (node (lf 131957436235982) (lf 7010438362724686807048) (lf 131957436235982) (lf 131957436235982)) (node (lf 810731499300257803) (lf 90166933520420) (lf 810731499300257803) (lf 810731499300257803))))) (node (node (node (node (lf 1335431) (lf 1035911486239457304) (lf 891803992664358950) (lf 1335431)) (node (lf 10847144912193109417990) (lf 83569997725720) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007083520195) (lf 1035926877456089140) (lf 127007083520195) (lf 127007083520195)) (node (lf 141303419117745) (lf 6272631650169745866760) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1695883) (lf 1026919677798285323) (lf 936853182003937342) (lf 1695883)) (node (lf 8707709976289488437388) (lf 810733699934355484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192781) (lf 1026926274868150330) (lf 62128917192781) (lf 62128917192781)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551489900678) (lf 1035933476472012864) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447589) (lf 1026906484061798428) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510338135) (lf 8855446067257749012544) (lf 6510338135) (lf 6510338135)) (node (lf 3473717) (lf 747680008495218710) (lf 3473717) (lf 3473717))) (node (node (lf 35736342732825) (lf 131948912394247) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356244535) (lf 8486529189186280128556) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726941351) (lf 9150593984532266614870) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309929) (lf 792721501253402656) (lf 3309929) (lf 3309929)))) (node (node (node (lf 581639) (lf 85770967285788) (lf 855777393594843178) (lf 581639)) (node (lf 12416508041) (lf 8486403077401597247512) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745223) (lf 864791189114060854) (lf 57730333745223) (lf 57730333745223)) (node (lf 16510632114) (lf 765686710423339016) (lf 16510632114) (lf 16510632114))) (node (node (lf 3288604689) (lf 100059450884107) (lf 1071965570348154950) (lf 3288604689)) (node (lf 12819226795) (lf 819740901202378780) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906933904) (lf 126450682921018) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162383) (lf 7010555458514021908492) (lf 3162383) (lf 3162383))) (node (node (lf 12416458905) (lf 1026930675263766600) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091751) (lf 8855247897879028072492) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018385) (lf 109958276939848) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408193) (lf 7305766419586253045782) (lf 3408193) (lf 3408193))) (node (node (lf 106113677893785) (lf 8412417942723020161048) (lf 106113677893785) (lf 106113677893785)) (node (lf 864796144030826654) (lf 9150404814656219037748) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66527500738633) (lf 9150621011627589025888) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 8191246169420499304480) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1138699) (lf 94561892663307) (lf 891809490222497840) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 9150548914451132366872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175202411205714526218) (lf 963870381587398710) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16577781943) (lf 8781505937789120135176) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237139) (lf 1116992772206690358) (lf 1237139) (lf 1237139)) (node (lf 132503030849709) (lf 8265006121918684200988) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068487) (lf 1080989262411497530) (lf 135804653068487) (lf 135804653068487)) (node (lf 3440925) (lf 891789697939456012) (lf 3440925) (lf 3440925))) (node (node (lf 103914654638235) (lf 1026938371845161046) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416639157) (lf 1035922479140782124) (lf 12416639157) (lf 12416639157)) (node (lf 6778806339) (lf 8855464086054305038408) (lf 6778806339) (lf 6778806339)) (node (lf 3440973) (lf 6051252716781923729434) (lf 3440973) (lf 3440973))) (node (node (lf 2617548835) (lf 8855211858086892765208) (lf 2617548835) (lf 2617548835)) (node (lf 106115557105825) (lf 8855301945472603127860) (lf 106115557105825) (lf 106115557105825)) (node (lf 7584211051) (lf 6272523563778688778248) (lf 7584211051) (lf 7584211051)) (node (lf 3383707) (lf 7010555471708161441828) (lf 3383707) (lf 3383707)))) (node (node (node (lf 85771571798154) (lf 819754091852234763) (lf 111063023157322) (lf 85771571798154)) (node (lf 103915728511147) (lf 6715389547731715719196) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 8855446061760190873654) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 6272568601973985820684) (lf 1941693) (lf 1941693))) (node (node (lf 47832447000599) (lf 136348502523962) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 1035913683047907356) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769369) (lf 963875879145537600) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195179) (lf 7010483406417541988374) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 123152416636939) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184537) (lf 963864884029259820) (lf 136902151184537) (lf 136902151184537)) (node (lf 15906676901) (lf 1080987063388209228) (lf 15906676901) (lf 15906676901)) (node (lf 3244383) (lf 84669375381530) (lf 3244383) (lf 3244383))) (node (node (lf 55528894341157) (lf 7379517368183718068248) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1116991671688069172) (lf 13624729795) (lf 13624729795)) (node (lf 1080995317645164718) (lf 8191029983444245594120) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 83571943882776) (lf 792724799788285990) (lf 83571943882776) (lf 83571943882776)))))) (node (node (node (node (node (lf 155653) (lf 864774695634010123) (lf 101166210547750) (lf 155653)) (node (lf 15369281699) (lf 8486322012608304431128) (lf 15369281699) (lf 15369281699)) (node (lf 1876163) (lf 8855401024664405458996) (lf 1876163) (lf 1876163)) (node (lf 62129856716849) (lf 693629116385280008) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385035) (lf 900818886352863243) (lf 122058139484248) (lf 385035)) (node (lf 130303739125901) (lf 7895981168451274506268) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 9150611981338590085174) (lf 16040730831) (lf 16040730831)) (node (lf 210014640521278) (lf 6125012663782550487052) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 84023517546408279781031942) (lf 900825487919087680) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 8412679153700431380508) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987383320) (lf 1080969471202000960) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3457325) (lf 8781370837496880168982) (lf 3457325) (lf 3457325))) (node (node (lf 12819112095) (lf 1117015860944044043) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371814629402) (lf 1080958476085723180) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731273252903) (lf 1117018059967332428) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375461) (lf 828753601639006240) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335443) (lf 1116976279800709144) (lf 999890383721447462) (lf 1335443)) (node (lf 12282355879) (lf 7896071238244798824472) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044291) (lf 9150666023434607001652) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153054011731607728) (lf 6494001586253917896712) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1695903) (lf 98965107064884) (lf 999903577860980798) (lf 1695903)) (node (lf 7449485359) (lf 810733701947621404) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 109956263641146) (lf 123709085573321) (lf 123709085573321)) (node (lf 3383707) (lf 7010510422517748121612) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346057) (lf 1080969471201902603) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307680295) (lf 9150620974244193681436) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101321423) (lf 9150611986836148224064) (lf 15101321423) (lf 15101321423)) (node (lf 3424567) (lf 7305703369191469744150) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293657) (lf 1117024658043895920) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341815) (lf 8855473077860397006892) (lf 4228341815) (lf 4228341815)) (node (lf 1071983720075411622) (lf 8855473100950141190230) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457387) (lf 936849888300892192) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 1008892087766876188) (lf 909820590197129258) (lf 1122313)) (node (lf 828759099600830600) (lf 1008889885857775640) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874249) (lf 864791191127326774) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147447) (lf 855785093397463048) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 100064618446902) (lf 1071971067906293840) (lf 11879456909)) (node (lf 1450033) (lf 85767007715356) (lf 1450033) (lf 1450033)) (node (lf 48934106587159) (lf 1026938369496236090) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326223) (lf 792710507210866700) (lf 3326223) (lf 3326223))) (node (node (lf 10404098780955983101962) (lf 1117002668079775816) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 100617327796375) (lf 819749695282135084) (lf 100617327796375) (lf 100617327796375)) (node (lf 141302345490641) (lf 8486466154184659615816) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162439) (lf 891795195497594902) (lf 3162439) (lf 3162439))) (node (node (lf 106113677861009) (lf 6641602569237720039448) (lf 106113677861009) (lf 106113677861009)) (node (lf 175926223028256) (lf 1035926877187293236) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545429098570) (lf 8855473108646722584676) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375481) (lf 999887084515426336) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1155211) (lf 94567328743468) (lf 936853188446388286) (lf 1155211)) (node (lf 94569476931722) (lf 9150593950447406153752) (lf 94569476931722) (lf 94569476931722)) (node (lf 5167996941) (lf 1080963973643862070) (lf 5167996941) (lf 5167996941)) (node (lf 206716307161192) (lf 8781541966586139164680) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013756563) (lf 109955995090955) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 9150449837458353291292) (lf 11879686289) (lf 11879686289)) (node (lf 135254830145686) (lf 131948912394298) (lf 135254830145686) (lf 135254830145686)) (node (lf 3293473) (lf 936825694213242892) (lf 3293473) (lf 3293473))) (node (node (lf 12684894365) (lf 117654858416139) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184567) (lf 864785691555921964) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007363) (lf 1080973869248757832) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 7010528444612839030810) (lf 3342673) (lf 3342673))) (node (node (lf 11476967587) (lf 7379508360984463310872) (lf 11476967587) (lf 11476967587)) (node (lf 7121298999747529801888) (lf 8412616116499787612212) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449960551) (lf 630578721601978376) (lf 7449960551) (lf 7449960551)) (node (lf 3539327) (lf 101166076330020) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 963853892201398296) (lf 7305766428382346068006) (lf 155659)) (node (lf 15369412773) (lf 864774695634288664) (lf 15369412773) (lf 15369412773)) (node (lf 47834058006599) (lf 1008905279691817012) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657386792661942320) (lf 828750301493461000) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187979) (lf 963869285364187188) (lf 1071978769453793374) (lf 1187979)) (node (lf 103915460010125) (lf 774704904928591900) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1080963973644107830) (lf 14966972615) (lf 14966972615)) (node (lf 17249018049) (lf 693631315408535564) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782161559) (lf 963875882433953856) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 9150548916650155622428) (lf 1482805) (lf 1482805)) (node (lf 14899822746) (lf 8486466149786613104704) (lf 14899822746) (lf 14899822746)) (node (lf 3244337) (lf 738672808166719510) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 1080989263955099748) (lf 14966579355) (lf 14966579355)) (node (lf 12953559213) (lf 8486466138791496826924) (lf 12953559213) (lf 12953559213)) (node (lf 108203214782563847118798918) (lf 131948912394316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539301) (lf 747685506053357600) (lf 3539301) (lf 3539301)))) (node (node (node (lf 872488965) (lf 810733703893778460) (lf 792726998811541546) (lf 872488965)) (node (lf 127005875364007) (lf 864774698452910104) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1008906378532044854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811091) (lf 8191102041038283653128) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 1080962875676033076) (lf 936857581124190278) (lf 1140957193)) (node (lf 4228243495) (lf 7084369465202851627036) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 1035937872303685690) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260681) (lf 7010528436916257636364) (lf 3260681) (lf 3260681))) (node (node (lf 1261056276323049480) (lf 109960223096904) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 11437260579116744491030) (lf 7379508371979579588652) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967038159) (lf 1080969471202246720) (lf 14967038159) (lf 14967038159)) (node (lf 3391803) (lf 891813891356016662) (lf 3391803) (lf 3391803))) (node (node (lf 87046201075363972919787536) (lf 6715317487938654404632) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96111964126363120197550110) (lf 7379517383576880857140) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500755045) (lf 9150666042126304673878) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309935) (lf 1071957877122252832) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205143286557491204) (lf 85769020735499) (lf 101166881636400) (lf 9740205143286557491204)) (node (lf 101166882275464) (lf 1080947480969445400) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027399367) (lf 7896107283534492270646) (lf 14027399367) (lf 14027399367)) (node (lf 7986798679) (lf 999900281473581064) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 1026920779659116598) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672337) (lf 1035913683047759900) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641470487) (lf 1026943867054456890) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277079) (lf 101164465848332) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 126450682920971) (lf 1286173) (lf 1286173)) (node (lf 7010591510958326464662) (lf 819749697295401004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709957996704) (lf 8412724213885960978504) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293511) (lf 8191291199919214952470) (lf 3293511) (lf 3293511))) (node (node (lf 7084274890716363292816) (lf 7379472332187444281368) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691421873) (lf 7379562419573154644020) (lf 106115691421873) (lf 106115691421873)) (node (lf 13355938164155175485482) (lf 9150666049822886068324) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473785) (lf 1071944679627227168) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1155085) (lf 1026915279751708679) (lf 1071961177267748926) (lf 1155085)) (node (lf 26941055131661) (lf 9150611964845915668504) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8486466144289054965814) (lf 5436465227) (lf 5436465227)) (node (lf 17181909238) (lf 8781587002582412951560) (lf 17181909238) (lf 17181909238))) (node (node (lf 1482899) (lf 123154631229498) (lf 1482899) (lf 1482899)) (node (lf 12953460881) (lf 8412616103305648078876) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769431) (lf 7896107289032050409536) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162407) (lf 1071933684510949388) (lf 3162407) (lf 3162407))) (node (node (lf 2214846491) (lf 1117010364392734806) (lf 2214846491) (lf 2214846491)) (node (lf 12953526453) (lf 900814488574951468) (lf 12953526453) (lf 12953526453)) (node (lf 195720049893474) (lf 1026938369496236108) (lf 195720049893474) (lf 195720049893474)) (node (lf 3178841) (lf 909828290133966874) (lf 3178841) (lf 3178841))) (node (node (lf 12013854883) (lf 8412526029114077249560) (lf 12013854883) (lf 12013854883)) (node (lf 9445602264933327044768) (lf 9150485879449511854132) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 110620845065368920025317422) (lf 6272568599774962565128) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 774702701744422923) (lf 891802892078989348) (lf 774702701744422923) (lf 774702701744422923))))) (node (node (node (node (lf 548883) (lf 1026904284635267079) (lf 8781505954281794551846) (lf 548883)) (node (lf 10846928735012479320070) (lf 1008889885857628184) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768226848774) (lf 1026919678201331764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141303419363505) (lf 8191075019440519381000) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695889) (lf 1008905279020367883) (lf 891817186803892286) (lf 1695889)) (node (lf 8707655931444491223180) (lf 810733698726395932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192783) (lf 105558217064506) (lf 62128917192783) (lf 62128917192783)) (node (lf 1157561459784024256) (lf 7453205258689818394636) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 6715326495144419672198) (lf 1008911878707740736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 20669964324) (lf 8855446047466539712540) (lf 20669964324) (lf 20669964324)) (node (lf 630813) (lf 8412724209487914467392) (lf 630813) (lf 630813)) (node (lf 3375413) (lf 7305658333195195957270) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 1117018061242564708) (lf 1318945) (lf 1318945)) (node (lf 12684992669) (lf 8486511174787770613804) (lf 12684992669) (lf 12684992669)) (node (lf 131407143526567) (lf 8486511197877514797142) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 828759099197227040) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73735) (lf 864776899422322716) (lf 101166478983210) (lf 73735)) (node (lf 11208532105) (lf 7896107267041817853976) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852103) (lf 1080963973643714614) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023651) (lf 828755799051681800) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 1116991671687872523) (lf 1071965570348023878) (lf 2214731785)) (node (lf 12819243183) (lf 8264961085922410414108) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 117653516156986) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244301) (lf 8191120057635816423436) (lf 3244301) (lf 3244301))) (node (node (lf 88520954929289) (lf 1008916274136809479) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503480342) (lf 8412526040109193527340) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510338137) (lf 1008916274136842312) (lf 6510338137) (lf 6510338137)) (node (lf 3277119) (lf 999900282413105174) (lf 3277119) (lf 3277119))) (node (node (lf 106113677910169) (lf 702645109854011416) (lf 106113677910169) (lf 106113677910169)) (node (lf 105565935550638) (lf 8486322028001467220020) (lf 105565935550638) (lf 105565935550638)) (node (lf 66527500755017) (lf 9150612004428334268512) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457393) (lf 8191210140623480274976) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13490069641) (lf 1116978477548142603) (lf 855780692129726512) (lf 13490069641)) (node (lf 58827831894059) (lf 8486466127796380549144) (lf 58827831894059) (lf 58827831894059)) (node (lf 114362699792520) (lf 900819988146356278) (lf 114362699792520) (lf 114362699792520)) (node (lf 16712130775) (lf 855758701897170952) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252833928) (lf 1080963975187660854) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124835161333678096) (lf 7379562406379015110684) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511432038939215151126) (lf 1117015860944044090) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490073) (lf 855760900920426508) (lf 3490073) (lf 3490073))) (node (node (lf 1279039888305635340) (lf 136348502523980) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076653869361651826838) (lf 900814488306401324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 9150593976835685220424) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 1071939182068957206) (lf 3490121) (lf 3490121))) (node (node (lf 8265006124671624741008) (lf 8412490000317058220056) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197744817) (lf 8412580087702768582708) (lf 141300197744817) (lf 141300197744817)) (node (lf 131957302001836) (lf 1117024657037197418) (lf 131957302001836) (lf 131957302001836)) (node (lf 3219847) (lf 765702102512386084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 81000834017446539126980612) (lf 1116987273641295883) (lf 108864000032838) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 1080947480969691160) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 8412724203990356328502) (lf 5302214727) (lf 5302214727)) (node (lf 17181909176) (lf 999873891047030792) (lf 17181909176) (lf 17181909176))) (node (node (lf 1482909) (lf 7114014731) (lf 1482909) (lf 1482909)) (node (lf 8855301943827497320592) (lf 9150485866255372320796) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426882073) (lf 900825485704495168) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309863) (lf 6125039690877872898070) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 1035951066443415559) (lf 2080595991) (lf 2080595991)) (node (lf 16711622837) (lf 8486403088396713525292) (lf 16711622837) (lf 16711622837)) (node (lf 15906676963) (lf 1026943867054456908) (lf 15906676963) (lf 15906676963)) (node (lf 3178845) (lf 855768597501820954) (lf 3178845) (lf 3178845))) (node (node (lf 8338730055520019054755) (lf 9150395792063801491480) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630403) (lf 1035926877187440692) (lf 1630403) (lf 1630403)) (node (lf 131957436235950) (lf 7305586267904576503816) (lf 131957436235950) (lf 131957436235950)) (node (lf 819738704125280280) (lf 828755801064947750) (lf 819738704125280280) (lf 819738704125280280))))) (node (node (node (node (lf 1597575) (lf 1080947480969019399) (lf 936839987864404006) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1080947480969297944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118211393167559) (lf 8855473082258443518004) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153054011731837136) (lf 6493992579054663139336) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1302663) (lf 1026919680415924276) (lf 8191291221909447508030) (lf 1302663)) (node (lf 1433647) (lf 7896017197248293535772) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1035933474257109050) (lf 62128917192777) (lf 62128917192777)) (node (lf 3449251) (lf 738667310608580620) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551422750854) (lf 1035933474257109003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685090997) (lf 8855464061865049227292) (lf 12685090997) (lf 12685090997)) (node (lf 6376054863) (lf 9150593972437638709312) (lf 6376054863) (lf 6376054863)) (node (lf 3506485) (lf 6494019608349008805910) (lf 3506485) (lf 3506485))) (node (node (lf 53328528777241) (lf 131948912394251) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592315) (lf 1026915280154820652) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 8486529212276024311894) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342697) (lf 792721502327144480) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122439) (lf 85767007469579) (lf 855777394668585002) (lf 1122439)) (node (lf 12416589989) (lf 900803495471939608) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964745) (lf 7896071254737473241142) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 7010555456314998652936) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 864791193073483830) (lf 1071967769371279434) (lf 5436088337)) (node (lf 16040452267) (lf 8855256896282189807644) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898621072) (lf 7114162234) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3211535) (lf 7305703363693911605260) (lf 3211535) (lf 3211535))) (node (node (lf 12416393353) (lf 1035937874518523976) (lf 12416393353) (lf 12416393353)) (node (lf 105015777091735) (lf 9150395803058917769260) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690018337) (lf 1080973869248512072) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440961) (lf 855766398478565398) (lf 3440961) (lf 3440961))) (node (node (lf 123705863938201) (lf 8486204919017992585240) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015575691422) (lf 900818886352912436) (lf 105015575691422) (lf 105015575691422)) (node (lf 66528037642313) (lf 1080987063388291168) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391859) (lf 891800694129475616) (lf 3391859) (lf 3391859)))) (node (node (node (lf 106507) (lf 900814488306286599) (lf 936845485422542896) (lf 106507)) (node (lf 96218878664867) (lf 8412724187497681911832) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893198019) (lf 1008906378532192310) (lf 13893198019) (lf 13893198019)) (node (lf 16577650871) (lf 7674737322161552801800) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269907) (lf 1116992771199516683) (lf 1269907) (lf 1269907)) (node (lf 12953460911) (lf 8412580074508629049372) (lf 12953460911) (lf 12953460911)) (node (lf 122609976533143) (lf 1117018059967332410) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178785) (lf 8191246158425383026700) (lf 3178785) (lf 3178785))) (node (node (lf 10537361549) (lf 1026938369496236043) (lf 10537361549) (lf 10537361549)) (node (lf 101717107974297) (lf 94565114003500) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181492323) (lf 9150611991234194735176) (lf 7181492323) (lf 7181492323)) (node (lf 3490125) (lf 6493974574551758274586) (lf 3490125) (lf 3490125))) (node (node (lf 2885984291) (lf 9150359763266782461976) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 9150449850652492824628) (lf 106115288670369) (lf 106115288670369)) (node (lf 7584211047) (lf 6493884492663606050824) (lf 7584211047) (lf 7584211047)) (node (lf 3408255) (lf 7305703376888051138596) (lf 3408255) (lf 3408255)))) (node (node (node (lf 94567664820362) (lf 98959939239947) (lf 114361558040656) (lf 94567664820362)) (node (lf 130304007577771) (lf 774704901707366428) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 9150593966940080570422) (lf 7449862223) (lf 7449862223)) (node (lf 17181802684) (lf 6493929530858903093260) (lf 17181802684) (lf 17181802684))) (node (node (lf 47832447049751) (lf 136347495383051) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 85769021128732) (lf 3959873587) (lf 3959873587)) (node (lf 66526426767385) (lf 1008911876090331200) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309867) (lf 7305631311597431685142) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 1080987064931844192) (lf 6375596055) (lf 6375596055)) (node (lf 16711622809) (lf 1008900880974053420) (lf 16711622809) (lf 16711622809)) (node (lf 129757741858980) (lf 1117015860944044108) (lf 129757741858980) (lf 129757741858980)) (node (lf 3277151) (lf 6493992592248802672672) (lf 3277151) (lf 3277151))) (node (node (lf 10773132750418740527108) (lf 819738700165857304) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235342531) (lf 8265105214304626065460) (lf 15235342531) (lf 15235342531)) (node (lf 131407076245678) (lf 675614717875765256) (lf 131407076245678) (lf 131407076245678)) (node (lf 83566776221707) (lf 855785095410728998) (lf 83566776221707) (lf 83566776221707)))))) (node (node (node (node (node (lf 286725) (lf 900803497418096664) (lf 999900283486847014) (lf 286725)) (node (lf 125905692565667) (lf 819738702179123224) (lf 125905692565667) (lf 125905692565667)) (node (lf 1876169) (lf 9150548929844295155764) (lf 1876169) (lf 1876169)) (node (lf 62129454063665) (lf 6051252706886319079432) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385055) (lf 98961147199495) (lf 12348883032) (lf 385055)) (node (lf 97318390243469) (lf 8264916049926136627228) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1035927976967716918) (lf 13893198023) (lf 13893198023)) (node (lf 1720439936224313406) (lf 6272586616372495335436) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 100615582834835) (lf 105562176585792) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 8486466129995403804700) (lf 12282388643) (lf 12282388643)) (node (lf 14966939803) (lf 1116998268757835840) (lf 14966939803) (lf 14966939803)) (node (lf 3522861) (lf 6272631657866327261206) (lf 3522861) (lf 3522861))) (node (node (lf 14966595743) (lf 1117015862219309152) (lf 14966595743) (lf 14966595743)) (node (lf 1414164371814563866) (lf 1116987273641558060) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029808365607) (lf 126450951569484) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391845) (lf 7010510433512864399392) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597587) (lf 774704906874748956) (lf 8781650069469870669862) (lf 1597587)) (node (lf 15503581351) (lf 8265006119719660945432) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 900819985864540214) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153054011597390000) (lf 828753600028393480) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1695919) (lf 98963160465419) (lf 1071961172301643838) (lf 1695919)) (node (lf 3154468903) (lf 8855247889082935050268) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595529) (lf 963880277192015930) (lf 132505178595529) (lf 132505178595529)) (node (lf 3178761) (lf 747674509863337996) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233353) (lf 1116998269764829248) (lf 48930482233353) (lf 48930482233353)) (node (lf 30239992635415) (lf 1080949679992946716) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321375) (lf 1035933474525855808) (lf 15101321375) (lf 15101321375)) (node (lf 3473719) (lf 792716003695263766) (lf 3473719) (lf 3473719))) (node (node (lf 87045020344130017658339344) (lf 1117024657037197323) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4228341807) (lf 9150620983040286703660) (lf 4228341807) (lf 4228341807)) (node (lf 1108012517094375590) (lf 9150621006130030886998) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506539) (lf 101165807894560) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9739988966106397196292) (lf 1026906483658555403) (lf 855785096081817648) (lf 9739988966106397196292)) (node (lf 101166882275492) (lf 1026904284635693080) (lf 101166882275492) (lf 101166882275492)) (node (lf 57730333745161) (lf 8855301946572114755638) (lf 57730333745161) (lf 57730333745161)) (node (lf 974951) (lf 891813890416492552) (lf 974951) (lf 974951))) (node (node (lf 14026940557) (lf 963870384875814966) (lf 122052770775128) (lf 14026940557)) (node (lf 62126769446959) (lf 963856087936090140) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775721031) (lf 1035945568885194810) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 855785093665898508) (lf 3162391) (lf 3162391))) (node (node (lf 10671595675) (lf 117656804573260) (lf 10671595675) (lf 10671595675)) (node (lf 105015642742935) (lf 8264961094718503436332) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025113761) (lf 963880278534307912) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211591) (lf 8191246163922941165590) (lf 3211591) (lf 3211591))) (node (node (lf 123705863905425) (lf 6715389545532692463640) (lf 123705863905425) (lf 123705863905425)) (node (lf 1441187619047604256) (lf 98963160514612) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1630363545429098538) (lf 9150621013826612281444) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408249) (lf 87967910264864) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1269899) (lf 963864887317676076) (lf 104465953390654) (lf 1269899)) (node (lf 95668988559498) (lf 8486529178191163850776) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436448781) (lf 1116992771199696950) (lf 5436448781) (lf 5436448781)) (node (lf 206716307161176) (lf 909801897425715208) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1253523) (lf 5100748811) (lf 1253523) (lf 1253523)) (node (lf 16174686381) (lf 900805692481929244) (lf 16174686381) (lf 16174686381)) (node (lf 135254360244374) (lf 136347495776314) (lf 135254360244374) (lf 135254360244374)) (node (lf 3326241) (lf 76972793987084) (lf 3326241) (lf 3326241))) (node (node (lf 12684861581) (lf 1080981567373705302) (lf 12684861581) (lf 12684861581)) (node (lf 12416639129) (lf 7896071249239915102252) (lf 12416639129) (lf 12416639129)) (node (lf 15504007331) (lf 1117002666804592712) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 7453250302382673575962) (lf 3359063) (lf 3359063))) (node (node (lf 12013838499) (lf 810731500911099928) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545776) (lf 8486403092794760036404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449960495) (lf 5682272789415183171592) (lf 7449960495) (lf 7449960495)) (node (lf 117656804573195) (lf 101166076461092) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 286731) (lf 1008889888475185176) (lf 855775194571587622) (lf 286731)) (node (lf 125906229502117) (lf 900803493190123544) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 8855446060660679245876) (lf 56630687899719) (lf 56630687899719)) (node (lf 1657386792259289136) (lf 7010483398720960593928) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1187975) (lf 963869282075574283) (lf 130854232637544) (lf 1187975)) (node (lf 130303739076749) (lf 8855211860285916020764) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1116992771199942710) (lf 16040714439) (lf 16040714439)) (node (lf 17248952545) (lf 8781343810401557757964) (lf 17248952545) (lf 17248952545))) (node (node (lf 100615985488019) (lf 963875879145439243) (lf 100615985488019) (lf 100615985488019)) (node (lf 169328347856932) (lf 8412724189696705167388) (lf 169328347856932) (lf 169328347856932)) (node (lf 1654938) (lf 963875880487796800) (lf 1654938) (lf 1654938)) (node (lf 3260721) (lf 738672809240461334) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 1080989262411497483) (lf 12819095703) (lf 12819095703)) (node (lf 12953559197) (lf 8855401020266358947884) (lf 12953559197) (lf 12953559197)) (node (lf 108203214782563847118798886) (lf 136347495776332) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359079) (lf 6494019613846566944800) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 810733698323546123) (lf 792726999885283370) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 8855301930079440338968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 1026920777309962294) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811059) (lf 747672311913824264) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 1080962874132037643) (lf 8781587036667273412678) (lf 2214731789)) (node (lf 7449468967) (lf 7379517370382741323804) (lf 7449468967) (lf 7449468967)) (node (lf 132505178546321) (lf 109958276907066) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293449) (lf 7305676342096147333132) (lf 3293449) (lf 3293449))) (node (node (lf 10805780631) (lf 963880277192015879) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503578662) (lf 810742496027377708) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967038111) (lf 1116998268758081600) (lf 14967038111) (lf 14967038111)) (node (lf 3440955) (lf 909828289865531414) (lf 3440955) (lf 3440955))) (node (node (lf 87046201075363972785569808) (lf 702645108646051864) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115691372719) (lf 819754093328646196) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731273498697) (lf 8486529217773582450784) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375473) (lf 7305766425083811184672) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740205143287027277830) (lf 1080949681536499740) (lf 999900284157935664) (lf 9740205143287027277830)) (node (lf 101166882259080) (lf 1116976278525280280) (lf 101166882259080) (lf 101166882259080)) (node (lf 13490512009) (lf 8265042165009354391606) (lf 13490512009) (lf 13490512009)) (node (lf 7986798647) (lf 101164197412872) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 1026920777309929483) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 85769020981276) (lf 62126769446929) (lf 62126769446929)) (node (lf 47834326425623) (lf 1035951066443415610) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 1071957875780075532) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 7114162187) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651925158) (lf 8855256905078282829868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668512) (lf 8486511190180933402696) (lf 140752589668512) (lf 140752589668512)) (node (lf 3342663) (lf 8781587010278994346006) (lf 3342663) (lf 3342663))) (node (node (lf 8264866511433774596240) (lf 774702703892070424) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115691389105) (lf 864790089602433076) (lf 106115691389105) (lf 106115691389105)) (node (lf 16175177957) (lf 1080990361923174502) (lf 16175177957) (lf 16175177957)) (node (lf 3506553) (lf 828753601907441700) (lf 3506553) (lf 3506553)))) (node (node (node (lf 42334217805837) (lf 1035922481355735084) (lf 936857586492899398) (lf 42334217805837)) (node (lf 24741897609229) (lf 1035911484293300248) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 963870382929657910) (lf 5436465223) (lf 5436465223)) (node (lf 140754200477880) (lf 999873890375893000) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12147990681) (lf 125351036928011) (lf 12147990681) (lf 12147990681)) (node (lf 16174817457) (lf 8486403079600620503068) (lf 16174817457) (lf 16174817457)) (node (lf 53332287348761) (lf 8265042170506912530496) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211559) (lf 6272586621870053474326) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 1026943867054456839) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703129) (lf 7896107278036934131756) (lf 106115288703129) (lf 106115288703129)) (node (lf 1603338648727339044) (lf 1035945568885194828) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3227993) (lf 101165405241370) (lf 3227993) (lf 3227993))) (node (node (lf 15235080355) (lf 8486313005409049673752) (lf 15235080355) (lf 15235080355)) (node (lf 9445602263833815416992) (lf 963869282075770932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507192058063) (lf 6493929528659879837704) (lf 132507192058063) (lf 132507192058063)) (node (lf 810731499300257799) (lf 891802893152731172) (lf 810731499300257799) (lf 810731499300257799))))) (node (node (node (node (lf 548899) (lf 1026904286984699928) (lf 891803991590617126) (lf 548899)) (node (lf 10847144907794593103878) (lf 1026904284635545624) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 8855464075059188760628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507191877809) (lf 720650714149552136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302667) (lf 1008905281906409524) (lf 8781541996272953114686) (lf 1302667)) (node (lf 8707709976289488486540) (lf 7084360458003596869660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 963875879145439290) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 828752500785184780) (lf 3187075) (lf 3187075))) (node (node (lf 7895918115861830975622) (lf 1008911876090232843) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622771) (lf 9150593952646429409308) (lf 12416622771) (lf 12416622771)) (node (lf 191321466306588) (lf 8486511185782886891584) (lf 191321466306588) (lf 191321466306588)) (node (lf 3391797) (lf 747680007421476886) (lf 3391797) (lf 3391797))) (node (node (lf 35736342749209) (lf 1080990363466727526) (lf 35736342749209) (lf 35736342749209)) (node (lf 864795044384964764) (lf 8855446056262632734764) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 127008828350631) (lf 1008923971389489238) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539303) (lf 7010555469509138186272) (lf 3539303) (lf 3539303)))) (node (node (node (lf 188423) (lf 864776894657298443) (lf 101166479114282) (lf 188423)) (node (lf 12416589991) (lf 8265042148516679974936) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 1116992771199549494) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023603) (lf 7305676339897124077576) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 1116991672963498036) (lf 999907975907491910) (lf 3288473609)) (node (lf 16040468655) (lf 8412535038512355262492) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360086160) (lf 123151745384506) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3260685) (lf 765688909446594572) (lf 3260685) (lf 3260685))) (node (node (lf 101715631349911) (lf 1008916276754251848) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091763) (lf 8486313016404165951532) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510338129) (lf 1026930672914759752) (lf 6510338129) (lf 6510338129)) (node (lf 3350935) (lf 101165136936982) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954585) (lf 7895909108658213191704) (lf 123705863954585) (lf 123705863954585)) (node (lf 105565935550622) (lf 819754095341912116) (lf 105565935550622) (lf 105565935550622)) (node (lf 66528037642341) (lf 1035951066711900256) (lf 66528037642341) (lf 66528037642341)) (node (lf 3482023) (lf 855771897110446112) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490135177) (lf 810742494416699403) (lf 855780693203468336) (lf 13490135177)) (node (lf 58827831861283) (lf 963853890255241240) (lf 58827831861283) (lf 58827831861283)) (node (lf 1663051) (lf 8855337975369133785142) (lf 1663051) (lf 1663051)) (node (lf 16712130743) (lf 8191210127429340741640) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1080963973643681803) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 864776895462899740) (lf 11879702701) (lf 11879702701)) (node (lf 103367511405016791359471638) (lf 1035953265466703930) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162395) (lf 855760901994168332) (lf 3162395) (lf 3162395))) (node (node (lf 10805813403) (lf 136347495530507) (lf 10805813403) (lf 10805813403)) (node (lf 9076653868811560468630) (lf 94563100737580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 8486529204579442917448) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 999881587628425238) (lf 3195211) (lf 3195211))) (node (node (lf 8265006124671490523280) (lf 8486276976612030644248) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557171377) (lf 8486367063997741006900) (lf 106115557171377) (lf 106115557171377)) (node (lf 1957999) (lf 5903588682303826657288) (lf 1957999) (lf 1957999)) (node (lf 3416479) (lf 765702103586127908) (lf 3416479) (lf 3416479)))) (node (node (node (lf 95118293082253) (lf 1116987274916986924) (lf 1071965575314260038) (lf 95118293082253)) (node (lf 1351106279510409228) (lf 1116976278525526040) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 8486511180285328752694) (lf 7449731147) (lf 7449731147)) (node (lf 2105581) (lf 1071931485487693832) (lf 2105581) (lf 2105581))) (node (node (lf 98966516727954) (lf 131948912001035) (lf 98966516727954) (lf 98966516727954)) (node (lf 1466419) (lf 1008892084881031196) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 8855337980866691924032) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326247) (lf 6493974572352735019030) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 1035951068658057312) (lf 4228112411) (lf 4228112411)) (node (lf 12953526425) (lf 900814490588217388) (lf 12953526425) (lf 12953526425)) (node (lf 130307497681061) (lf 1035951066443415628) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162463) (lf 891797394520850458) (lf 3162463) (lf 3162463))) (node (node (lf 1351717) (lf 819738698957897752) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 98963160662068) (lf 1663171) (lf 1663171)) (node (lf 1080995317645164718) (lf 7453160220494521352200) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 819738698689216523) (lf 8781415882289246978086) (lf 819738698689216523) (lf 819738698689216523))))) (node (node (node (node (lf 1204363) (lf 1080947482513244184) (lf 999890383050309670) (lf 1204363)) (node (lf 11745419427) (lf 1116976278525132824) (lf 11745419427) (lf 11745419427)) (node (lf 127007486189767) (lf 9150620987438333214772) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153054011731837104) (lf 738665111585325064) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1433735) (lf 1035926879402246196) (lf 999903577189843006) (lf 1433735)) (node (lf 3288719403) (lf 8264952078723155656732) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 105560230330426) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3482023) (lf 738667311682322444) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 105562176831552) (lf 1253401) (lf 1253401)) (node (lf 12416622757) (lf 9150611967044938924060) (lf 12416622757) (lf 12416622757)) (node (lf 6376054815) (lf 8486529200181396406336) (lf 6376054815) (lf 6376054815)) (node (lf 3522869) (lf 828755799991205910) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732817) (lf 136347495776267) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356211759) (lf 8855464070661142249516) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805189808295) (lf 1026938369899003990) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359083) (lf 8781442900588476366880) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 963856091224653852) (lf 8781505956480817807402) (lf 1237127)) (node (lf 11879620745) (lf 8855337958876459368472) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 8265006136212335362102) (lf 57729259986953) (lf 57729259986953)) (node (lf 991351) (lf 7305703361494888349704) (lf 991351) (lf 991351))) (node (node (lf 5436219409) (lf 864791188308672523) (lf 114356189331536) (lf 5436219409)) (node (lf 12819226791) (lf 9150404801462079504412) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 131948912148538) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 7453277316283856453644) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635278472) (lf 109960223342664) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135802505339063) (lf 819749694074175532) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332689952801) (lf 1117002666804346952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473729) (lf 8191210135125922136086) (lf 3473729) (lf 3473729))) (node (node (lf 106113677893777) (lf 702645111867277336) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581121) (lf 98961147248692) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 1117015860944126048) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424627) (lf 909815091565248544) (lf 3424627) (lf 3424627)))) (node (node (node (lf 221195) (lf 900814488306286603) (lf 96764003287088) (lf 221195)) (node (lf 783720904639398026) (lf 8486511163792654336024) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263322349706) (lf 1026920777310109750) (lf 113263322349706) (lf 113263322349706)) (node (lf 1117028512710705334) (lf 891787498916200456) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1466515) (lf 105562176487482) (lf 1466515) (lf 1466515)) (node (lf 16174686383) (lf 8486367050803601473564) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068439) (lf 126450951569466) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211553) (lf 891789699013197836) (lf 3211553) (lf 3211553))) (node (node (lf 12684861595) (lf 1035945568885194759) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297269) (lf 1080958476085575724) (lf 136901614297269) (lf 136901614297269)) (node (lf 15504023779) (lf 1035937872572366920) (lf 15504023779) (lf 15504023779)) (node (lf 3178833) (lf 6272640667264605274138) (lf 3178833) (lf 3178833))) (node (node (lf 3422855203) (lf 6715425574329711493144) (lf 3422855203) (lf 3422855203)) (node (lf 141300197695665) (lf 900818886621462580) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856897103) (lf 7305541231908302716936) (lf 62129856897103) (lf 62129856897103)) (node (lf 3441023) (lf 792723700276658212) (lf 3441023) (lf 3441023)))) (node (node (node (lf 94568470126730) (lf 864790088797028363) (lf 999913478834339920) (lf 94568470126730)) (node (lf 103915460059301) (lf 7084324429206577840156) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 8486529194683838267446) (lf 14027448523) (lf 14027448523)) (node (lf 7449862207) (lf 828744804203675660) (lf 7449862207) (lf 7449862207))) (node (node (lf 84022336846697872777953286) (lf 136348770959418) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840803) (lf 1080949679992700956) (lf 3959840803) (lf 3959840803)) (node (lf 12691900407449987498056) (lf 1026926274868248640) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3375405) (lf 720658409657204758) (lf 3375405) (lf 3375405))) (node (node (lf 6375858207) (lf 1080987063388209163) (lf 6375858207) (lf 6375858207)) (node (lf 9150449853405433594008) (lf 1026915279751970860) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1892455) (lf 1035953265466703948) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7010501426313609642016) (lf 3318163) (lf 3318163))) (node (node (lf 10773348923200854310916) (lf 7896026202248525037592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 8412679166894570913844) (lf 15235375299) (lf 15235375299)) (node (lf 1974385) (lf 8781325793804024987656) (lf 1974385) (lf 1974385)) (node (lf 83572212318232) (lf 891813892429758502) (lf 83572212318232) (lf 83572212318232)))))))
set_option maxRecDepth 524288 in
private def p41615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c3ab86bca49f0a9c8d547578faa1d5a926c0cf039d477604591dd0201492e1a383bca49332f42f28cba809f013c923d203035949160678552a4870ca40095241805a01d2898c2d5226246aa362c6c501151aee04586bb0fa61a9c025523f8122025c03d51058a7e441291ec6bb011546be8d782168f7b1f5c3de8632a4771aac3865239816a48de01a804ea3cf048405a82a1002546e61e082d48deb14fc2504013806a479c3bf86f5042a004c00391b8a3cf00d435786cf23cd1cd63d58734a37f022c8df81ac8dfb1dfc37e51c980d2472291ac2b70bf909e60f28278a467079414b474f8e6e1d3a882c08b0942441435d5231856e187215cc069057148be8b883c884f301a413c8264a45b0cec1f5522b8d561ad207fc0d901fd48a615a83b884b3018412c5227873a0f0a912c17d02f6464c1c292238fba1cb63eb872ca443062c15f83b88d731d9439b86b8a43b07242a951718f921cf215cc1eb0572099a3f1c63f0cc91cae8b8872a8f931f2c3e446c38d86022a3b5c76b0f061f8a90dc2fb062144be1df921d24351be637c912f05a1487e64f921d874a0e746225177a2ee1caa90dc3a3186548668c5830ea42f070c1f552158c92146c342521385f60c3a908c18b0779483e2d690eaa41b0bf41d28384a3a7030c8e947d98fb61f648c9520b8e561f6c3e28664a4131214054520781821a6a03cc091012e01e2902c03f031e0cf408a520185f648028e3c25b0116471c37d46f18f861bc2901c6e10d571f0c3555201861e459c1c251ff8fb61caa8fec361077947ee05283bca3f30c3c8fbd18b0cc947d617d91efa31a1992359c7d50d65469e8d382d28d4b1a943ec8684a3b3437c3c251b58c6646d43c246ef80c200e40f091ef04b61bbc3ea86fa8e9b070c1f7407d80ca031c03e46ed807247ba34dc06500f11a5e37686f50d2e1a6c353874d23b11afe35f808aa3b3476402547498f861d228f9c6f50efe1d328f8c71105a547be0f08216a3db094c67051eb86c2091a8f4c0d923b5479e023800501fd479603882d10d66478e3ea870aa3c301ac8efc47f0151476e8ed808a8d971f0c36551dd8d961f0c35f51db8d82448407f47118d361c428ecc0090825475e032807ca3ab179459b51d380ca058c03c46c78fa61b1a34cc0370d31469601b802f016a0484023808b234a1a9a8e8c44d0811473e89882d0a39b019403d51b7a36e1bb28e5c7d30dd91b663ea86d8a393079413347458fa61d128e3c7d50d7947160c291c3856a0f4c1dc51c18dba06a28dfd1a50db946f61de82b507dd1a6606c808b0d7a1a6436c8144a377036c08a46cd8d9a1eac37951b981fe011c36391b78fa61a9a8dac7db0f7546b603491aca367070c2a851b18fba1e863eb87a0a35f1bd4045869b0d8546b615d8262a357078410a51a985a2469e0458709234b1f4c35d51a38122468604983bc8f6b0da4337469f8d3e1ed28cfc63f0d0646768708662a1cb08348a247298c7e43921dbc48d0a950ed61db80a307691a8e3518728a2cf459c39541ed83da07bc31d519ba2ea46268c487d8a333015c126519780a204fa8cac10d06a5464e31f8684a2bf457c395519185f6463e333918d8622462e3e387178fae1c5a34ec7c90d3a1cf41e151898d4a1f14333518783260ee48c2c0a70a61460e183802aa303195c34683650ce145fe344866ea2fb1a24336517b8c7e199a8bcd11d005545de3528738a2eb192c3425173834a0f128b8c6a50e720f128b7c3c5066245b639c87218fb61c828b5c1a107891c6638c83c50d3a1cf28b4c7d922cf1f6c38a516585f20c428b1c05708a942be2ee840f215d458607d83308f7f1a341bc86708dab1efc31946a18d421b528afc7db0f8945760e18552a2b71a7439283308ecf1f6c3b351598db6455e3e5871885c30bcc17080a8a2ab0094013856884bf0aec12f5153857209828a8c635229f1a2c336514d8d02182425ec7d90fb61eba259c4b3012a12f28a5c64b07460cba13fc1e504fe097a8a4c18507cd451e18c80df01ed45161b6914387160c828a0c12f227f036c07b513ba27644f689e85ab0b6e362a89ecd910b5a362289dcd851b0616c46bf5139997233042db8cbea26b44d473484371cbd44de3458674a26b44a4735843b1cb944ce16991318dda44be3e98708a25b0e3433e512b812a02940e75129888210d47315127808610ac32c8428a24b00f4064813900b1448e0048005000211bc21a84cb082204043a591218f561b3288fc09b014200aa88ec1e703d218ea88dc65909c6010c243842aa233010c2438428a22f010c33686530caa10c288ac4910151444e31a84e4a2231a3433a510f8ca619ca886c0c9030604d40e747778fa61dda0ebc08f013a074a0e8c1d701220742885c4830975442605181d2a20f127c3a291058fa61d7a881c2b70bf544062a4867ca1ff151433e50fd8d2619f287dc4e509c6196487cc481008611341fa842aa1ef00f42408451085543d601e80cd08a60162879c64509f6199a878c3950cf943be1c7867ca1db0af413150eb8cca15bc874c7c70f0f1f5c3c350e7894a12b405450e58cca438e34190e18f8a437e3ed87d8a1bb190c27a8666a1b71a2c1b58670a1b3191433350d78596183a86ac2fd07360e0a869c1eb057208ba868c4eb092e4332867c499093a35f2866c40f0891) (q (ReplayFast.packedGroup 6 0x40fe12985db207d466e1d2919aa69f4d3c1f7533983924ce29a7d2b30aa54d362ab856ea697163c9a4c78f0f094d1e17183eea68b0de4888534384120c829a0c0dd02954cfe2ed8682a67b12442fd533b87f610aa99cc5530a9e0fbc95983e8a66f15b43c187a2a66b1a2433e53338b9e189a98dd2f9263611a2998c7010f614cbe33686350af94cb638f830ea65706542a75329873a0e1a993c65d09d14c9634882ef0c3d4c8e349854a92f31a3c33e494d8d1e12ac2a948f38a321a02469c2f907460cc2450c38b0cf9212e42580f511422534288897911e6234c990c72f22ae486a98fc5190a1524762ed85c891a7017c0308389241a0e1c17d88d307320e74450891d06b20e4c349931d83860fa298dc79d0eb14c6632e810d09c94c5e33d93158cf21872989c69105de0fba988c2bb07714c369868310a61f158c2b0802aa61b18ac333530b80c601842e4530983661542983d171078906ce0e081b30151212e425851512994c161658272a6071c1439853018e0e09d297fc20d06414bf617d8388a5f7079413052f980c6018497752f78f921e8a97ac2e307cd4bce3e48666a5e3120c25880a8a5df15642e552ed85764842975c065018602a2974c0c723994ad606892b48e8f1acc3a34ec1817202b405b8ec0a5cf104c92b804aa5cb061c0688ac0a5c712142fb52e18a5a142296fc18901c2052a96ec095012617e2956c071255a06a2072c0e502954b6e888913703a54b660998114a5af148c28452d581ba06040ab814aa5470fd426e92a2a5a700bc02545998b26166431d51b78ad218ea1fec3fd0c75013621f8585009a46dc10b52d187c60f6c33e52bd890210aa39ac16325790eb639a83aca3e718d43374219a3e60862967c30106414b3624683eca59711c43a152c9807e063c05452c78a8e0752962c3d70cf94b0e09980f6a583064408a46338c661a8c19852bfa2da0f0a95ec12f039949b601f926ca577186c30c867ca573155c2b852b7814e12d295ac54703a54ace15a819324bd44560c99114a563150c24f52af81b60472956c6b30dbd4aae10b801708254a062489280a5530d2c1a1863aa22b0b0c88a51f3a3e61052953c4430a8648dc952d20303514a8e2468428a5430bec1c1529f890210a294ec30f0e2e1cec1e1529b8a8606a294cc48109694a5e16185f8a52b024c04883b8851b0a3c146867ca52700a420451338542160c3019133042d47063a191c0a5230094108528f81d24a36101802aa5170fd41f65289a23a0842943c6ab00954a16247928387ea10aa940c2c30bf50a5606d811485230a5433d8290a4cf1d7c24f52618d56011a927c3f50811096e136829f00c21f5c003825aa48303440e7523d8e820f12912c3f90c75479e0bc8742a3cb0b0c1dd51b9865e46be3908714a3571a2433a51a5816200c413887d6a263034425a5129822e0d5632e834e869b0d3431b8354a237086c8f984128fb700e48d5469982f21a62027c035009d096e14f825a8faf01748f247d580ba499a3e9c039235d1f2e15091308f8705d4912469780761a5a3e0c16f23491eee88d84e48deb11c437a47b7854646e23d6c04324c11eae0b791e68f4b017492046ef854e1bba3c9c4432251012e01a804a808f00d4023404d806a0132024c0350091050e02f8142842b00e410a407580ba01d20a2c05f0289104e01d841280e3017403844118076104220bc03b082d105601d8414843300e410c421d8072087210dc0390435041601b8104820300dc0804103806e040a22dc06308b501ce02e80728dab1f2c36a47898f961e4a3b4c7cb0ed11c963e587248f071f2c3c447018fae1c023b7c7c30edd1bae3e186ea8e871f4c91e47418e861d02399c7430e651c7e3a1871e8e0f1d0c383475d8f061d723aac7830ea91e7e3db87a48f2b1edc3ca47538f6e1d4a3c5c7b70f151dd63ed87748f3b1f6c3cf478f8fb61e3a39bc7370f391e0639b87808ee71cdc3b947658e6e1d923bfc77f0f591e6e3bf879a8efb1eac3be47718f561dc2371c7ab0dc51ba63ea86e88c671f0431947758f7618ca28bc7750a2d0eb61c0817705520eb290fc039249d44be897921ea4ff194c336527d8caa19c28a9c06922a5097e034825e84ff01a413f407f80ca01fa22fc06b08bd08be020822e84cf01a4133426180d20982131c06904c5099603482648857010c2154115807e045208dc03f0235047601f811c80b300f402c4119807e046208bc03f022d052e033814a885b010c216442f808610ba214c04308514466329917ca1a70fec88c46f98082434a03dc16300f5096e37c825aa4f7049c0d451bb830600fc09791ba809f150c221804ea4f309d438d87058f6e1c1293bc38d052549d634591e38caa19b28e7c2a301760f0416846fba3c61bea07fc17700720ca407f44318182473203dc065018601ea1f6c04308610f961f6867907c91b5e3e986d6a35746ac12991cea4e701740588271006201c2938c067031a497a937c0dd005549b60c180a8a4d7108427350ed80d243b2934c2bd0bf9499e1389265816246a210bc039042d1b062d9914c81171b0404552638182475a930c0d3090202a292fc0d31583120c0544aab95560e8c560525d85ba02a292dc2df015149662558626a4af1d143535131806a44c292ac367069d494e13482d0a4a316343de87908d7b) (ReplayFast.packedGroup 6 0x15caa2bc71924354b9e1b49456800f005c00392e6a8bf0e3417583eea04f1a9c3a284108e8f1d1c0394f198ba619f2716c0fb1ea11e6e78c879b1c5a5184021803d1cde10e48584f57901e127440f4e2d8f36124ca3390271e320274047803f100e517c1bc836903aa512c4608eff1f8a03ec7168f0112613c663cd8493204e519c7ab86551e31519e021803d08a94a7617c929ca8c71954780523ba65a4d3280fc043007a39cc2c58e5ea03348ec169479ba8c21e6a7abcf011e313d36050809d008600fc27385309e8f010401f803d1c563c5c0908f889e333c647a3895909f224c27a3c4ef09e624da78cc80f100e13ac4064f01808600fc2734e2d8142027432a85308f37518c1bc80410f36407c01f8f511c5a37eca31809f013a023c81381d51f8a04841b487f506520eec84f479b9c5a518c01f90191e9a519c1be8dfb007e010c7a3843d013a023c0ea8f01016a049c01f80431e8e010478c86610142023c91b8f570d5e16143cd84b90bfe1702a33c37928c54066a3183791c5a132c6fd812528c6409c1b48043013a010480c809f0fea0ca41dd9092a04f0df4a314dfb808600fc01e8e6f1bf6132c7304e2d807e010c2719463013e027401e89591c5a519c7379469121a51ac406836b0776409c463546b813a023c01e811f034a075470a5469807e00f46fd837b06ca20344638123204e0f4470a5467a8c60de401f804309c62564a31809f013a2434a339469101a0dac1dd88c707463cfaa34c09d011e00fc08f81a503aa3c02a33c03f0086138c486946312b20274047837d03aa20340d281251f8938b601f804309c6027c04e8041007a407c7168f19024a20341bd836b121a0eec46383a32021518ea309462a8cb191c2ee914ca8c700fc02184e3008242148398f35200e132c339865312c21614845546181420274021803f0a621954273545f81420274047803f023e517ca318125024e3cd4a308ef8a8c7517c08f80a1013a023c01f90851e6604847d3946183aa1a3493e8530a8bf047c050809d011e00f410e81d50d1a49f42988e4c843b087401f803d28bb392c0918df0843b00f47064105843a1b34082545b82423ea2865c1d5071e073a85cc0a1011e12d2813c03f007a37ec1948e56a04b42e481290190b02409a85cd0cb216e160c85c50cb8b0a162c8655459808641caa2bc09f013a010401f834d0cae4e6c1dc5455874645d4a29c3c328a31d043f2480b8a22202aa27c1f7289b0b14124544b926e201c0d28902a893010c01f803d1e5a391c0908fa2a88f010401f830106a5511601f803d1e6239240908fa4a887010c02094418abe169aa1fc6ad0e9610e42088009009150f615087d28d2f1a5c10b516f82ea05dc8b7543ba2da0f12a1ccb0509da2c3aa1bc1db286b0abc10b5287893e4a1c3b1543381820162a18d11f085550be247842aa4970afc925542d812a024c2fe542b811e0234a14c3f70055509e0978116a84b115420446218c4219dc312542382ba4d029dfd3bf0bd950869838668a83f057c9a0541d8a964d94873541b89160ffc22f54198282115c28654178f3a1c52a0ac1410709504e50285ad140550463e3940f8f0e15b2a06c6410cc5502e32e863aa81316dc3f154078d2644b2a02c6570f69500e2ac856ca803197427253ff8b7615b29fed3fd0f1615bc314862f23f14ff638d87cd062618ac33253fb8a8e4b5428552178cf619dc90b53f98c7e198a9fbc67b27eb475c0b453f38cba13829f8c5db27df156499b85c4a7db17642ae85c48807100c01553eb87460f129f4c3e7058a182a9f3c7830f654f96329939aa7c715642b7932da65a1e329f0c71706254f7e03280690ba6083c14c53dd84120a429edd0371d9a09b482853d984e23aaa9ebc4990c114f56329866ea7a707241f753d180ae04fa9e7d0df0d054f362e7867ca797175c34153c98f8e4f1e38b921aa78b15bc9e1c78b0e354ee61c7806500ce4ee2935c65924d54f0638b8310a77f1dfc36153bd874a1ca275dc26f04d63aea7edc7c70e2e484a74cce9904da3f6a9ddc5590add4ee60e18168a76f094c2e351618ca245829dac37706da03da9d9c69f0c114ec62e88296a75f094c1c485c7275b1e7c39853a98c8a4ea29d5c72d0e45456e8ad87dea7530cc433386a30fa13dd67ba8fb3029e3b523d2c02d009248ac3d253a78c8a0bf418893a5a35e0cc29d1c64505fa0e6c8b753a180ca019c0b446d58daa1f7a9a3c38d268d4e7e03580670a1d4e7632a939b8d1a19c20f9c1f103e618ea9ccc061053e1b0a9cbc07d072a47329cac531012212e29c9c0d309714e4606c91dca71f0ab40bf86be9baf02c405d8dd6a71b076c0fe538b824a040a9c4c6470d054e1e0679385830a02a29c1c0cf030e02a29c0c2b507a60eca9bfc5bb0b6e35829bec5b10b6a16b46ad537b8bba35a29bcc7d90f894dde86490210b1642ca9bac5b70ae64dce8748664a6e3136c1fe5365807e4d929b7c5590ae14db697b85c6a6d7182c9b4c69f0f994d9e98390d88ee71dcc35853658086138a19acf491e96160c78a432d865a18ac19a5363805a118c0394ff7854a3fda9b0c59d045d4d7e15a83baa6bb01a415d80a8a3bb00dc8ee535b8db2050a9acc56526af196c31d46fb853e0b4437d8258a6ab1234217533b890e4cea9a9c18b05760eca9a8d1570e79))) (q (ReplayFast.packedGroup 6 0x1a2c347828a83f319e40fc854e9c0b1a4c33e83d90a9d1b2e07f86cb04f6010c702947b0cf2146421980a1011e07e42a784b49c0b19e428c9365086602840478043007e00f470281f90a9e12ec30b8e3f1cbe37d470884c90a7a256271fc0410086169428c9365007e00f471f8df91c56407c26889609c7f00f4263843b12b214f470b4e05808600f4700ce471c9610ec7274ddf808651ea365c27b0866028404792bb096d103607f851926ca00fc01e83cb1bf239c4268828a879703fc01f803d098e10ec4b68e171bfa1f8ca4387c706e60d9c38b888d22ca231a145c9670b7a25b213dc043007a09ec3c9828b0d963972145c43b087a39aa13dc27b07961b2a13dc043007a44d473840ffa17251f407f827b087210fc21e8ddf217e10cc21e843f081a010c6f2867d1c0251ec04f809d011e010401f83d7047a3fcc7e390211ea600bc05a812102de011c35386ad23961b8c0d4828b05ea185c864858b286d0a2e145941f1dce053c7bd4ddf81fe09ec21e843928fa10346ef8e0520fa07e42a947d383c21f4a702d47d01fe09ec21e8ddf1c0210fc0218041007e51ec7e390211ea6417c05a812102de1eac1509243064651ac8504e018a8e07e4842457383f60c549e185729bbf10342a284330dd3379433e4545887a0f2e21f8439217d09ee07f8043215651f407f8545081a10cc04e8043008200fc2a38ddf20e23d1480b8fb9016a04840b790b31bca19f413d905905421eac921832321220f2c8f2861f0b4a42d42c18603132d09ee02183d7047a3fb401780430082405c04f808f008e1a9c35491cb0dd209ec17a8617216a160ca1b427b83b609a413d81ff208216bc376c2a70dd9377e07f804328f603fc223947d0a8a151c206843300863ef46ef8de50cfa3804a3590949c0300fc0218f4902de048405a80412912406a6f2c0a1011e51c425b4ddf807e010c7a4816f024202d4020901b0142023c19187ab20b612dc021803f1e92010480d861721760abc009486f934a0b2c4934545808621ba206c043081a1b2c2a2886fa162111c85b46cb808642aa206c439087e10f48638545217d03fe021803d01fe44d47318043007a44d47388043007a44d421a8e6a843b4de43f141f98276006418e816501ed03fea3e8e610086010401f803d0a8a151c07f8e471c4e37c47258e0d027e087421d948724fa208c31f87e30f8a437ca4086810b16206a07fd47d1cc2151c2a290b90866028404e808f0086010401f803d003212dc0fc840d087637d47148e112942048ca388ddf01fe185c2d28e650b06206c0788849029e052c70040ff807a010c87f85471c22027400c886f293a03fc700815f029503fe057803d008600fc6fa816f008238a404f809d029e06a437086cb01fe0ee4729486f80825232206c4330a8a103404780a1096e00f4a508de4881b010401e8e2f03f2010c01e840d1cc5219e16984178dd21c2a206c433011e028425b947121fe01742a3803f007a00cc6fe8e170996048c0b780af082e185c73b82af08f6162c2064417807a00fc6fe84cb1c86105c4378e3b04da148c433486f813e006c1304417807a151c70b803f1bfa132c04e8395283e38140a78523107d10368ee947f002a105a0fcc03d0a8a023c21980a1096e52846f1801d081239c42a294a3063a151c01e8e13015e00fc6fc816f013a00640fc8269072a507c07b8e03023e053c95680310416387a0fcc041007a38ac0218e5f0b0a151c70980af00ba00fc6fc816f081a38fc30b85a51ce608f4437889f055e11ec70f81f90fa51036020803d1c56010c72f8585015e017401f8df902de027c00d82a1081a09b41308e38881b17fc019886f234e510c20654a3886651c433e54a1811e4e5c03e949f8ba219f271fc043007a38faa4ec31f003243fc1c7949b86ee03da71fce431c7e10ec72054998c8a39d68fb91649cdf09bc7194e61807a010c7308e6f087639d2206c40d10cd524e8c887faa8fb524ca4c8439087e51f2a4cd0b90f36260c01e949b12ee16d4a4c8e70a937028404e948112b214c46fd5499a1721e6c4c184fd09e2203c4ac80f31e02224c32e87e31192525e3e394958e2e4592a49c4330142023c021803d096a5254a4990ab1cb9525621980a1011e12d4021803d2156397aa49c043007a1e4a855d0ab0886111485950aba156111c85654878246132c406547f8e961d2489086bf001a040285cc533217151ce00c86910cfa22841c780f6a17351fc3cd9473290e10cc01e90b91cd152462af857ca91f18d4273548d807a0922a45c8530342249aa44c2ad2485521e27b84f9104603c4a42c51310a5520e4b694818cb23c02a3ec4330142023c21e947ca8ff51cc219804328fe520422390b92155520621980a1011e010c25a90aca8ff10f4219843f0142023ca39947d896a42fa2d4c717062916962d486350b4951eea3d8447087a41d2a3dd071087e421aa3bc433217151ce021803d28e651dc723844320e151dea3b8445088651cc02190b289a718c431584d2a8871964a2154798c7e1a02a3bd4730f36010c01e947709ee13e42a1882302763842a3bd473007a010c72f547583b650f2a39c439086e10d401e8e70a8e300742e784088d7b1af422d546f873a464aa36c3f308b54e460ba9390a8d7027c04e83cb077551a62ab856ca7934f24334546183f6) (q (ReplayFast.packedGroup 6 0x4c49b551b85f248623aec75d09c5546690d831105f230baa59c38d2965545e2d48666aa2b01ac1fb951381d600aa8c5d18b0cd154462db85bb17d5543e3c1936eaa1b16dc2dd8af2aa1754246a684fd14b9542627b84fb1471541e073802aaa0b02941dd5503834226fa937c06b07ee49baa80c19b29dd53fe2db85b91acd53f639792f38c7e4bcaa7dc361069953e606e80f6a9ef4b542a754f587364d9aa79c0131285240e0098902a9e30684a77c3a326cd53b615d94eb83160ee2a74c68b0cf948be9178666a9cf1a3c2a554e58c960e8c34154e384521692a70d1672541537e1ce87e322be4a82a6ed21b29b7462c3f152d98c824b649f654d98b62531ca55d4ab0fbd535e2de8662a9ab0e8c5db54d3a43219a2a68c71922c9533e2db860aa99b122c2fc54cb8f621822a64c2e32919531e32385dd0d01531632a84e0a097455c18a4f95a0963e5429f904e9ac3176c2f28d60a987176c2f28db8a157176ca1f45a98b521f1a3c9d0ab0f254c9e0889326a9831a3c2a854bfa55e04faa5ec0a303a94bf697e9167242552ee9bc8666a973103c2c645cd8aba17942e654b7873a3322a5ac7a30b9552ce171829aa96347946b2519f8bb6467aa57c71f0621525ea4b90d8a95b1e7c3f08682a9571f243f154a98bba4e22a53c181015152962da8daea163161485854a3873a4802441c0131105528657a85b715e5527631f90eaa91b082c14d5159a2b20c5241cc01310714bde97b891ca913113c12454878bb64ef2a3ec3a5241a51ee9118682a87f179460e523b8b5648ea943c0b9250d466e325919aa55b02bc95652a781724a9a027c0b9009d1f5e05887d69c7f16ac71f4ddf8b5a377a0fcc64703f13aee05c943e9d333aec74c538f80724e3a93dc0b524f54e56241939484b702c412d47cb816e1f2a195c03106554e360de854ea70f00bc9c6537f8b5a4dfa15ac2b5270d496634792588deb02f437a47b781761edaa2fc69128bd509e0c19426a497063c9254dd7816e375aa3bc5ab26994d861609360a8d70e8c8ba5397818e4e5a95ac187256909fe15d827ea7bf0e449ef54438d1649f298dc285263550de02e8061109a20a43ac8846a6374c6c8eb5411a66e23ba9a5c58b000d4cde02f806125f94c6e049809504c200a422f53018732485a3d3c1fb04e91d6697c81fb26021ea2312c37d0ce90d963d388850c4a22bca08806300ba222c24c836510fe0b2c42b85d311364c6c4534365a8220b144458515105e4cdc44a921707321e9c4428625115e017c0308365116a16f43f187c70e5a0e1c43e4365911614544179337112a50441629217073219dc33d81c307de1e9c4428625115e1264031805d06ca153c43d851908d245d486f8758a66f144444547a78c4a1e9c20385d48f4f189445785d31136229c97c855926964cda3aed3f323751896a1b88a70b9e226c97c87a70eba222ca0882c50cee018c02e85150a2220bc44a846909261894a2188850b7616bc45a91191095510e2e8867700be018c02e894d0a96055c248840123a6117c7455437914e173c44d9435a5f21e8c3c19402a82301740309411115e17442e78857114e226c97c87a90e0e09caa08c06300c2229c48e87a90e0e1e8c3c19411114e0174030827310ae174ca01889aa823229c02e80612696226c2e9885704e6018c03086ff27331e7448e534b8cee16ac2db884b24fe22d296cd2f70ccd4b1632d8353254b18e42d3529f816e001a34bc0c70d3517de24582bd0bed001e0038696a4c316dc2d88cd6a48716e42d985bd1b8d47962ee85db1abd44d652085b1147542ae2a291348f27151473587931ce115162a290aaa33b16ac2dc85b71ac546266ae937d1aad040e3668102a2a706349a050b98c76489485bc567005542c631f919d0d0141061fa929e8c471a44311502183d6454a39ac18301861cd280dc0e124093fce1ca8fed8d1e527a730c0db06724b622fac1e3045d17ce2f980a70be939762ee86830fbe1c943c4832f0c5e163a71fc557269a17749a54e01839e501c0e64ddf8c82155ca0886648dfb162ca1a46b5a3121a0212cc2590dfa4e6210ac27103b60a848d28ddf077e1ad437586f1271a0854186832306fd377e13880708fcf0b2c1e446e9847a15f2365c17b2911011e05a8046881b498437043df8086010432c85a687974da4304404782424a94023432b84e201d2145c3df258909ee12990d483f317742c640ff8bba0e8c9c440338c86199a009c27b007e0a2c009843f087a3d4c21980ff0d960a2c1e59477002610fc21e832b0a324d9482f8de503f200cc88081211f8d0cae020902080270a2c02180410026405c223901a80270a2c021803f00263d142238f4880271b2c145804300264164223905a802703fc14583cb28ee14642198043002604940908fb903f23794880401385420a2c05b80ff02fa0f2ca3b851926ca004c921832306560c9c2068447099220341be837312da47bc446440d8866010c84881f90dd2027c04e8693077500ce23c803302fa13443f380b705421d0c8ee86a7000a011a1e5cddf0517010c01e8e0128ee03fc021803d0516397c01f8df909a20104715851903f24d942198e710b0a25846f285a50cfa4404309868b08190a2e07f851903f24d942198de5051619f4880868b07950a2e021803f007a37d4731867d0992) (ReplayFast.packedGroup 6 0x168ab6dc4e725821382b6ccced187203ec51056d7988a28b407d8d0eadab15649ff56d38b5a16dc60e55cf83f6573ab68cfab20a20f0483556cf8d1650126d3c6471b4d172e22b85caad9b024c04883baad970fd421656c9984a16e45f656c78ab21712b62c05904995b0e2d78dd2ad8312ac22a56bf86da4c4ab5ec6930baa2282b5dc0fb1e655ae628c946aad6f07ec9fe56b58cb6168ab59d28d06415ac61d183c2ad5f176c9b593f8ad5b16e430754b98bb252e2b55cbab03f63092a65c78729955aa6324864b18e55a9ea288682ad4b0e8c91e94e4ad47194c8a756a18a321a92b4fca5d09ea364ab4ec4ed09f6294ab4dc51117e536162888d84ad331a4417083eead2f16ec5e656958a222fea85bc565216d58fe2b3963ead2756dc01556919bbe302a3b5c64901f651ac3b584d4ad1f196485c54bb8c7e52eaa9ad5350add5a3615180bf235155c63489570a5e7485497987deab2b13ecaca555983f65562996d32d26dd49e617c9278ad17196c11485650836169ab44c3bb2d0f0b0c15f85a4ad0b0ddc98956838e021ceab40c5652b45096614f8258acff03ec7a9567d85e212bc31050e98cc643a49dd567ba35e0c429e7d3cf0f5d55ae1d185db2ad51df6045877d0a4159e60fd9660acef0de49f25675a3b24eeab39c37d0ce559c6a3591692aa149e60fd9278a95b52b4b37c5590b8d59b617c9172acd70b2ca2a55db83f6576c13a53e383f64f8ab2ec2cb21ae59741e15173a2e659a69a88310accf144469b5665ab56143ab31d2250811598617c923aacbf025429850e3a1c6199ab2ec69f0e7d596e05284b4acb303440ea9657814a12e2b2ac01312814bfe1ba92feaca7176caf2437b86f64442b28c5db29c9593e1b48672ac9b191c6a2564b8596182ab24c5dd0c15591e0b99598ac8b122422f564388be143ab20c42108a958fe11185a6ac77196cb1d563d8b9e5242b1dc4210b4d58e60d283c8aa97173caa556378bb61822b1ac55f26ad4db69b68664a4f349e418756338c961a0ab18c55d0bca171a72ec64b1cb958be17c8645065d43ee8dd90faac5b307ca968c22ac57122429856298026201ab13d0bf1f8e14fc863562588521692b11c0132c4324b42888936ac3f13dc4f2561d893612745ef561b89fa2f8ab0cc55d0bb2171ab0bc5bd0b66307ab0ac51117ed584e2888bf88797303c5f185db27f212641e5560fac1e27ac27a8bfcac230fa411e83eaac1f13ec27689e8ac1b16f45f3560b984216f45f4560989f613b427b8a34ac0f023404b81d52741427684e84f509fa350284eca3709e229427dad607213a150c7da56078a7a14ec7d856059f66426c29f909eac07158c0fa486f90de21cab00c511148557fe1598260abfb1224af955fb8a223642afcc5111b1d57de31f918eabeb176ca3c55f387ee117aaf8c2330cdd47a601b91e8abdf0df488755ed89f613dc0788a3cabd7196c11495e98abe168aaf3c5cf2669557632d955ca8a7514c34153b38f9a12642de93b2abcb4dac3f155e38bba16c430455e18b4e168caefc48f0851577611a85a4a15f126485755dba0961c0aaecd46127ce435aaebcddf1745575620781f8aba707ec2db93fcaba357442db85bd1ab157466e485bb1ac94a7616581fb2539462e8c58314ab9f1f8c87587c70c5e4f82ae6caa50a2a2fdaae5c5151b015716ae28b12ab8f175c30f55c3ab8e570aae4c5111a75571e28995c58a222bf2ae1cd790a2a2c4aae0c513165156fe0f682df048956f61d19214ab77144c5b855b983365342adbc65b2b6b159c31d55b385f2463aad8c4f11b2556be554851517f50c4e8ab8312ab5b43a433155ab87ee1022ad4c51315c9569e2b182050af916a633381f70b51569658f85151b09568e32c863aab4355b49b754d38c56534aacfd3c5062956762898aa8ab37566c5808511162d566e28a85131af9566605d9474ab2f0e8caca85410a6a0f14a289174ab2b0e8c86c94ef0f8a14e46bad0df22e92be66ba85110a262be2ac9d59119fb33f428a8adaab2314442898ad69aeb35d428a8b0eab1f196c85c4a9b95362fc4ac6c515153d2a6e28885131535562e5f98515154146c62f2954723624e22aa7c5cf2a9d1a7634e8664ab130e8c94e55878c42169411c8454a6e74dcca015585aa8e46c4ac1c5e50c8e1a02ac0c4ab0c4155fe28d8680aafb103c2da84f10cce1f343ca858ca41f155c320920eaaf70be43278774aaf30bc43135577983216bc60f55758c822ed2ab9c55d0bca52e2ab8c2ef07cd55be2eb9556aadb4f0c18a5231a462189aab5d45329c948d691a8626aad3196c1a955678caa45f2a9dc65b2a75559605181ccaac707eca8dd51b21b1486617c92190ccd55863449404a4b70bc492d555f8cb21084270555d84524952aadc1fb0aae556617c932d0ae1555e1628620aaab07242a7555383f6554617c830eaa9f1a2430e554da92216941188620aa9707dca48554983f60c52aa3c55d0bca1712aa2c4ab0c39550e23e91a6aa830b9c149553f858a0a4aa06c5ad281954f623f854aaa7708a42d3553985ce547aa68c3a329a154de2b69535a1d24fe2a99c1f7061d54c6218829aaa5f0504285552d8bca1a0aa95c47f08bd54a631f85ad0cc9549e25594e6aa4b0b9c31355238cb21682a90c3fb090e117a91ed23d0fc9547e1058292aa3b)))) (q (q (ReplayFast.packedGroup 6 0x93404f808f008600fc79b8f2d0b0a25dc32997812cee19bc30a82f4af7b4b9c46497bd06f2245446482f90c96234eb3d88d2af7b010c020803f007a092c79b8f2d03ee16143258977235e59dc48a57bb85fa0e6c19757b9acde07dc1288292af6f174434882eb0c3d5ed68e6829aaf67010c020803f0cb65e1c31c8356af63196ca2357af858a0f9abc0c0430082169212cc0bf04b15afe0f98266a9930e34a644e3f8c8e38fa75dc46f1d7551fe1c596bea3671a4c8d9432b81620caa9c6c68b2719509e2e99780a673036ca1350db8cae436a10ac0ad0429476e01b91daa2df05b48b747db8d264ce212ac2550fb51a6602f8698a72300dca3f42e980be4e4216cc2e905b202a2bd6c56508514d0e1c89342af57094414857a9ab4e100abd3c3910cf95e960689208af47173c2be5307a60e1992bd0cabb2f3f1454631579d856e4e0ab34d6692e8d48d691a861ca6f34de49fc579b814602942fc579981ea01dabcac39d28a55e26088948eaf0b0444273974b09c95df633c8626aa73196c114811106a550be84284d120e1041e083835290270b7c2f8862080ef173cad38813072a082c1739539292215f414d80690ac201dc4bc942f0032544abb2c55f262f196c11495e0a62b3f54287507b84a64a82409c5cf102641ec98a868f0c3e17bcbca53158b9e41eca4881f7080a157c40995a72f124c54a89804100865e1cbc25315811a5e0c33c972ea0f741ec40985cf0d1e189c254861f2b4e10142fe8099013e544a83dc8130b9e569c83d86792ec941ee2e797892f06588c20295129027173c17782f1262a52442af840523ae07dc102823f046208f498b8679102603ac0b2911f0aa6185cb1248138566204caf0865b2f0a03ac07895132a2a447c25a84290f2641ec84e894490270f7cbbc4809902613dc27d88089027204c27e8938a62f173c98a9491040a101417789792f0619f4bbe80432a254c561599315262e158c1028221060e07d298bc5cf262e1014075911f2f2b57cca148978a62f4c5415982df05e20bbc2029799085612d498b978301d603c402c87932c425cb4bca802aaf33101404d80a12e5a5e5405084050136544a98bc5fd096a4c5a1a8c34d046215f431c863506a15e562b18205044207d298ad7950b9e4c544bc8205080a03ac0af911f2f2f57cc2875315af2a07dc1779785040a0b7c17885cf080a03c4a89809b2c0e17f425a9314af2b0b7c17882ef0b9e15f42b1822f01e20dfc02c824a9b4f18fc6d357938b3618eabc8c5190a9d5e3e1ce89f6af1b197408684e6af17064c1dc507ba10e41c481a8ecb1c9641ec8028475087e161405682a7000d5e261c786910cf94b86284850f25c2063405457878cb6169abc2c883120653cc00988c12a3a0e8cb3882f92a3614f438c578381e2581abc0c563040e15f2bbfc5f104cd5df62e792bb0c2a5532bbdc09329795de69cf9512aeef09e41338093014e0af425a8620aeeb45c41e342db85320a6c16d8266a76f17942ae93b6aee70c049ac577184a64ca2a14c15f0a1d056e291941702b6153aa0bc5230a154f667f38ecd04de40da816d4170b8d40a613592a09fa340a49ec8fd09fbf50b43104fd580d650a2759c6790c3d3a7674e902d1d8609bc7ef4e9d9d3a09ac1388eb29d3b3a741368fd4967f0e8c1ce8b3eaedf0e741c2576dae5a502abb5c4830a610ace1598262ac4b5b74b12576984a60e0abb3c1a51f89596e048965aaecb5cbca16861eaec750b4b97576187321ca2bafcfe51d9609c4826575d8312045a823d0471d8e09c47f1575b83ca0992bacc18901c20452babc2eb05355d56b9a8b3caea70d4c1a79751831e045a38cc719061d5c4e34291752e25369e3248da6ae9f58ac287574d858617f2ba5c48d08555d2632588d2ae8f0e741e257458602502a894d129069950be88f802b096a027cb9452bda57a50bc310574382925cfcba0d6450a1d5cfe284850b08be052488f51afaaa246bc469573d828e142ab9dcf331c96413480287ab1f4d5cbe313972f0c3d5bfe12996feae4f196cb96863aae1f5c3cb935739873a309ab9bccd50a36332ab04c3f52e654276b04909cae6b2f2c1298c2281d315f42b0856301d200aab99c303060a00aab96c3072e595bd6020809f2de9460e993918328155cc60c8813ea18f4324850867f218d5cbe24284b4ae5b0c24015572b890612d2b94c5fd0c41438e31f90e28d6b18fc35a504f82ba143a7d4d0071c9a413c79a87ab1f514a9e09392a6ae4f328c1d28c48ae4b41942a18fa0ae4705242875721873a1a149118386ae3f339c2f28ce2ae3b420c33f9064ae371974b8cc3090c75465632e9194ae2f04341a65715873a51ec1c34c2b873a0e8c61557138c8e322ab88d067209a0f047d3570f87460e7461b570d828e143ab85c7250fbd5c2606f863aad5318fcb545707812a02940ea570586120d3ab81c1870a615c061b5834eadff484c1ce94e0adfb0bec17c8c2cadf73f6c3f156f981c6139ab7bc39d29515bd601f809d07720d32b79c07702d15bc6293854ca9572fe424b8beaa8f352aca3c56ef837a25328a6c5db22995bb660284f117d54f46086836727a15bae1cc933eadd3124c0ca8552ab3f07ecacf56e7891a1152b72c7dd2dc71e1ca0156e1adc22dbc27e89d0adc313c427a89ccadbf437ca7256dd8cb2) (q (ReplayFast.packedGroup 6 0x18f4ad947fb8ff61eaa46fc2fd282922f68b5882c8ff714640268043007e146c271888c8f571fec02685890142027445e84bf11be14c43d5891f8a22241a3d5c3230c7a199c3e88741008200fc01e891f078a0f0c0ca82c51f520cfc8088e570f563cfa48fc041007e0e641b3834c91bf013428987fb11be03c441648df809a18f428987fb01e256cc41848bd8b12247c49b88bd29760e9446f4937923e18f433387c521be52eca35839d1171247e2c4865d121a52ec434c39d11d11fee02685890c7a028404e808f0086010401e81d50ff6004c48f89370cba24342988868926f247c02685890ff652ec047809d03aa1984020837f289225c432c8fa7034a246c49b900492e324341d188c6923f16243fd808f013a075433080a1007e00f425f8531123e0dfc79a945b1c99247e04e865b0ff6162404781d50c7a013435a80130142027425f85310086010401e88691236179448f4869a9761ad415881a51f163eec70a922f08f624dc94f47fb8b12200ca5d839d0ff5162602688690b1225c427684fb101a03c441d497190d242c44b886b50bae010443486610b12197c02185a4a16325c44348041007e53ec1cc94ba9e871cb44bb4f0b813a0064740c0f1029520ee28985111075260e0098931080e377c4ad497d9bbe205a4bbc2fb070925c602685891296256628889469297146c02649498a6e182249bc58b216121a62c4804d10d222cc446851b0f35069e05a81a72406012248ac1412419224e28d880c90d34d142c4889306c2236c1bb882305f221a2464c043008200fc7a18f130b163cea434c96d11b603ec026863d00860104434865f0b4a175c34087df0e4a0cc41d288fa912716244b6804d01420274021803f0a6221a48398f3509964212434c51b12d9203e28d88c68b13162432a87e9809a14444aa45898cb201342c486d38a22252a2c4c58900265884026865d080e185417c851112924634a9446159bbe23322c4c5890099177e44184071bbe22622c4c51111110c961bb813e800b0014080404d8c2a260c0268959064a25dc2c4897d0b621774a3c851926c916262c488c9009a256432e8f008b13010401e85df0b12092436989150fd20c7c44947e983ee01344ac93650a3259c2369c1f7002624dc30a8983064a25dc320836d11260be420389710b5a47e22efc041007a09342c4c2ef122a0b14026895926ca1464a2a4325809a52044ac404d8c2a260c0218041007a190c026858912ee0c9444985a50bae177c46480fb101e0dcc126824b058a08344b886d312fa16dca6786fda6d21992369c041007a16244bb8325112601342ef88c901f6203c1b9824d05de1bf41d189148bbf196c1ad9446864b16244bb85df1192196c30a89830c86010c02085a50da6175c40784f5064a463a2efc58912ee013425f80a1013a010c02082f90b4a175c29886fd0652177a37ec0410b1225dc02185a50bae0c8c02684bf0c2a260c050809d0a62438c26484cb28b2424c37e96888bbf01342ef86fd122a5394b85914a8bbf010c0208fff09a2401a2c4c013126e3c2c30a89830c86462c74088c90b12224c33287d10e821f3434f82f9009a1fa4020803d23f207dc0fd824b049221a437e82c505ce24541e4897d0d3a0e7c194860b1c5e177c3e04589a316013474088c901f6203c30a89830086010401e8373049607dc106900920ea25c426585892a69462e30a89830b6a462c49b4e818c2a260c00989371d02462e2d68f0b880e25c2740cf0b1d0218544c18367101e0d6c44984f5002624dc020803d231607dc12482e710d2101c0fd89709e173a0430a898306ce203c1b0891506b6224c27a857f009a190c050809f008200f44be85b1231607dc12482c50bf648bc2ee81211ced3a06020803f069a0e6401e824b03ee013430a89831d0225c42ab85ad0ade1e143c590df0f9a464c264940c9d03101ca8e4841808200fc31c863506a51bf6026837706c2203c07d88c88da7010c020803f06ce4b12192c6151306010401f82f706ae077e1cc90e2809b18544c18043007e01347a284f509e259ec321880f007e010c796837311260d9c46482f906ee245430a8937007a37d44c1831102761c5438f8efd0e421f4405a8331246e0e7c1e086a71e4a472c11e84071e1625c40ed9529042d0136bde81df06ee0d9c1b989151192224c17c804d098e0c4438a90df28d50136bde81df06e6224c1b388c905f20ddc48a8615023e59ec4c18643007e00f46fc92192752076c017839f009a3d4a0efd7bd2cf618544c1803f101e13d41928eff03be0db448a819b01ea21020efc03f007a18544c1880f09ea37e4b3d97bd064a3bfc05a80130c861fa444990dd231e545c3e2863103be00bc3b3804b09aa1a9c355847923964e3c37e90e2864b00fc407809d011e07541e881cf077e0db41b083dd1e7a224c4648f27064a0ab40a6819502c604a474086d3234a4f82bdec03f097e028404e8f33098e14c479a567b808200fc78897bd0c2a260c321836706e6232444982f92cf60ccabdec03f008218544c1880f09ea3c5a30ac043008200fc3cd85190c2a4d944ac97bd1e2a131c78b57bd8f3614649b289590c2a010c02084d10992405a30ac61525ce232230ac6150f361464021936512b2134426480fb101e0df48384615808200f4bde889306ea092c1048041007a) (ReplayFast.packedGroup 6 0xf9a9cdc36106da2ad4aac8a9ea3330bbc98981852332188440985ef0152032422a859d0499443633d8677221a2c542e88a872736483c8888b16a737191c1b68379153e2c5c2d695cea21b155c32385dd28ee46bc2d58787073243ac3d88b170c160de4bd745778cf619dc10685cf0aee2c4c54f8b15221a2c449cd82fb15914e6e1068a9f2a661c6c38a879f21be4fb4a63938f88ae4da628c8508a21b2c541068a9f2cee2c5c9b48ab505f254cc38f87d1221a1f8a9b4c3610452196cbc385a3091e17e415b83af07cd46660c284a701a202a40e782bf23314b961cc97aea58b0944950529f88e205fcb465269836a48fe1d883e4a3f30e64109834ea31b1e543f0516b8932578a8a4c38b22d5260e56d9345159245245878adb231a2c5c4c187c70e2e49a439491f9235248fa8fcc1f7041a47e2934cadb22922c3c1d28ab5240e2a7c8c694dd162d481e1c5820d22d5452656d918d162e18fc8a48b15240e2a1cae78a9f071649a456493bd156a45ac0fb9374a4d3452491fcb150bb62c4a903cadb22922c548c689830f9a0e341719207162548661148246a40f176c85843ab82fe0eac8ad514985de1a448c68b170c7e260c3e290df0c3e175c3418399240e2a1cae78a9f06da4522903c2ef0d220e341f38361156a4ef4564518d962e18fc4c187c521be1f1c3d0918d161e16dc58a869105de187c2eb868316260e64b378ac9074a094c55a8a8706c20e341f3518d962e260c3e38717221a2c548d481f7041a4862886c5bd247d260e8c68a87221a260c58a9207162e1f8c8ef85b7162252445875207acee0de49cd8b110c6e18d48a2857d153e2c3c0fd85ab1fcd45261c583e6930744348d48b0f05de1a448c68a87108a0134313861f0bae1214903926915d612bc9a28b170b5a2c442f88b130152260c0fd8a9f06da0e2c8a4947ea4d316bc2dd8b112cee2c5a903ca870fc62c5c1bc918b049e481c9ec51a985de1a44b1e86270c3e12142fe942d0582091c124837708a60162886d10d16224d1458b87e32a5216d48d4523f880e2baa90ccac923f3484c54f51df8b621f8a886d677162e1f8c8868b150b7a16dc8d4caeb080e2c3a886d677162e18fc0fb918d150e1a4417786270c3e17bc2eb85f11626260c587820d153e46a43ee868307322b241d28ab506c208a41a683e5221a09328d4c71724262b224c1d677162e1f8c31f8845009a16ec57584af015246a44c18399295a47661298ac8a3530e2c5648a9f05f64cb24c1c2ef0d2259dc58b83e707d6260c1bb818713724374581842109c546361c682e3231a2c3c8d481f70402476458b87e32a5216dc2dd8b11162a2bac34886270c3e12bc8e6977f052d4766422804d2cee0de43468b1107ce0fbc1cc8185235e2c54313861f05865e928d7d4a923b251da8d4c2e3071a0a4c8d4918b162d46a61c682e305260a6c8c68b0f108a01343f195290b6e16ec5888b1515d64c9434886270bde0af4257923f01514636171838d04160a4c8c58b170fc615f42af8b110b6216d458a8aeb264a1a4431384a724d1462eb3b837923021be4123516b86b24b3a8adc0bf08e246a2858c5590f161e7cbdc856ea023176cbb083eb058a57927e2d1ff07093eee32591ae9f53162c2c190749ea30a8494f4f438c96456c8ba4f0da5ca12042704f0b8302019c06891de9d0306040a546bb806a1aea560c0cd007a064c5604e1588ea0fcc2084dfb8a7a05cc93d4983830604dc0e749599e861cea4a5c1211e1924de802832920cd23a63219190917b0e64bd948698bae5e023f8c1f704951eae99083848c2b19248ad92148b130134050809d0a62006428585890f3618546fd87ab116613b43f88f0b01ed1fc601f8f5101e2055c43487f08f5737ec3cd850b009a00fc3d587fb10a624dc07881571ea2208c434c1211f891fee289804c8f5737ec32484ed0a16027400c8e81007e3d4400c80f702ae3f1409094928c2b1e6c026888d12da144c41f88e91296177e17d95f68b13013428d895883af01342c487ab0bbe19843cd86570caa1fec40781d701e2224c277888d12e259b20ebc58903ae177c01f803d003203dc1be813e8bbf162402685df0c2a144c41a46158bbe01343d5886909da1854446883f0342260ca6889610cb6231a30ac5df009a1eac43484f70cba19649b28519117a234446084070c2922f6020803d074651aca2a87e5058a1d0412488bd03ee59c22efc04d0f5621a427d85891296177c401c0f11005252e02684fb09da03c440645df809a1eac43484fb0cba19649b285191c2a252c2ef889e9c2b03c43fa494b808200f44a548698f56162402687fb116621a429e948b126e38527c5d46b11f745a490d4869809a52142c487fb0f5624dc434896d0a32197446d88fb28d63936a289746926f013427780f110451eae2c487ab126e393405084bf013a14c43cd804d0ff6023c289885301e2208c0ea97669c9b16243d587fb126e1e6c4598e15808200f44b6865d11b6252ea2a944f2ce124de2c487ab0ff6013404f809d0086010428c894b10d2195c32986550776203c4b083a32122403c2c290a090d34d944b647fb809a249c3cd865510d11eae2c487fb0f561464026936510d3146c48647fb809a1eac29c804d0c7a199c3e88741078a14443fd8937118a19744344937809a146c3d547fb8ff6))) (q (ReplayFast.packedGroup 6 0xb7411185a5222a0faa72fcdf91cbe399c0b784750e85104e2db85ab0a0a397c2098e66af9b26ec4e085b7268a270abe1cdfd1ce25f0c73157cb8d26065423f8552a83f03640a247db8d2606542a78553283e11fc3ed541f8322036c09997ca8fb71a4c2a7819101b600fc96b939f0a1e045ca0f87da9cdf00c49398e6f00e15f2e2918116af930e3c0b457c783e60982778c26d053e0b42701c1f304bd379e6f38e0302423bc2206c3cd2f8906b620681aca9371024013949a87af0f5cbe2d2bb01a612da003c585000d5f0e2658500af83113482052c381b64b0a209c3f308ea104abdfc02d0091379e09381231bcd5ef6322864318995ee604880a5096d11fe23f95f2af67115c28457af85fa0e125afcb3b24362d7abb3c18d02955d860c8811aaebb00ac2028210adf30d1c1a083e4ac43065434996212dd703342a9568d80c2017c74356898af2084237dc1dd04d61beab42c027081159ee204966d8052009c185922484b7170c12d564f853e0b52b10c693032a573c2a980f106ee153c2418453007a58841f2939f22a6445428784b7288e56aab10c48308a6581617784b6abef3ffc1949062ab9f43d42a955958cae593aa9ecb11137a069456f55358d16154a94dc0bd25353ed67da9604aa670384bae551d81920752243c48707f60fb2a49d493034a06844db5493944a067456c52b1886a4ac2a45c50f28ef57f428554478b9e4c92a0ac03700720cca93bd433048947ce2e89276a0330fac33d8626970b0ddcab84b7b8266234e06d811890cb063c08d46738a4a54f428445a9821a04fa20dc0b72032012a084c109165e2d5c3398b87083616a44748b7a90c306ec1c79684883716a45bd8673170e13b45be84f5139e13c45b6886110ca234c5c285b70835234e02b868f095625342a58455036e071c24680a910264a2a2d4c673170e16a432c94468b5319cc5c388d316da16ec2de8b7f170a173cad385a910c2219427e89cf080a541a2d4c8d302122cbc3398b8716da16f45c285bb16fe16d45c0863f0b5258f2469c673170e234c5c285b1170210842db8b7f0abe58fc430886508065be431d48d38ce62e1c4698b810b5a106a469c86110ca108446985ef0be21384273819101524516257805508a9234e21085a5044e1384b3e886110ca14b429780a88ce7234c5bd927516fa19cc0848b2f06fa0da41bc89cf168a2d9485cc2f9074645ca469c67302122cbc85c8b7d0d1619b431e8657168a0be41be8379139e2d9407d88d2a17319cc0848b2f228a2d1417c837d06f2273c5b280fb217145161b48672a1730e8c30a4f2f8bde168a339c6750d122e143398b6d0b663cba339c689170a443c5c085ab0837101c5bf435f8caa19ca084c109170e0dd41af8b7f08361a245c285ab1e5f443c5c0441b82122e1c1ba867486bf0dd4106835f064219ec33c91f30af90d7e31b86390cde19dc2be4109a88e0d7c5a2914516fe16dc2dd8b8516da42e4a3b8b6516fe07dc101941510c221941d1841b139e015c7978b7d25e62dec2109523291e18e4084968ea5e713b49794f2f8956115478fc3f52a0d106e43088652b2a2df425588130c4208c411e85a517060984210841b2a422dec01580fb01b63cbc79c85c31e3d521627d9366a82b50545c187dd0f0e4dbaa3bc86110ca0e2c177947f06da55c40c294770be20ef2a3bd67d0c42129c05482bf28b31694228824ca17342e45b2838b05de51fc1b69571048e061411383bca17342e45a254158bae539285cd4150c7218d4430886501da42e2a0ad41528b219645bd84f501e6273aa2cc86510c21004b99863aa82b219443084012e6643643e290df0c7619645bd95bd28d62df428c9526a5ff015cb205145841a58f45c285bd28290d7e8a28b8706be195c3378679259e51645c2830110c2219497f8b7f0b7216ac5b68b812d1608a4946945b81b60d4a8a2d145288f511c5c0514586b60c0443088650cb608a41a78353031e516c5bf85b70b762e145b6968b228a036c946544987fe18ea8a2d1452891516e106855f064219ec2be545986be45faa27c565084a169aa24c24705be0ee2a23c5ad0b6a2dfca0ac40716d90ffe285850f07fe591236ac6d50d09503631b84e48ef314840a286d90ef14fa62ee85b127794f9e2ee934d235e1e1c1cc87b127d1476624c8af78c122a7e9f3856c930733341d28c748aef2b6c2bb9345162d15de2bb8b1113062a7c58a8b1323b22bda9cdc72925ca57928ecc5b10fc61f1c3e687a10d3e4fb423095e2953f17442e78a87161e2c4c2f291d90f8e54a22bbc9830aee19ec56d8a9f0ba20bbc2e78a87161e2c4c2ac939b262655c41238185044e08a41de4a9f95b6260c2bb8a9ea7c34b9499f51d98f424764b374a9f962a59dc58b863f153e2c3c2db937316252a7e54f8377162a59dc58b867b0cee2c4c57b84070bb62bac25985bd0932431480892dd2f36073a54fcb152cee2c5c54f8b0f15ee101c57584b30b7a466624c9080953f2c5c31f867b0cee16dc3f187c521be2a7c54382e307ce5bac5894a9f962e1f8c3e3872d0c7e573c54f914915922ad41d2910da41a0874422c141263d15de56d81f70aee2c3c8868b112cee2c5c31f8845162a16dc8758559162521168868b112cee2c5c31f867b0cee211402685d105de2a1c589855921d616ec575939b2332) (q (ReplayFast.packedGroup 6 0x169c31c834e9bb7376c70d82711c655f9e04d80990bf244642fe57e58cf219eca9257e38052009c18557e184520b9c2e8824704920d9ca19829b0cf2189cbefc0cd00b14cd62e89334a95f500c9b9878d0c5652babeec5bb0c8656b2bb3c50f2ece1422ad6d5ad28055f6e288851515915f6614c80c523995f5e1c88209052547662dc91d8ad4f0e74b539746afab192407d83a307861adc39e4959873a2564ba357d381920162be8c5230a955f3e2d68a70af9b5b4c60985b1182d5f2e0a68746a3ef19148fb9550af871d143b65257a4ae3852bcec1c30a9d46d68da856cad13084c12441db83b60a8410b5107a20e3852abdc5572af51d1e0598e1508c61d1a943c463250d4c1e3229306aceb0d841a756218b6229aab08c9f503f629b2b02c025045d54fe16f8225049952e672f861ca96f17c4bd2549b8cb60d5aa32c2fb28bb094c1c4536dacea4cfa9a5d0091e6e0ca483552cf8aba17642d8936ca4a70db4ab851fd86f24bd28d2c39b21aa0f0c128953ea28f5c24015511b8a1e454c28450418a2a2912792ca450a2a26e2107c5d3041e5242790c20b1cdf174c2be4e678192073a72fc4912f3938e62e7861c9c6f091c124805706fd105e2d994b885a300d401b803b1be907f605b829f03ba00bc13582d1082e07f20d5c53f0355022e01a80b7053e022a71ac67b02d1388e31f93729c3f0e9417e83829c07124494b4df781ba142a6f7c35b259d37b62d594649bcf418c2c28ffc84370ab410d482b826243d2413c585055a446a40ac6592c7e513c01547db993a0e9462147d788f64d2a3b4c0ad00951c3e0b880bd0d891bf615e82668dcb120421746df86c2486235bc7250ed20cc4206c63109ad0f5ea2893ea879f0de433a425b8a9603442a741afa96e344206bc6fd0c1d01c60178048808f065434983bf0a6601b4b1081530a9e1f6c0d78143008e03d41c797c90cfa141c06b894b00e20f3c72f86d880e302bcb1087db035e054c02380f5032a1a4c1c7867d0a9e01b4be4850701ae252c01885530286120c1df853307d60f5c95d8433080e096c2ea826900e21adc37181ab02e205bc6f9425b8242209a06bc1950d260e3cb088143032a1a4c2a9854f090602bc1df8533079e08cc36c840d04d2174414180d70356021c0b7929704b600b43eb425b9bda37dc12d8dfe81af0a0c13486d9015e1b7c35980d700e20a7c150802d1c4510362bd821100521024144c94d0ba9035e37287110db202bc9294047815e58843ed81af0286065408f86930a9e154c0a983bf0a66011c134838d280e035c4a58289063e205436c83eb01ee064c00f801901ba439c6f3829d02da0b440b5c1ab0dc61c3a06bc0af006201c435b86e3035605ac0b693411bcd011eb1087db035e050c02380d71295050ea2e812702423cca023c143035e1f6c34981950a9e154c0a996210a66011c1df8031081a09bc08f84832f8a0f5c1c580f722a600946f395ff02da38e471a40478a660efc057962102a6065434985530a9e1f6c0d78143006210341378047080e253441581210246392c6f4c5d5051520ae08f88271bda37c41b680f7004a57fa413c3bf024e3ccc1e7804b1e7a1ab40b88e36881b02bc413882b00e24acc35b86e3035605c40b78df3024e3cf20a1c1af0fb6054cb1083bf0a661b646f481952c4206bc08f86930a9e035c1f783e50716064c07b80252d120934b8482bf06920ef206bc1af023e0c7c07b80dd2f96143a023c195015e58843ed81af023e1a4c2a9854f0906054c1df85330866035c02383f5224e410436c8def02de06ac0a186df081a1acc939894a9bdf14cc21983f5224e37bc08f8df909fa37c4206894b04e249d45484def823e049c0908f331cbe10344a546d98db2049c0908f268db3387c6f7440d863e451c88e96890c75050e1df80af03561b7c3598195023e0fbc1f28e39071603dc70180252e1239bcb44894a81af10cc08f8483015e0efcbe283d7081a0e2c07b9153004a035c6f3816d03561b7c36c81431c7257fc71a83811c89207636c8144808f20742198693032a153c1df8533008e19ec1f788151bd3397c4a5cde9024e252a72fc0af24e6469435b80871c6f1b8c0d54047823e02bc1df88a122a603dc6f3802502da06ac372871104ca3bc4023481d903a048470fc1231c81011e71b802d024e011c7904de99c3e048c6f44e39805a049c0238f329c6f38e471b843b1c75389601280f68a0b120cb0241af835e5f2c0ca8504903b3c9c6f7843d1e49205618f857b29351416349854f22a6143a19fc02d00e106be34981950a9e01b4be48553035e120c1c797c50cfa485c1f7833f0ba212dc049818d23f90cfe0ca86930aa606bc1c7867d1bca4ee407580f5067e15ec949975c867f1a4c0ca854f00da5f242a981af09060e3c0c697c50cfa485c1f793b92c42379419f82bf04910cfe97883bd0baa0cfc19b85750c75104e06c8100835f5f2c1df853302a602bc0d786e10d561f6c0ca86930aa65884036805d08661004203844d2f7e0c9429983bf035e1b843b784332f8606544a686e50e221bc43a486dd0d26153c2a997cd27725f240c68413103e2074535951321ce076414e8e5f0a0a16b410b8a7105aa089c16e8e2488274ee41c7853308665f0c0ca86930aa612b42a78413102e2054a8990e7053a397c28285b114ce) (ReplayFast.packedGroup 6 0x742783c061238d39e67838e791cf544ce291941725ae0fdc96f87baa1f75c9483350c78a9643ec2a7485f8abe568a42ec0cf03a91ed627380db2db5067eadd8b2d16aa1ed45a1819f16de19540f089cd10ba1efc5b1485d8736628a0f0c6552ce5067e5aa87b52b762cb4c548b4306f62d8c328921b0e2a1c84bdd91ff21aa07841cd82f906621c5c39d90df10ba217ca3594e52b7a399491383b50a3213242eb983f033e44cc86358a98f6a2d0c5aa95bb165a0be44e698a7a4361c5439098a5874a4582c51c2f906221c54390916116de49d48b98b70b143084c1628246b13f03ec199589d8426452a3dac7b5312b46045b147b5ab762cb4c4a89cd0cae62745b8868b0f6962760d28e6516a9625686d8b7101e26252c4dcf851e2204847135899848a625e15f822eb12b144c54058918d1a0e2c1b89890b12703ec7955891864218dc33855bb81ea2a041ba91372b75623e204802707f20fd427084e7032204cc08a8e61281545b68b6832eb11b0714b4c588b874a2d82c2bc39930ad1e263c481f8b11300dc01a812ab1070e748bd94bb0fa214e4c41588789f645eac42c39d0c7e620434294bb0fca1504c41c7412e8d620628c85390a1605044ac587b83f661e67ed917a8b9718bc2e55473b062168a420c39d24291ede17086911fc105ae0b587b6866f0b0c0c983bd108261ec161819330f262041c780dd00ce1244a3998330d2661fc32d90b70c760cdcb4cc2ed07dd51ce161819330f262041c780dd108261ec033849125ba0b0cb4c83370bfa42dca054841b102010c01e801d058612442fc884128e618442e794249083010c0208193058612441de836310825e1cba6588185865e2ac3fc4912e9961f60b781a8b0f7064c161911500ce61e6be483b8b0ef0c241838402b0eb455407b56098d124ec278ec0432c113c1e0368e791e0e09c478e587380da09b47e8587187fa10a2ab2c0932ac961be061869ab0db176cb37586b826a0d32be1c4790a7a131c20897c30a0161a665481a51925409ec0c846f204d619e046809703a546561109194ac33094cb0c400f801e53ea8cbc1c5232d6196294854d0902138ac31c5c7275a0e0ab49c3012ee65a4aa4fc38d293d5b0e1fe842ca48730ac61e5189a312490cb6185bb0b6a3712b61d2432d863732c30c5272e795b0e2b592432d85617e2db8728b0bb1374284585b8736066c9835169aaa245a4a7258598d2217441758626b0af09441c1585583365082c29c42129c5614633481290d421f3ac27c565084a16821aec30106ba46527ebc4fd210d3b161c882091bdd3ade01380f69d3f3f5c7628e9f04d63adac26c6770cf60f9a733c1811ccd612e5328511149d61268958530a63b1a4c1c7931cb08f0bac1f3584580ba0a7c13691a6b087174425b4af78b56155c57b5841983616c461047d3854e1f4a885c0d3221538360a18e0cb07f0e8c32487230e761f74198832f078a0f0c34280fb01fa0abc05d851d238160f605d91a6b0770cc42649174b0730e9417e80fb09ea4ea2c1bd20d074a050498f94bab06b094c70f5557a2f60e8c3e890e30e82175caab83c2b067064c29858318c7218d41a7582f8ba6082ca48538588e205fc3a1537f85864e12817c03d2a2527e64fc83a3074a28327f0c38f07d53f5e7eb902f04de3f827ebc27104da3f5a965c2b70c2e0bd28cec0bd259546268c4937f233a35a2c16c3f50851606621c9818a5570a8423784370b0a605c3b187490de24aaac15c46f02de048c21a84cb305600448ee582b824610d4c15582189160adcc10582b82de132c10c520981a64822c14c5970b3e18eabc9c5952f2544160b99104856311cc15886bea4130adc9045391816a209e093804884334e4420841038652040c10d40178652161421f84d1104e005c10c5825854a6092368c6d10e9e1052c13c4d10829609630182d48b3b167424783eca4db063c08e4105819e49b2007c23907c90036006800f0209608e071863aa20b11c48825821807a032c054581fa44a00aac0ec191022d606e01798198172012ac0bc0bf0c0e12823e9c0610fa5605605f82af08721f5ac09d32112ed473e8e7816b878205c40b55811850e01f2c07c0f1268160361788627019a093abebc5d105ce5f5a5a9cb4118820e9464d4b4187460e7461747db8fb60e8c1ce8c30967f2cfc5a083a516a5602e2fa824e9c1b3e9c70681251df13c260a18fa09cfb30fc1d28c989cf339e4137826b1cf939e673c826d1e1160260899400af1f060c08b42a980c20aa23d2c0ad0f4959a6b348298a3bb47749c88015082127e6bc789f8b00f0e741d18c2c8c4b1a24312573987465ce2c02c4832cb614c2c01cbe3243632a2b26c6492c9960065198511146d5ffe62597fd8a2a2ababfdd59119dd5fe63a09226afef08a412651a980420844b3491a8afeb43648af90d4afe70834b1e54c98ba65322b34c0212cd146a61ca91a8afe302fc37d57ef81ea0732bf6c0f5039d228634988a087af0f5ca35566985ce08428edc6792c0d0aa615491daa7630b9c30f51a980ca01a49d84e6585f659a270ec5cf235137762c28e649bb717e42d24dd99bb638746ec826b1bb93876136826f1c394a9631b92a48def1cdc37b57eb8132025c1dc57e98132026c2fe52f5829e06a2719c02308111c3e3a7870e9c370e3497a45a78452))))) (q (q (q (ReplayFast.packedGroup 6 0x639ebed98e5996e144c56258e3b1b20e54acd58e18a262b2ac6fccd50a262b4ac6ec51131b7145458a56c987365eba54ac513152a620c54b410382f6040aa88d5112d91636633c91e29f870684ba34f9fa1be4e227cccf9f1f32180c7e14f9f8c0e18047cf58d79816144c55154fda9fa62f2c6acc09154206845ea428b851645eac69c3a30c9619e433d87150e2e437c39d86830786175c162861eb1a348349119174b19b6334bc6911b2b6e4ceac67d73919e944fe32e978d227e139ac66d39f317e541c780c1d71e01540ea818d191626066c53058cb8026512ac64c63709cd631e47d946eb18b148cc61c673262963061ce94bab17f505c29194f6b17b0e744bb58bb8c6e5afaa86d50d16391b36bd7838308261b34376526d81c649b2c5cc6390c6e07cc15c86fd0b4562de1d29214b16b0e948ba52f582da4bd282dc0d120b562ae32398aab07f16acc1f536b834a4daa8cbc377232d609e23c9826b05702f4c15557f8c9255fa778c0b11de147f61c691fc8117018404558b3816e48da963c187258d5d0e0129742a8db11d4a36581b888a606aaaac6932aa95e76349979ca93f1a44a4f584f8cb2613ac10c06b30414b2e06992cab14704c489f57bf815a5efa8f9c2eb23e51da60168768a89f1964a27526986c649a2babc5d12ead5a3602e968cb0a300f48bc577783ca5ddab89d1932e250b6e2e882dab093190cabe415b8cf2056a027c127009d5d5e1c69756ab6f0c1cadb554d8b9e5532c20d80b04995fe62269298a5eb02bc97a441382ea104a0dac1b507c95f5609e97de867f09b419f425f83ca097abcbc18b26b95b0e1e683d50cf90af615e92faacd7129c2e785ef083e5532b0ac68b0a95582e31a86392d85573607590b6a5b74b6ca5f51d187ea4742a81d503033a06945705503aa0628b29b5d74722e2621a9a7c5d72bd5308ec47927c984317448784c1b87363c1a60ac725065d303607d985098070e3c17681bf07dd2fa6bdb98a330b12f662578bb7a516115259cc187309127c61d282fd0c29228e1ca93348ce312348b1407780ee585460640779146308c03b914e85ff1a2c338407780ee30844518c230ca6306c2ee85f30caa2fa46018657176e0bfc7ac913701f60df44f842ff9146308c17f851900ee30849a786350cae194c5db8c1b0b5630547909345167259ac5ec534f9146453c6114f0785fa45825fbc649073a489ca28868497d3228c61182ff03224abc86d8bc781b6045a454c693071e4d3c98e48a7a6d61992451c0771842228cb0585b7080e3052452c4910bf1228eae682ff0a3208745e38399073a0e945ec8bb7070b0d8498e42ff80ee308445193cb0d161a4c6118bd9114a0b2c16382cf1672229c28587e302822f1c3e387d1073a1cb43a08729043a0e141c383c50bc20bfc0b98f06914f3084c2085b717d12296bcb8bf727961a2c611863f0d262f6403b88a7078e1cf43e48665114a22a44f848a7af2e2fdc9e5868b184618fc3498bd900ee308429988a3114e22a41e189f10e7a1ce40d181970f92437c86e86830d0a17842f1877caf2f4f2c3498bd9073a2f1ab5dd7f90fa157c611494faa9ab194c2af94912be257829ffc683097a1832452cc210c7e61042db8c15305e2ce416588a5245d4f2e82f854aa77f17743239724a1ab0df489b505f88fe142282dc48526fd3fbe27a96ba97d360bc60a407780ee27c44548bf680ef2f1c03b905b17b101de1ce905f183643546118fef17d201dc2799275180501de60d90d51846191c7f78be90d1e01dc2d79275182a300c2e79561081e2edc07d97d50d6e0b143ef93cb0c3d01de60d8fef17d201dc93a8c03081e49d4202842d216501de7f7807726f356ac28450d59fde2fa433085b509fa4fe4ae687c72f321e1c60a855727fd417eae6857f1fde417cb518c22a0bf0e745f485ff1146229c330863f09fa52ec87197990cce11f460a87d10b761d04a1092270346065c15293bea0b7573403b868f2f393fbe255807729cd2a96bdd86ef21a922a628a80f11549229627e840717d10f3e0cd90dd051745c4ba3407797ee01dc28a8aa480ef3fbc1e784ab05161a3c03b867d2b5650a21e7c68f115222947f794b90aa50a2e93a911918063fbc347905f17d24d541458c15265e46ac82d84a9079e08f430f43cf8cda195c88c8c1b081e5d3431283cf13e22f6427994d52121416e82d954ea0bf1a3c255861d20b7124491a428ba232300c21993552232306c20785af0aae19347f7868f0ada1e143c7858d0bae2294454861d0c3e19b48d5828b2566195c5ec94d521293fbe28c868f0b9e174460a8b392f2e148c601905f184625345f48553223218642588c1b26aa16bc207905b23ae4a4c76f821104e23fba82fcc030b9e30545fb868f0a6617fc2a9894d0c322fa427885bb0a2a4de482f8fc702d702ec0b557978a4a2fdc28a8aa502ae5e5aa8fc5d3071a0b8ca8f5847871a1a44c23531584b612dc2a5414b860e052c98a523b83f648eac58c56f2786484a767d0391d9e09b48294dd3b162374c2f28dd4b163176c2ee8dd09ca33eb479c81211ca162be32c84e6b15b44a408a58ab8aba17942c7573d8a5e5cf2c54c6fd0521628e242838d2ae24c4c068937eb07f155ca63918d03f1532e2ed94cb28055c969e78608ab77177457b54b9a972189a8e3c16507b2) (q (ReplayFast.packedGroup 6 0x24c241cc01301e220e428a892c924700fc01e813f1c1a58a21d9c0131246230404f809d0766004c49883df0746246a493c91b00860104afb83290996401248dc03f12363cac26590669247004c460879b29e60f7c04f809d008601041dd83a329024d9449e85191bce08723cdd6f50f35247e2ed893e9237010c020803f123d224e2ab840f101f15b49a481f88f370f7c04f809d011e010401f803d077644dc1af804d0f36203c48d889303aa0694c4d8f0906523be248dc35f12360274047803d01de4b6a48fd5f71e75246e89b835f0b11243632288a6920f1744bd34903808601049bb48038bb21822340c043007e408a1efc91f12461a041ef890c8d03200c4918907124e1a04481891aa04742d448cc4d11ea9240e48185b7080e246248dc043007e3d4c26890b2906b424c79e46819006248c48389270c7e199c3e290df298e20d434049078bfe028404f804300825a8c48d85fb0bba42d48118585219120d62eb97811235200e49183df121a200c41a8515120d0f7e021803f26ca523c28c83df24ea249a1efc3df29b2246a401c9231206633cc988803124d64c634596a30a96246c24984072b762462c67c9231206146440189272d46246ca6387dd0f0e101c48c8aad8aae16ac2b6480389ea200a491c923123e240c2558aac923f247c0264aad807a2ab2b79c1bf2de562363218645118d57461bb988c838b07141f754ff8a223292a61c1a3245e02dc09654a785fa0bec5d852bd81f63eea8eec02700324a3c6f750f785720a4a861cce90b7232ca823d5d11b9653fc6ea4fcb80ce529a7cac6930a9d167e7e585432185086611d82190b3e113c1fa842b012a04c402c4219889e0fd411a8219047247742cf86f92d965d2c21590f7250a4af405380a5045e03c427283bd0caa04e4c3283e5252610c4a138f95208e2e545cc8b4716b24fa45cb5047a08e4f6476794c31ba636dc2da98ce9f2b0f947da8f95167e61cc7e88e9784d63a5a2cfd1dd007a0fd42cf80e703da4e7c01551dd889e0fd402c808d012a449c21585970446451a10cc44f0432016422783f504525b2cba5931884330fd4227803d011a0254b96842b0852165ca054011a3ba004410c4e8b80ba018c74551e980be47a2368c6d1020164be23d84148d731974273407588da118c24f86b900e93ac6030805d00c63ac2c96c5d124b132861d28ca0a127424c26884c92121424e84984cb213d64ae15c8296b253132c831592788e6181425042a982f60aa2c92c13d21013e367e68fbd0b163e3209bc68b28861954291813709c9648e2a981870a95648633287c70f42229c13585c6a59f190496745778a2214542bb40d5838e0352c8fc4fd09e22962c8eccb109fa2872c8dccdb28de348a7e4c1251f9164660928f88b1bb54842844affb1ba2bfc2898d7ab22f122c22f5113a2265b728f3c05f23cd64562648412b227062c0725911815a1f5ac87c091014a12ea870d0d921c25392c86d90d1f8214ecb135147807a451ac86c53d2c4d34de69b851515d942be8c4908696632cdc59d8b2f215e2cc2c85d08f1f524022c84cba1175646bc5d35907974e2eac2d58ba0b20b0ed4832590381a612eac80c4bf213a35542778a40b1ff018402e8eae8807509c201523da47a52a2c7ed09d14b6352c27c8d9ab1f7131c2648f3ab1f318dc31c85a2a76319e433d93b0b1ef07dc90958f58b5e51a2c79c39515a60e34572839115521eac58698f1873a63bec778715243563be8ff90df12ee0504c76c50b0a3263ae3248684a3e319e433d91f0a2db45b41e251f185ce47c430f4c238caa308a8f8c3950cf2082c8f8472b87361cacb645173873645cac74d78d26320fd4ba54f1f9e3e5e32c71c39d22e163662888afab1031464c4058d38e5a1c94366832eb19b082c173861f23e3509c99992e931511b3e322839b05fa4e9c18891ef0e2a1c5c39091ff0e7658bcbd783c507860a848b780d9024602ec08086cd0d9e16c48f85885a9a245940ca87150a9e437cb5c5881832a0f5ac14c52b30115f6e0328290af2319e424083b6a2e30f148b887e2ab5358f42af84052b3b5c248bc41378a9e04dc0c18fc4955b010c22a890295572ab4555530d840200aa556c39d155944fe0f6982904520c2a556c3a515593f1612d81cd0a9d2afe0ca9790952b0f1439d873d0e2e1f2498647d98732604a3d5c679317e0e341ca98d907221f6432c865d0f562afc7e28a950a266214bed8ac4952b2a5427b851315462a646ef840715413f1689f8abf871a0e441ca98d90fb219743d586591f8a2afc67e4fc5871a0e441ca98d90fb219743d586590c6a302c7908ddf18112afeb7e8abf15922c4455a93e9162a634c1884abfadfa601cc76921b1cca1c540a88fc48f575c3c55f8c1119aa347463e96fd1f16146428581410f552afeace95a90a262afcc408ad28fb31f64c714abf95a62aa47c58abe8fb31f64c75913f871a0e54ac847d9b1d618fc1c6839119322f4c8c8838d072263ac1ca98e90cf219ec64c804d0a161464287939f07ee1f6489f976d08166334203844d0842506c68a861d1a2e60fc68d58cd99de633427e8a268fb32f4c17d8c3f06220e943ec8714b1d763ac1ca8391153563ae1ca98ef0a2663aac77d8e90a161464c63839531db5f6c65b58eb8a22621456258e9872a454c1ca92df09c9) (ReplayFast.packedGroup 6 0xc740098043007a24f44cb845509260dd44cc80d700390dd618e8017132e010c01e83b3002624f422a849308ea027c05085fb0fe2206c1ef809d008200fc1ba92e7113e0eec46895b907462124851900f1e7a424472a85e3024264447d981631da911d61ef87f110360ecc009893d013e0274021803f080e262406b899906ea4b9ca31889f077623444b082f9074603ecc7d8f4281af010401e863f26ea16dc0fb944d01ad00762038988802f0c741d987e9063a1fc40098017128e53ccb14893d003a13d4a408930803b010402185a50bae004c1ef90e121c622f44604017863a1fc4009809d011e010c020803f007a01340ea801d29e658a4c65893d09f616947a38fc71dfe384c7dc85d70d6a438c23c8016803b013418e87f10142010c020803d003a115436985a508be185c405809d0fe2023c0ea804d063a004c1ef81a508ea13ec277948288eb010c01e8f471c263ee47df8f9b08ea3d423f4c013223224f44a38950863b027c04e831d0fd21a243368657077619543f883b300260f7c0218041007e25444a39629118224c41d180fb1e263cec2c28f408fd30c7448f857f0fe20f7c050809f013a17ec4378817131a4b9c46683bb074648f43f488c890df0c74456889910dd22b61b483b29133226418e809f0afe02842fd83b311720dd445648b98fe202740478043008200fc7c6890303aa49d445c88d51e36162c7ac48d5813e02741dd803d024a132c4b88e589173010c020803f007a398c0928334915b027c04e83bb0afe02842fd83df008616ac45688d50c8e0be41d1916d0b06238a44cc31d013e15fc05085fb0086010401f803d25ce21bc3f4897d066a049c6fe85851bd521be04f809d077615fc05085fb0fe20f7c40f87f50b5617741d190a68fd3048c0908898863b247c18e87f100260f7c04f808f007e00f44a18823132222e43f481a5009a251c17a886f0db122e601e80430026250c22a84930aae15fc02088b904920824add89a5128e162245cc2c505ce269445c8a9f0c1d1fa64c88557007a004c4a1809f011e010471582490fd20bd2715c99110e6004c4a183df03ee15c43c687410fce26943f4c9470fd12a5623093ee923f101c48f497d8086010401f8f171e8a16147a94951a2fa0dd40eb491f863a1fc41d9801307be027c04e94f32c520dd4973888311820eec1d1891f12821a24ab385cf265e24c40fb92bc923f15fc050809f008601042ff891f0bf6248e853901511c7161484b431d9bbe0c744918951002619041ef85b10cca1f1486f96f711c51a062d8857f0142027c2fd94d90bba1a0428c936512b525463208ddf063a248c2d886650f9a1a7c021803d08aa124caf1431d9bbe1fc418e9629080e205a18ec7f107be02740478043063a251c02681d509f606944a88f46863b004ca38893b12fa25e433087f10766006418e979901ed25f63f88013013a023c0218041009a512c0ea84fb1f1225467dc85851f8d251e021803d2d81248e0098941080e263244cc041007a407c71547f187660d9c3f84681808600fca3c8681098e13247a5484f872a0a4a41dc641109d1fc61d980130fe220ec1be894290770ecc3f8883b0fe2004c46082f907be1914020803d113209240fb95512a361c5486f8721074651acc1d851926ca24c244cc7f1002623041ef82c511321cecb5848998fe2004ca4a88c0909f1764453483b86e6220a416d0931e7d1fc641d87f1105a101c1d9837d06e607dc050809f109e22362fc9780909f213c322888910f24dd42d891f7113122264cb93751311213e45989a5132259844cc483b87660dcc416801b080e084411e992d0b1120b6203883b01e21fc41d9837306fa213c41688530a2a2552416c6450cca1f1c38b9165105a1454444484f8086010401e824908aa0b14249888d109e14544a8488d8086010444691650e361a7c30685d70b4a22e44c888c58b62262245cc5b70b562662446c8b30b6e226243ccddf131920ee0788043007a1154255883b009920fe1ca85d329d116260eb8043007e16247a684e290733e241948efe8fe303c4418479b841a092a1d9c8390fe20ecc3cd8823107e203445c96f50fe920fea40840712fa206a3f8c7f1013a023c01f803d027e03c40e947f1808600fc01e813f037a1fc443c978d107e14544a3487992461fc443c803d007e0ecc09f819507be2234a6888c6911b06f4021803f007a2a542714879876603cc4468407290222646ef889e8fe31fc407988b92dea21e23f8c923007a00fc1d9813f037a065402187f120463cd4462942e9e6b010c01f8f2d1e66131c79a5023808600f454ad2b508a923161ef8195118a010441c8043007a132c2648e471ffe41cc95a906f01721b2a462c043007e2a54c948f2a8fe30f7c020803d07321fc2418c8310a2a2312491c03d007e04fc3cd80f3116606541ef96f529a2236a48dc173035122e61ef809f013a0c8c1d183bb123520e601f803d1c1a027c04e8041007e20e419183bb117224dc79948b9813e027441c8323077600f41ef80411246049472283291c4d20e60ca83df10725bd443c8e65117124fe3478906924700fc1d18f2a9073047c04e808f2fde00fc01e8e0c8fe30f1439d87170fe20c521d9c3df0f360ecc4918195007e01041a6839929e6004c04e808f008620e4b1481cd01ea220c54a84f50d72))) (q (ReplayFast.packedGroup 6 0x3bce28a8cea9c0f025405281cc9297252c7038f81024a3bca703c94b1c0d3bde5f689e509ea2f8276acd5d147213d46a14e9d989e14446254e7fa9fe32a272fc6d91f3538ae675851119dd382e1cd81a528763c1a6f8c5b7147e13ec6a94deb984e2d54ab18bbc9bd30bec8b94de5aa1e1cba606cd3d0a22354a04fc09f1a9d2fa669f85111aa92a7e5f1851117bd2696b338d4c931b26345f646d39956357462886d317c926661258247132f032c02c436f86de32ca4c8c9510b4526360fd8b788a2f028c28b41a7805a069a468c2ed11a126260e5855292fb031434d4007800e56724b8c0071f9525b60038f1e92cf001c8bc4961800e4c324adc0072a0d255600395a88807001c2014951800e57320a5c0070295251e003905a9287001cbcb48a9800e22a24a0c007297124f60038be89277001c92d4937800e61da498c007216d24b6003968e924f001cb4947b7800e1eda48fc00723c12436003981e9207001c90448e3800e4dfa46dc0072e4d2356003930e91a3001c92e48cd800e5d7240ac0071029232600394b685b3001c16c48c7800e5e92462c0071e1523060038f0c917b001c72f48b9800e5ea2459c0072ef122b600392e081d3001c0744899800e3f52446c0072ed9222600395129107001c8c14879800e5cca439c0072e5921be003928c90d3001cac74853800e49ba424c0072a2920ee00393829063001c9ae42b5800e0ad2411c00725d506ce00381b2903f001c978481b800e4a3a40bc0072229203600392b29017001c9384807800e497a170c00705c102a600380a88ff7001c873402b800e00aa3f8c7a10f211fae0cd94568f3759dc6ab4517800e0294bdc9308828b0bf4b64839b275245bc1e280d902a2051436b85168da719148fa4681aac22d0a2c4d561184d12560de9534882f3b14628436f995616dc658432798ae16dc62c428d99ee16dc67c41d7aac2312a050c5d12c11027e2888d38813b001cb59408fb20263f2037c37707c901360c081570399010e3479544808308acb5a403da766535a00bd823022d001e00b800706f2005c88880068037157420b401389ea23a2003c007002e004c04f82e305de101c6f44013800e101c04f801705c6010401e801b00260c9200cc69322b9004e07a8018800f005c00c800703861a4c1c7809f01425f142a94007a9e6005c0eb804d000e0db41b080132c52220c460803f89f6525a003c04d29e6027c00b82ef03ae0b14003881f100e3d5c2de84f70c1e1ecc3e493f8800f004c04f80a1002e0bbcc81804d1282001c1e9806f2889001e02694f309f60064020803f069a230432280071e563ff419380f5231e220a003d4f3007e01041a688c10c8a027c00b82ef12820284c81804d058a010c01e808f1e5a3c446f88f31055a02e424a87d7000e229a047c04d007e01041a688c1013e005c17789410142640c194900300df126c496401983ae00643f587fb00de148c9b24019802e00641b6803f007a383403781d70032005c1b6828d0716027c177809d011e010c01f803d07c6073c27386370cb222846f290e5064246243c9893b03ee25049f3893c851b005c00c836d00de075c04e808f008600fc01e93651c1a073c2a38454803300640eb80f680df00640eb80f7002e0db4020803f00de481ca7d91492f620e640fb828d013e005c17789a5132246bc4cc428d80de005c020803f29f60db404f914903ee0f541e997b1240e075c1c582ef007a0a34706881f102e4f9c40d406f83ae005c1b6808f013e0b8c34d803f06de208c439885312da236c07d8e7f00de25521b7c1d7002e0db404f82ef058a0dbc41d8589103e101c40b8ddf0b6e206c43487f08b13075c41d809f002e0bbc020803f007a13d470688c712ce0f4c203895b0b6e4d2a1b7d88d0cce1f3c350883103ae005c1b6808f013e0b8c34d836f0fd6203400b803f1e663b2c49383d302a63e9a1b7c01706da027c01f803d1c1a005c020819507a624dc094433789ea30320ebc1d7066e101ca794337813e005c1718377008200f4125801b01e608420ebc0f303ae027c00b8041007a006c1718377064b084412541d7813e0cdc00b8043008200fc01e82ef06ee0c9436983d303ae0d34203944100265954460893d0b624d2a19bc017008200f41b7879a851b083400b82ef066e0a3446283378b5a16dc4cb428d802e0bbc106898c813f027c00b8041007a0ddc126409f808200f41268849002e0d8414688db0b1200f44058041049207dc20389911092028404f8947134a2234437428d901621242c48947002e1a4c01e8041049207dc00c801b080e084444c828d01ee005c021804103865e7490b83370b4a18fc444920f0d0221e2405c8491016005c020803d0032092412681f706c2004ca7988831182546c41d8f0126ca03dc6f2838f21fd227e34893329133005ca0385889017519c405486f933259844594849802e010401e836d0499202eb1180170d26010401e85530386202c126483b907613f4278880c9077201c27a89309017005c00c93b48e9b1a4c1c7874c8feb1464bce47f190461fd4486881e8fd3146c84246d3802e00fc01e81c9027d11d67058ef7024a3e6a1efcdd91d3a049473c43b38d1e4f321bac57b0cf90c762ec964a81af16c441d401d8ba643c200bc017003a027c02180410b4a02842fc401d802e) (q (ReplayFast.packedGroup 6 0x37ac79a97fb0c8a3cfc3e186cd0336068451b86ed0a321a143ee871701e6600a376c6cd03420bf4322952f241a1cbc399872d0e4a1f9488a983b1a811b3617e8645078a45c41eb93a30dda45b439d85ad09924dac36647c385fa191457587c326d64bcc29e821d0d0a3d0c2d687dd31a61f7a79fcaed1a9a06841934deba2f6496c6f5477baffe191479e868f1e3e0bf43bd8f3f0a321a147a187dd317e1c5cb6c80f322ca2f3279fc68f27951f0e17e864522e20f5cb5393a322da16b428c85d701f213241098aef22262ba23bdc68f064e0654938854e8ddb0bf432283c522e20f5cb5393a322da1cec2d6847d09921f0c39685211c3e1dec37886ec8d9b1cb43664deb99262b0ca788ca88d331a64146939f1fb637ac8bc919b09f63cfc07895ed0ab213ec07a89e52ab2527c4e6519b8c7e32a46a682fd074a03d45f18861233649746ef87230fba353c197868312a2084c2eb96dca2f3313c27d91789bd73a749038cab01ea527c6f55207a40e45ea92eca37307235027edc6990d4b0a349cf8691038603c4bce8553096203d407597df05de48240c98817103e5edc15f82492526233234ccf3d1fb64974352869919de03c4510988724b71b4c3e246998d3203c407a925b146e2794c63853d1cc9496e9b58be3274e048c7324699829a1a6279fc0f114711a967ed925d05fa0a3479e86450d1e03c479f8a21307233b407a8bcd0d4a431a79fc68f05fa3cfc92d80f51842497c86385191e860f5cc63812313c9497e77b925f139a28d40fd8fbb099259c292fc2fd30722dbc0fd87189e7f28e4c1c8d4301ea3cfc5f2525d851a3cf47ed8c9324ba32a40788a0f30d2521292ecc930c8a1a3c0788a0f24ba13d465380f5177a431c17c86a5862214643528714a4bb1a3ca5d8519265653ba2a0c54107ad466e38b872d2aa6484c70f8b7103ee09442e883952a81445617e86450e461f1c3ee97bb066254a4341821301f244546a747199f76048c38c469985fa43648cd90e105164ea43e387d108fa1cb43a08e1f2ede489c14f8698a4b71a3c8cd8abf05153f6e1468c51184e30e47ed8c4f26d645e607889fa9fb7309c61c868f01e203d45d68ff31fb63cfe8638519318d0a361468c5919663cfc57a85131aaa3d2c34992b5317e29046f88d4aa21b094ca564df181f60bf41d28df122c13d2e62c8cf90da61c5417e83270336290418880f317d93cfe1468cb318b20bf407a8bed0da61c5418846d3874a437c8ff86d322e93cee07d86149be31c8c9378f428da7146492f432787ae2114395428da4b61b4c886836f064e3ceca8894a10b6e3cfc1468df1256a3d2a6f8c5b70c7e28fcc1c95b31a92485c6f84f3f8b6e56e48bc8a3e9e7744341b786d324b62bb492e8f3f0d2662fc79d92b5aaaa49c68a99664a4bb1b4c576925b17ca44341938cf12b7228e48bcc0e72519443692d910d24e244fe95a910d984e52645de46d38da646241b78327221a45e42db913f1aa603c451f8df124b944fe0788a3f307244fc6a45179a2f235340788a392a124976c4392078f8e1cb4c1b517981e228e4c1c8d43227f1964c4788a8a21b1b4c1b783272312496c89f85b7273e03c41bf8a3f307244346a4513f8da60dbc8c4939f24b645e4078837f1daa443632c966d01d61ed44a88007227e2662369d25b0da64434903927118ae49741cc8bad2ba62d0c17192091d39497639485db18a9481ea6e8be4a21b32ac6588c27177a574c5aa920705c60e649048e7e8da7496c79e86d30fc61f1c396925d221a4ad234cc0bb0d314ad6a6e8baca4bb1f8c3e2872121be3cf465888e5184e2ef4649985f0c8a4ff4b17821d29524c1c34e85e12c8d496e92d925d256a4e7c8c492e1071603cc1b692db0b6e28fcc1c8d490cb203b43da8f1d084a0272970d25d24b64ad41d2937d23120bf432280f525b652842db828d0fa64b848b683d72d4e4e8c10985190bae03e426491131a914b860cd80f3147d4b6e07a8d36a56b497492d9271874a49c2959d2ef01da115cbb3528f81da4a36ad59766a4e31f8c10e87c724df1464396925faa5e5eba92ec0f52ffd496e07a8f1ea42f1a4cc5f520f85c649dca5952098d26070c7f052078fc61f1486f8645267e32ba8f0c69327a5460e377962e8fa70e9417e863f21c24364a7a87c70f8a1f448cd81730e5a1c843a0847d1c3e0cbc91380bb0fa545e61938d5b19e2438486c86032d7522a60e193b911525e728b9c7f5043944562eb9112864f0c9c628510985965ac279ed73918725ce41d28c929cab3cf472a81211f65439e75b9644a16f07cc13250938a2a34fa699c5151a6542169d583829e773b5479d505b9366145451950238a2628da652cca517be004c699501f8ab2556280ac4f5194d3f6e5d68b43184e3e340fd8fda9fab316427a8c4c9f973c345794fbf91a20f927c6cc5913f643746264f59ad0a03da7abcd5d2a1235327a8cdf701ed105e76a84169e9b066c3f34417995635746ad8cf115da350c51c90dd0c86066c79d87d1245e1d0416583c516e60e6c20b4f4b8a26354a7a3c5131aa93cfe2898d4c9e7735746a188e917c93cd6561851319512b9e57385150a2634d2573caeb0a222b9a78fcac31e37145465242e585ae0b940544f1781260b04789c05904913c3628a8d3c9e17024c8844f019a7e145457a4eff95aa) (ReplayFast.packedGroup 6 0x4d441a9893125514d46c8991870a1549c627b85bb2b6149860128307069e49c41a95255869e0d4c94a818f24525b12929c18f24520ee4bfb85f110261144a7145a786ce08a432d939f24aa169c1a698f9091e042c2f880a912760144bfb42d38e1a0b4a89ec65b273e0ee4085887306a50dbeb4d8c08806719841b7925323124ea401992530b5a16dc6dc86610a2244f22d4d39f06ce015cbc680f12632039c2d4841d083200ac785883b04420932929c36f0452513c930840886df00cc2d685b706de198492993831645494e1b7803324a603d4b695253806616dc1b785ad0c7e36949298a7109ea46446705253806616dc1b785ad01e22c8c3308515227926263fd898901510dbe929836f029a08a432d93a506020d6c1a7935d06a5494e9e580330cc20d9c114865b020e4e7c9a89511060224c492953cb86de4f2c186814d0cb64e929e5c2290cb64e7c1b3810726a24df649892f1a62e0fd4bc3436f806616dc2dd939f06de2c2c9be8d4886df00cc2db93cb06de54349e992f1154d4f4e2db89c109ea190c8c88ad086df00cc330939f07260dbc9be951086df00cc2db85bb0cc24dfc51f801306dd4f2e07880330b6e4d44a8649918452196c9cf8990a7474e8c6cc84f514c54e8e27d84ed14b1071eb098c0e836f04341b380570b5207240e381b7103608941a692290499206e9cf87fb015210748b14033903600cc9d193b38452513c204481b903600cc330918927534b5c20b841d0832117a9d1c03324c3108432e939f2d16481cb1f97890055105e29193f28067105c019866124c24e0c58e4033a74600cc930939f0cb64e9432d830106b24d64114925ca747105c0198a6b1a46498458e8da1079e336a95ac0ed005500ce95a84171b424d446ad84f1273e249c60b93a30065105e2d8841724c22c6433093838a2a44ea20bc65b0b7a49849cf84172752350c11483612d164e0c9d953b58aa6153c29387faa753190c20b865b0b7a4984330939f04520d849d493b506de3b548c88be52ee649729dad39f06c2196c114968b276749749d253a9882e4ad6930881b256a4e0e32d822906c2041c9cf968b00ae259c1254417a4c24e0c9d485bd24c2198420b53a98452196c1b381072b6e2264bb349278cb608a41b38107124d4e9e200895aa707196c930935127064e9607b80dd07fe5c229c1d35125e308a432d830106b60d4c978935d831e2f1a9a8d68b0452196c9cf836700ae4d4412541078612041a9a8c0e712cd4b9e9099351244d49869c1881b24c236849ae80f114d64e9407a8c16a4c316c46ce935d0b62347c0788a6709ea4b9c930538390364e7c9c1838f06c21a4c0e183e907de0ebc1d882ed1eae02a29c1d3830726305c6d080f114d64e9627a90dd27471f1486f8d2319b6646c42294fca707206c9ae85bd01e219849bf8ed519e24b9c655537fad164e7c9bb537dad164ddeadb8888a6bb0d8445452e7873a4b9a7abc5250a1246cc22e952a90372be47ab8db3233616c46d792db1eae2be46d985b11b5e0e4c604919b1b26190c40d8d1526ba333452e937585f613d48c7481b9eae364c57c8db3103613d48eec0f114b9206e973839d199908ae11597868727196c077839306024e7c8ee835b1bde08a440d834f06a6513cba84f579eae4d962888d82a5b74e7c96d4f5795f203d47ab52718762045a7abc661269649c457c836125d616f43308f5726ca4dd41b785df17c94dd6114944f240e1084c2985673062380c94b9327223d4d9693892eb15f216f47ab936517fe177c66253658b7a3d5c114865b06c2146c35a94bb0bae0e64a39535d8452196c1b180572fee092c1719288a4e349c4330934b8a2244ea987c0f929354c262888a46a56714446b652718b7a2be493883671eae4c24959930d8a2233fa959c66125660e742889138a4e316f457c92eb1eae4c249788399256649c2984c66106de33c49b58a38a5e308a432d834f273e5a2c43952eb81e22be27abc661273e3d5c27d84ed14a64b6e4a89206a5674b6c0d292b2a5cf45ec3e8874121c64b8630183c2a5b7438c8bd86032ee94ace97990e314a6175cc295271a4e228a4c2984fb251f175c8715271a5e6342a937d33f1a41497eb4582290cb64e7c180834f06a6063c914824701b621ba92ec30128b645e2929d78707fa4c5a903c2292c7547861d880a8a33735342de8db2a2f321bc8a4517383965a628b8cd3b0a2a2bc288ad5c91aa1444e9049015873245ca7edc2d924113d2e1bb88a89e8f0ddc8f04f3f8cb2623a79ac399241137ae540851516d926368b280768e3307dc8b446a58e4258ba146c28d0d32316438c86a515ea3d1c3488cb305fa0e943258d5d256a527cc5f8a4116f2352c07d898d17da4e94aa9498d9966527c5bc8d6704a6387c398879f25651a9634c8be90d4a1c6634c8be90d321c6457a8f4b19651c666f5869917da0a343478cf91966316417e8d5d074a3cd40788a411842263438c4f358d32316465983a5076a37ac078837f20cd37ae34c8cb301ea3d2c57a46ed830a1b368d081ce8d331a64573828d0d321b343768deb0d223cd436992b5317e1c548b2928f1ded3cd634892b5317e40545074f1b8da61c526f5d17b0f8a1b4c78d917b0f8a1b4c56147c38716494a037c1c900dd1dee29184e48ddb1a64bff46cd8d320a3479e97ff0ef6)))) (q (q (ReplayFast.packedGroup 6 0x33140d080f31cca2ffa3bfc6c30346620cc7045a9838a01442d498e88d87068c0e2930c8bdb068c0288cd7034601440e28d1f1b5e4dac533839d25e636742d493191aae146427b98c085173f0c58841a39bee16b40e2805100664c3c6678d1714be068c27a8d950cba35dc28a8b1101ea302cc63851909ca1384a90985c834718fc1ce8975109617fc14598c121c6199c0cb81a30a3211f43e387d10e5a1d0491382a50d86469c3bf85ed2a5e5dc2987cdf70b5a0144987935d89f61444524530fa61e01442d698830a2232ea987c1c500a216b4969c5111a0149762888d6e9f8714546bb4e818a2663626fbc1c524ba0d9c02b85a90b5a01447408fc325a603cc60580f1199e631c28c8df6a5a716b402884ed0a2603c45834fc39a2e13b46864e81838a49742d480510b5a3a0496980f122f61f443a087c521be18fc7e19191199d3f0e7e188410a262b327e1ccc71f862c1a969c0f101e62a6a740c1c50b5a014468b80f12b2137de2858df725be3a0409f525d80a216b42dd81c519e6353c92e8a3b26d632b292ec0510b7616b46a78cad0b7616b402881c519e60e7497998e91a890716019869100a24e7c0e2925d075e0ec41b082ef11d24c4c0e580a909521884c3f854a91d30bbc9cf867b24aa4c9424288e8a4bb0714019806fa73e0d8417792f125a60f94037848501a212ac0dc80a905825b12797c1c9129907160e283af24ba01442fe893d8922122c28441c5838a4974019805106c20bbcab883e525a60e3c89580d1039e028c2fe41c5a4ba00cc348939f06c603cc98783af076224f4177886126ba0714797848f22c54d769cf8611090a02a4066980d049a0884108530fa4ba00cc177926906c60f94987953f058261aa987d39f25a6231c1f2525d80661a4498783b1264a0d84177867b07de1884068925d26ba5fb292ec03306c24c3c1d882ef0c424e7c92e8691264a19ec1f780d12f6e4d74b6281cf0442449407588cd049d4d76987803305de188434893250cf60d841f7939f24ba06ec79744898a16122488d5351a6720d32987c361261d4cae87c875ca64f06c40a39317a3ae5f22987c03305de4bc6348984d0c3d0b8625a913101a60f920e2c691273e0b84054925503894b4e348925507cd497e9cf894d24be539a2d0c5ef084e1682930c0912cbd497e0e583d3102e188292ec3b1075e494a92ac67b2ef9494e25384af01514916bc986209d6719ec75951458f560a6289ec7d122f53cbe57c85bb15cd15962b292b499fb1a3c9cf881f015249143104b0f8a6226460c6850e91d312c405443938b4a168c24697ac84b712c425480a883bf1a3c12d4107a6560f12028c051020e4eca094c62121ea0922083c03300a208a42109853056a17c4083852f00664e7c8a280a8820f08a4210939f264e2052028c0330cc201440ef8b0f020e26441c988e9025213c477b48e9ad2e2f52094c03300a22c3c0ef8107132233f431f81290d1e3cbc47484a90c420b142a88195245d3cbe2eb90e3073a3c965de85bb17852646114865b132133f611485190d6a175c2d2848d11d12c3e18681df161e3d64083c1df06ce08a432d8107273e4df2587c229273e25449784a35946a16ec52948e98452196cc7c98710b4916fe173992c83bf00cc028812903be16fc32d93a500660144094939f0956204c11482b50b4f06cc4a642b58bde107c2d241df8956204c9cf83670b4e015c8b197f7083e0bc415a92c9027d0146114865b273e0d84177893d0dbe5fdc0ef805124c25f4ca3f821080a30d8417797f70452196c9cf81070b4e49a40288931075e3cbc05441df86c208a432d968b00ae49749308210825308a432d812903be4d44474899186020d6c92a48e9a13a0e4c7928be30b7630221c9cbe10b762ffa0efc1290066077c89e85bf07262f4a2dfc2290cb60c041ad835324a60d3a1c9c22917a2583c79241df825244f40ef83930cb608a454d830106b60d4c1a791872a66142a1c9c3932c1e3024587899083bf04a489e85bf03be23a42898a9c83bf0e4cb0789912796175c0ef48e986b6497a094c12926a233f46858a251a12343c27d98870a261f1c56c87a111d133f609493510b7e34545138d1909ea43743e387a119fa23a64c885d70d6a4e3cb6345bf845213b47924129a6a204a484e88e90b7e364c2dd8d408b7f18fc95985bb0a2616fc57448e9a13a08a479288e90b7628dc0098ca891d342744748ccc9e4b45ec3e2876721be18fc979957f0a360e649ae45bfa73e25448c7931705ee4d62094d351273e5a2c09485bf1e4a4dfc58185151ad53c9627d937725a516fe9a8812909da13d49bf8f2482534d44019917b0fa21d04094839921c60f0c2eb82c52cfa538cbfc8620825345ec3e786a10c7e08a49e585bf27522c0c528918f033604a417b930ea753524c1458513158d4b4e28989b68b7f45ec3e786a10f8a1d9c86f863f086600cc2bf85ff275216fc9698b0f8bae2c3a969c63f0ece08a4a7198f90816526c07c9533263e1362587d17b0f8e1e8487186b5073a146466897b32d8d16fe2df8a5d161e1cdc0cd86b12a2e04b4a6192d2a79708a4b45939f132221cc2eb949b0d6a54cc98f53a9845255fc28d935d8bae538cc7c840b293603e426c513d8066169c1b382292d16015ca9f913ca6a300cc2d383670452196c083939f01e2) (q (ReplayFast.packedGroup 6 0x439e2dd8af8a0f7142c873850e9e7f3cfc079801305de51fc3e1836d030a512a79fd07b09e213f4a6191dd01e222a479f8a34a3bb13dc27e85bb23b9530e83d84f10b76004ca61548fa91e26eaa61d4f10a2a530c58254f19ada530e32c967aa0f716ec83d86450cce1f1c39694c3166a01dca68d8351785530ea4b907aa94b25d4666507ba94a16ec0098b4905de530c90483990c7e2ecc64086670f8e1cb483d8c2ea987004c2dd94b998ea52de2888c5ea94b16eca4694a1a92e562aa47c515148d52362dd8013290b2adc28a8c5ea1e732a461390f3141d51461d196b128a24cfaa41c3a3267d52060a0806d2f9151ce38a8721229551c60539624a8cf187c118861d28c75f042d245e7874643842f394baa8bf0ed45a99066a8b7094cbfa45e78bce43643e8874121c211f4a7796b128af05ccc1e544d84120dccbeb98b90641150629a8540a8970ef4a22c093044e5b12823c0130cc21a642de904719062e7c66d9439a1b2457cc1a4b858b7615fc009917b0f8e1c5c3969439036a50eca8c8b851e4950ee6178c41176640a45a441b586ee06d2a1cc5bd0b76004c330904719062e7cc1a8cda970b1f4c5ea41b5a73e2e1417792551d660f940da88c8884f17bc21385a4a85f2f4c2888bcea833036cc0e53fd880a22229f7cce10b6a32c29e5ce070a9944d689a8a3ea75354c412453a58abe51041fa95e0a3cb093c19d82489e1b101449bc87328164df446a4043981614445fa40138026101c02146c38a22303a021c6c30086004c7868b75126e3c5e20297649e1b083478b4b7596ea16c4b064b7597d616d460e46c38026101c9e593a90d8616f42d88013080a5d946a28d3921ba1f1c3e2872d0f42437c7868d5f23ca57d428c973f195a509c9d28b74a797004c20393caa7cf145452453d38a26297a9e5d3a90d8616f42d88013080a5d9451d8d3901e216f42d88f0ca7531b0c2de85b10086004c9cf8937080e101469c88731e1a22242b1940a9e1b145457746c38026101c3614dcf9ae2145458546c39e1a4ea402193cb0d86010c6e780131b124ea47868da521ba1f1c28a8b230e5a10149cf974311aa3384790948b174a0504a3253cb8b6a35946a485e509ea437435a87c70a321e8428484572a8d3c3600984070086004c9cf93d30b6a10144398f0d27962bca9e9c6c30086004c9cf84051b1221cc28a8b232797502c2b188b2a76714546c453a98026101c36193b300864ea402186c30be6004c9cf8367279616d46b285e5080a5b2c83b8585201608844ad53cb8d86010c6c4851501e22c8a9d9c013080e010cc7493a994e216d451f53a584a65194a0c85c8a46b1a4c877520787324c726f7c20d1bdd105e96b9521082d3c5e9d2867b1bdd24de32e939f0abe08a4af592072882513c213971b126e3f7c78b85f89fbf08140154f17856e3c5a49bc65d0452510421395eb06ce4a5cb8b410f87d2153c406855280df024c05384b88087004c2e78fdf00de49642558043273e24dc3479231021e1a3c45cd3a92469043e17885cf1172196cb1e966b045208f408780a880df3f7c34780130b9e01bca9280130b9e3f7c03786612f3212c48e682e723e252329d4c4910a9501be0098fdf0cc25e642e793a50b9e01bc987c39712f1251e5ef85151531043e087835280df1a3c9cf836105de511c03793330586251c1d888e907dd3f7e0098407261d0d8e97483628b472f041ce8bd286c747340628fde82170d8c1d8810b069908b632d85f1045a168a9d2d5a7273e08342be937f8ac24ad29bec65d2f094ddea9e819b0342297a987c0130cc25e6457386c300261984bcc922f8b6a3a06740828a9dab144c68b4df7a39a0a5a6bfd45f273e5edcc2c8947308d2a8e177889e8d8706dc00941a38abe068a0e2c095014a074a0dbc55f273e068e20288da80672a8c28a8bf4802700cc0d1868f1afe004c4a686730802055cb214051998a13d450b4013806601440d18d7f1fe637dc0db8013038a198476a84fd0b6a299a0e2c051038a004c6bf80f50d8648bc2da8be516e640a4655522f9736304c66b9029a2f61f443a087c70e5a0e74c3c9029244d37de0db8d7f034600cc3478051261e60a432e80f5311e10241fa84e10a523fcc9498211133208942fe8cfc9aff06dc00981a300660714028930d1afd06de00981a300a200cc0db80f1076e35fe64e85b51a6d327658c85151afd004e0d180330d1e071402885ad1bee03d407893770c7e004c2df84ab0a96253428c8195193a4df491784f518022e346d181fb2dfe331a917c6b52ade48ba9bec9ef13ae29bc0fd96ff14313276078863f0b5a28ac6868bd726ea3272009c5ad0b76351451d8be7002632b29bbc033034637dc07a85bb0b5a1a3c0e2805126ee4c3c32e840917ce0fd42708519318e32b29bbc68f19e64c3e25597d09bef16ec2d681a3038a01440198df71b624c36347939f09562534c918e07127612ac4a686212aca17f26fbc03300a2068c2dd85ad036e0edc6d8caef0a2a34e20dbc1b731d10ede255868f22c60edc94546c39a3e16d467845ed8b7652922d4c5111afd068e0e281a30bda19042d48d150d8603d46048ccd073a486c38a8db121be54b2361c1a315f116a636185a9034637dc7e1c4fb261137dec4189758a2232e23bfc221111116a607886c30b52068c3bf84ed2872) (ReplayFast.packedGroup 6 0x3c453853658b7a16d40638013191219148c893eea61f16f42da85ed2533031c9d98b228bdb17b433097990bda031c2da85bb01e2299c27e8013292e31fa90bd5a71111411e5c08d0128b632ea2f6d2170bda1a3c81890468bdb031c2f683638ba20b9c8f8820b06c60a6a2f6c5b50b762c6428985eca42f031c82385cf242e4a3e20285b5273e13f4ad3895b27ce26f290bc0c7208e485c947868f0b9e546c0fb8e1d072e19f2947c5b5002648be55c851518c1485e063922ea1e7144c63b5047818e16ec2da8c9ca0631744c664af395de16c45794fd58026314c2d88c56818f031cc1790309f1b030c14b4e538bde02a23bdc51926f1031e7ea80f50ef6031c0098661051a394c7c68fd501e2485c17c8f3d06fe19149cf840501d60c4438a8721065e084c7ef89989f1b394c063866100263f54146855f273e196407880eb080a0dfc015800711d307b44cc477ba08e031c729866100263f544748b4318ae30e416580f130c21dec7c687d10e823cf41e1477b8cb20a543bd5047818e004c7ea90f31d393f5672980c7002623a482391332f7a4a3c6f58eff22e23f2c16594509ca7031c0098661051a394c7ea801311d24a64349979d22ba120c25b97b901a649c60499270a42f27945f08df117793f56063801325323f54879ca9f05f203c418887150e3e1f4436990f29fab4a6406380131d3a2eb407889fb0cc218fc61392171faa464294cd04723371a4c339919aa51f031c59d48e9a06258f410680c720621984bcc928f11d22b9a947c66120625e64b1e85cf0d2250eca3385ef233757cc88d5047818e2b9a818c0c716bf004c0774b4f8bde188259dc0132ffd03be3308698818f16ec2de80c701de2cec5a784f109fa60bc5af4b4f967660bc06385bd0b76004c6419031169e2c72818c5151b05373e682851515c52d3e07a9497182d2cee59d80ef018e16f42dd80130cc24e7c5a784f109fa2d7c6e780f1323a647c51789db14ea282407a82530cb20e6c1bf83b501d6101481881f30055373e06385bd01de2d3c27891331b9d2d7e6d08a6b01e244ca5a7c013167616f406385bb208e465c31f86670f8e1c5c5af8b4f188e2ee48148c34a32f157c9cf820d080a21e495a822303ea43b4a38826296bf525c5af807717b6516c5e450479b92320c5cf8cdb28b6348a59dcb3b01de031c2de904701e2485cc8f5047818e16f459d843b088e13f40778013208e293428a89c0a08f1a4c90e955503925ee424184b7019a0ddc8cb94bf09ba391a59dc0c70b76411c72980c70b7a466ca4b8077167650e45e45271877a48228cdc5bd018e004c31f8bb9232230d25c2cc650a2a2af2483cbf90a2a2a9a077c0ef305e031c2de8b8509fa13dc4838a62a2bf13f427b8a629ca74e7c8728d7b880a21e25c2c0c70b7a004c31f8b85172e31ec6de8cd304a6199c8af8e1e970b004c51a863f0cce14443e286d3197d28d62888c64920f35ec07898da81df031c2de85bb26ca466a063c0ef305e03bc063868f0ba216ec009949f16a60b9c30f85d7120e08045c28a3521c52e1600985bb16a60ed49cf895b07ea2e1412090e3088e10ec7294b8596a60ed4831843b28bd241e34780130ba20b9c30f89070cc22e14175837f3152088c1234b858d1e174417386270962187c0788b8500523c968e698a8970b4e7c949895a8a5714ac86340c781de60bc07780c7041203bc06383910ba20b9cbeb944d05360ae42d0d43304910bae1bf81b5a866093a063c0ef036a0b9c00985bb16a60ed41759271018e4a3c31097c10b4a08cc11a9063087e3912063c01316a64a3c17385d127621884149829b018e0ae494c85a485d716ec0778013036a0b9c2e88269097e0bac27b8d1518ea30243678ccc85d7198400987ab05d6080432c83b516a616841bf8b85288a1914b5f8667052e1f14a198721049a084cb17832f05fa3c922d0d39f20ce08cca27895a85d70a4c15c8247049204f41bf41b581de06d43488c2101de5edc2f8985905d60e342e8820104ce4ba414b41b5af6e17bcc2c9757018e12d2077c0ef2c7a16840da820d11d3173c3309799261d06d62d080ef2fe658f42e7868f0cc25e64a1d94670bde17c4af981b50d1e41ec33e8509031a23a20dac68f273e4874aaa84b1102e06d22d0c66101de5e64202948d0abe16828eec51323b95236a4685ef29e61424241848d2a9953cea90952b2a995236af98a88a8774e7c2af963d26cf101432c80068b4319642d095f30a12143c31d852f01c9477628a8c5c95132c3c28440ef951203c40778a35802613c427e8a350cb2439e2048f3f884a1ed2077ca8901ea3cfc2dd8a8901de03c400990e70c8a199c3e887410f8a1c848ee80130cc20dfc2dd857f07464384b5887d30bae0b1431084b12d8a084cb178bc2a3bb191433387c70e5a326a873c0f1140613f407a943a81df2a2479f91dd0b7615fc0098b5301de2e1432286670f8e1cb464d936721cd326e5b48d21306a326a5c2cc4118ea280c9b58c2e81df47740778013076a16ec3308b8506fe517a9b3d3670fa6069450b50e79a2a1f4c6664a899e7e439c2dd80f3151213f4a474a8981e616eca4694f315122c6c56e945b159553cea50851529e3540452354a18a2a33fa873d0e7291a16ec3478013294213c4a7894c3160953c62dd80130a2a35b4a61c523218d))) (q (q (ReplayFast.packedGroup 6 0x11fc88d4a7f9e560494722465fa272145456841cb8cbe03d400981cb14fe35ac32fc033039629fc9cf866100261744173865f30b25f943108d8704023c6ca168b948cbf072ca4f81cb05ce29fc2e88033002619849cf865f072a3c946c3465f8066072c1738a7f0ba2004c330939f06c62bec1008af30f56381c8aa865f2e112bce0e58661002600cc2e88a7f05ce2bcc57d8201095e2e5637e8df695f7361c71b86f9272e0a42579c1cb006629fc25782e70ba2004c330939f1d662bcc6fb86f9274e0dfc229824c94ff072c17385d114fe5f943108afb1aee08245ca80f5086135de0e5803314fe5f94173862115f61744c2c80130cc24e7c6bb8201274e0dfc7978fc32f2609347eac401205d3f0ebf188889e5f4e7c2188e07049a16542cd97089e3710044444e07a74e03da53fc1cb0ba200cc2578e071e365edc34890ef071a0b9c2e88a7f15e65dfa703c3911c0d3c6e01981cb0cc20b9c2e88013273e3c6c1ca8d771e4b03ac20089609e37004c0e58033095e19849cf8f1b04024e9c75b952b22353c6e17385d11aee38dc9d882231e49394e21088149c0f174417382092fae2e5415c84510b4a184cbd34db19b621c7c3e886670c8a190463f4db1a42655446174d879c6e1be41494d7988a257726b5c2e70ba20e446b597d69aef43dc71b4d6b8df208249d44b95a1ee092257dc2e70ba20a6c14b82012efd2bce10097b494ff0e342e88df6903716b452944a38aba4eba1dbc6452ae90a2e3208af2839700cc20381ca81d34e7c07441cb8516072c2ff80330866206c29984ab2dde1a3ca73894d22ba146407a81c123ae004c330837f032a05341db83b52e26419476391bb009a119c3ee80b31e563dac2518a7f0e2e05d406c876124364d6a40dc81b0516072c0788d7901ea2beca528fc318122d3e78d921a95f716b457d89d709f62e5257dd35d1b6e407c605481b8516072c40d80f515f645ec3e286d329492bee00985ad15f604242888b9495f745ec3e3872d0e2e2d3cab198351789206e009881b01ea14440848baf185261ec62f481b802635da1dbc01316a616b43ed428b95f6072c145868f006612ac9cf94e7129a648c6b5930d00ae458c1db840109b6206c4ad80e712ce04ecadf4afb851600cc2558afb24be1f0a57dc03305163cbc34784ab0a96454c83d428b8066101c0e58afb00262be4ac98a7b0b5a565c1454d798026504c27d8d7798ee16b463a4d6ba85a59f257dc1cb077e2be42bb85ad1aee144c57d45f585de093c12685f505820afc97845a78a16142496f952109c50ad60c59340839700cc0e5939f0b4e00cc0e5801319fa4e7c200888904460ad422f8a8899fb03c449d4b75880221e25afcc2d0a2230a249dc65908421ed22d3c4ab0b4d149e293893a969f01dc0fd951b242630ca59dd8dd0b492ac60c984e88b4f204c2d385ef083e561a182c3052db52a1e17786912ae20fbc0c283bd0be2089ca2c8812928f024c0488095037e0ef43db41cb80664e7c4a381cb150e12ac34794e7129a03cc4099923039a381c67e805508aa3c742cc4a87839600cc4a39593002629ec079939f0746565c54389b901da100443c892d160613d4aab94bb1527146482f4a87ab2e1454522819b07ae53bc28c84f52abe35aa53dd1dd14f51b3664a98351a05072e4a3803300260e2ca3f836d0f86061454381cb0d992a1e1778691273e015cae8824d044e494c5a780a8928f00cc20380330026251c54d84ab129a539c0e581950a3229fc28a8a9307ae2a5a53fcbaf07ae2f3a53dcab10a222ad24a3cb3b16be00cc009894714f616d457c84ab129a6204a734a7b806629ec255894d29ce065428c8a8707ae29fa543c1fb203e59c45704a7bab8a407c0848511150d251e55b8abb128e29ea5afc03300260efc0e58af90aee0424558901f15f92cee01985130a2a042459d8b5f09562534a7381cb032a14645ba83d70b692dd60fd901f2ce2340a5afcaf9203e35e259dc5150026317c631894783f656820e5c2ef0d224e7c255894d3246204c31081cb1ca516d667f80c78a2a2b72019c03301ea031c4a3803301ea16f406385b52531031e01980f5273e00cc06385cf2b4e08349bf97a2818f2cec0638db10b5a34da074c20d01d12cee01980c716be03d459d4b5f80260dce1c885d12fae082417386f905360924123837328652cee2da85bb0066031c009939f193a173c202928f10f243942f6851515722c845458adf28b62b32579c6430c8a31b22f6cd87208e3182019c0c70bda2dd40198fd50c8a004c330828d15e62cec90b85b101e22d7c89a8677298645c46a45217818e00cc2f680130cc20a345798b3b16ea3f5432280f1226a2d7c33b94c31a8a45c627a95b29677027c2d88c0c95e717b40198947818e2bcc7e585150b6234e22f6c0c70bda00cc5f385ad17ca173cad38405273e22242f68033128d17b62f68b3b194b173c5afc405273e485a2f6c0c70bda0d8c59dc03316bd17b6019939f0bda4c3c2e7840516760be49b2868f1bd645c42ae867d194a1454ad3895b20f62b0c1cb8141288e175c9d74ca5880a00cc9cf95a712b628ccc5f8ca4a6cb00cc5734b3b80662cea987c5ed0b5a00cc69b45ed8066031c6d84033818e4e7c2dd85b50bda2dd460985cf080a569c44485b5006517b62da85bd018e17b4987936509fa) (ReplayFast.packedGroup 6 0x1a5c76b8153159629f4567827121d12bce31f803309fa13c452b89ff13a2284c905983495a303d434790e4951f196449d90e6951b03d457d45658ace1592166c2b3048d072e07981cb0cb60c04114835b06a6036c180865b06b608a41a78353031e2bcc5e341cb951a4e7c166863f0066072c33187c70f8a1cb407a8a8f0a2a32fc3698b84951b0b3431f80330cc224ec1468b8f22be198c3e3872d151a144c07a8a8f95a22c9c55e9835151d072e330991f03961a62546cb971b7a31ecc1a8cd2924f0d6c32d822906020d3cbf58926859b0b34180865b06b608a41a980db15192bce9cf892c951b0c04483d39f10d121be180865b06b608a41a9811126b221ba166c0f31706241c1668af293b300cc1d18d6b21ae2a34c2a89d8859b198414680330c7e346433187c5059a0e2c1b686931152327c6d086d32f41368656785151979327e8cf92e52d5d0b36019863f0cc61f443a082cd1b4200cc31f86630fa21d047018c9f22122d72701c03324b6198a68cc4f109fa284c4ff89d114a6295c17e83a504a6176c2ac986295e715fc4838b83213a34641c5836d273e03d4076911b07ee2bca68cc63f0066198c3e887410f8a437c1668d1918f2281c622936b186534667018d191a1e62dc64f4e038fa6565c8848b588df700ccad642cda7f21f1c3d0863f233e176cb578b53167e59bc16690e90596094c37d4b839706241c5c74da1986636845a64b8f81ea44ca5c1c0f301ea241c7018b8f006619a43e8874114f6564c51a8b829c07196440480ed0f6a24c478e863a9b5f1094b6d4da1988a0b2c9134d9f873a467a6c3c3a51e0d360e2ed87b10fba4f843054d6bad621814870440d81f610348b04c7796a649ba5c7c3bf006629ec32286650aee1f1436998e497072e0c28a8abb151a44245704b839a062e0c8848c6295f700cc53d8af90c8a4dccae14907a73e072e20088790d6a159c1018223039607d235ac401256915c6a2d96c9073653d40a88a851e0e26a226ac1c301ba5f220e5d0ed056652242d24051ae164cfa01fcc770a223182019cd8309aa004c019803f0b6e01442d88c7f1902072c2b889072972176c87186b50a325e745a94571802600fc2db805101ea52120e5c93b1ad501460288afb0ae101460288d83007e16dc57d81cb16162e3a6b6d30914b92e3e5c78511292e2fca5c7d49718112c2eb4e969e83972bec4838d83002600fc2db80510b62072c019866119fa4d2c6d74afb81ea01447924a678bb655fa2d4c5a91b5d014602884d581e615c2028c0331b0600fc2db801309aa2bec07a8a6712762c2c27a8bff05f20c4438a86d300a12c2e53489ed05f20c4438a90df16161fd4afa4a6795f616c42db8a6709ea3674291941720be2c8e0ab854c95f700cc2db801315f624eca4784f5163b35b458244d58066360c322803f0b6e004c3308b1d1276234c59189070cce1f1486f84d506fe2c2c7f78d0b146a367a26ac6450cce1f143b3872121be00cc009893b0b6e072cbce85192bea29a426a8d9e964700cc2db80f522722c8cae58b1a964728d42da4b1d9b0600fc0e58afb01ea525cbe64b0b94d259445144a358bb643824e0c091264d1b5617e945c8c6701dcb288bd6838f19dc33c8292807f00fc0e3857181e2241a0e3c0f3007f072c00986330d9e360c31981cb006615c40e3801312763cbcbe6803f20f5071e0e586330ae2071c9d194968ae303d42b846cf946a31ea319c571039600cc009863f01ea360c3198a091b0e2ee467e8c7126ea30d2319c0130c66148c36797590a151b3e271952125ad18ce0e58d830ae203d431f86cf14ea29ac52c89f30ab2407c17c89db0c6628bc36a95b28c670e5434981c32f3a0b8c28c83eb073218cca5d46cf8026234c0e58d830cc215c407a8b0b06fe27047f78da91b42301480f94970d9e3322585c1cb006615c407a8d830c7e4e7c349838f03865e748ae8b0b09ea36a487b8da1180a407c5c782e307d6064c70187fb057e518a585c6670f8a1c843b384d5292e301226ad79d0a321a4c07d84d521de18c42ea916105c64c024e0c66106fe28bc7f78d10855b0ab410b465fa87e01da2b8cd83039600cc00991350cbe270455e8ae3164e2c7459185590b5a24ec58590dd01f613d43e387c50fa21e1c86f87210e8221442b883a329de51acb58851f0a3a5664196465f8396004c5c281cb0cc2197c9c151558a464b5c82f93cb08bd44d64838033273e44d289cc69321c944d61b6838b01da100457950f79b4216b46d2465f839600cc009893b0cbd4396339911b0802117a32fc66121ca145432f98391ae1439628a8a4ca0f75f3c535502f957a2c9c5478ae304f62b42579c8790139241e019840715e6241c2db958a920f2bcc0e5890696472bec5914af395e63606a7c907a95e7004c0198f2515e6101c87285b7290a015c82385b50c8a43dc28a902f1b0143de322902f1635439601984070396004c3308b8505f20c4438a86d30cbd411e349921ca05f0be42ed945129ca45a416287df03ee0924392989c9f87148caaf46d5874618ce36a84c9098218ca36ac6d5098a3d0a6b6c5151ad93cbe6d985ad1b713c960e5803315fe16dc2038af896472c8c2d68b1c9b0f004c64185ad1911360e20380329aef360c28a8b1c9ad731ac27a8a02972b0e341718f4695f716c42db8c9c95e7)) (q (ReplayFast.packedGroup 6 0x616c0cd8b5707920b1474f43738f8e14543e287210f9a1e543968571065232fc00d8cb4865329240cd84768543051406b8b83051600cc33187c70e5a0a8456a8a8104f62b0a0a2c033028a0744194414589b214cc1b9814519e913665788afd06e6144458944778fa21d046c487e717010a861b98b8305160a8456f8ad90aba11da150c0d702560dcc1068b83051600cc33184d705425e8cb05807f0f8a1c843e687530f8e1cb42b88ac5158e103c86684671dbd0a86019866305421f3226bc7c70e5a2a2c13d8acc86e72e0c14580330cc61f143b38721079e0dcc6878a2d2dae103c20684d909ae18b433f957c86e72e0c14580330cc61f141b98533028b2e0c14580330cc61f443a087c70e5a14540a28cbc879f368c5378d271836337a1b9c7670e422b844df8b211612103c1d1840c8653540c7e3412b82560f3c077412b81ae2e0c095832906e65284269c28b0df50ca61b9851529e200cc14586630f8e1f1439087cf0d421f443a083730a2a1e8439687872776156c2b88a1125f2066cc2a83c931120e841cf8329167d11de2f2957c86e70a2c01986630f8e0dcc07780330cc61f1439087c70f0e63d42c743738f0e2bbcb6a8b1886530b2413592ef2cde11dc35e42a185420bae34f87950bb2006cb258a84854300cc33187c70e5a40ba095cb83051600cc33187c70f0e04ac67a8d2731ea3482095c28b0066198c09587c70f0e0a84019985b19be377c66c42a194de28f4c7a8a6882571f1c3c38af1164263d458d40d79706198406b85d105ce04ac8f8820b05360dcc175412b85422e0c14580330cc61f1c3c38661051a04ac19484d3172e145414591911851134e55c8ddf156d0ca603b9191186504ae33080d7051a0a841bf8b83051600cc33187c50e42134c2f3812b03ee43a46d88bc317fe2f5460d89ec8257525c331851505ce1f3c35087cd0f2a18cc2ae87d3042609140229433052209445e797f513c2066cc2a832902551f4e2c8840f17dd18ce5eb89ef30b62f122f3cb8f0b1f26ec5828add18362b2a269c0330723198c3e3871713190a8606b82e717060a2c01986630f8e1e8418682092fae0e4412886f9054224fc269858f2c6243ca2c7cab70fa62aba269c0d7127e08241c880ed02322e0c14580330cc65f5c12882e7061a1be415084d30066198c3e387a12c61134e3e290df09a6074476a937710725082269cb11160e56f456f42a18ba20a6ca1985ff04d23fb40e895031f023e6c7c48e1305424e1c05b886683f32b8c0d28b1481af1984872837f1aee082c5c1828b0066198c3e287670f9a1e540fc858f245e157406b8c57188e2ee455e8c711412103cabe9855231e19fc269458f8066198c3e387170b1e459413488af17b622ac2f3458f841600cc33187c521be1f343ca80d7292e18ca06bc55d259e176406b82510b1e0b14148821324ed07e614580330cc61f343ca8077292e31546438c8d18de103c8c7862f03f143966bb90e3a7be1014a1392b49aef19840198d771a31437620790749aef03bc5c1828b0066198c3e687951aee43746418c7f1902006c63550dd81de0a2c01986630f9a1e543e387872806321c6468c6f0aae57526bbc0ef17060a2c01986630f8e1e1c6bb9403006603b408c8f5301de0a2c33190dd01f6377c5374d778066438414586630f9a1e5458e8d7700363272870c033163629a4690985b19b143763e3878731ea368a3bcc0a70ef1435e1c696f2867f02fcc934085815a0cfa006c0850019193605e864c835702f40d5452bb05214aa020c567008141ee09d91c6a04f1a348fe501f81a24b1a7f7c0272e853a2e02f8e8a9e5f0d0c93648c18c9260ea10ac02d0429052e184814a816302c4c2246b78ca21ada3bcc09b118105e60bc87789e4b10e48134ed7858a61ca007c361001d0036041800c9c0705cc8ce4dbd8176473a3ebc2af0fad193623792b0835705cc0d5401b8c9a006a6d0c03319025adc5a64d79af72046a2adc55b0ad935ae3308d1986fe421a64fc49921ad2e5eb6a8bb2971f19a454bd6e30f8d28d654b8a35154d2e0e0c78b758cc22bee1bf8033210d1a665fc8bcf146a2eba0dac36d05c61a6415c81b48d9b13f43664af389fa13c452b4a4b83364faa493ca4b0a2a26fa409c29b05320b5c1334699a6860824122943300b24f7404998ba884f446c22f80a5268212221adc2d7048d063e0c7982f06b603b407a928c836b08240da93dc86b7063c104839106b61744beb82e7057203d49d441cb8cb2072a1add39f0802063c10480ed01ea2dd40158931044607d412e97672c8a533459d41cb88425b6a0c7c1cb232e063a0e5c407031f072c0c7947f0d320d6c17797f704520c0432d83532672109c1a783af01924b2403580f52235063e34c81cb124e0c0432d835b04520d3c1a9818f04520ee491485f1102654fca228d79048d1a6607981cb0d320e2c1b6947f2ae206145434ad1839e0324068924504992a1eab882ef150e512a547c3a330a92896681851515c11b362788a248d332a340e58661151e2b4434c80f515e615fc36683cfa90a1f4c28a83cf18751f4e55997dd15750f3e28a89fd18b60f3c61446cd806618fc57986630f8e1cb43e985b50d9a1454ad68ae08d9b1b345b24acf967e2aac28a86cc8fa700cc31f8af30cc61f443a083b5074653bcaab87d32d62) (ReplayFast.packedGroup 6 0xa8419489b10a2a288a150c39b06520a8432280330cc203d426b86650f8e1f3438b869f080e5e648b289f3138a279c64f89e489af03d43228e7513c50e6e194839b006619149b9948e87370ca407a80330c8a19943e387170d7a45944f643298c8a035c01984fd09f60ca426b839b0cca1f1c38b84d90ae2101c8b29133080e03d45de457181ae13d427e80330c8a19943e387170ae218cc3a9cd3315d118ce07a916517c115c6203832889b3101c65444d78652035c27e82a10c8a00cc2038b630cca1f1c396983519250ca606b84fd065203d426b84d90ae203ba26cc0d7065203d427a86fb1639135e54683298c8a00cc19486650f8a437c3e387170f0e035c27e84d7280645945f2893b29ca179460944d781ae13d426c43298542191401986650f8e1e1c396940319350a8619490e309ae0a8428a86fb148d0a8626b82a10c8a00cc9b989ba8bdb26e427b89b289af135c06b84fd0652191401985ed073619943e290df0c66101c0c7893f196203fc656463381ae13f40778645006617b433287d10e82292c31946fb80661af632293728c6700cc2f680d70736135c27a82a10ae22b1a2f6c0d709fa0a842f684071dfd17b60198645054217b433287c70f0e1454a018cfe8bdb4dcc56e44d781ae13ec27e82a10066135c2038d350a2a2baa26bc64526e62be2194c2a109ae0ca42dac645006639d22c7c58f0a2a290c2788a328b1f26dc27889b289af135c06b84fd0542191401986610cca1f1c38b858f0b6a101c8b28ef68b1f191401986650f8e1c5c3c394030ab74594ac544d781ae191401986650f8e1c5c2c784d6854303d4150855b0c8a00cc33287c521be1f1c38b866122ca179c4f680e9290627ca2f3c03326e50e6e32286650f8a1c8417e839b0662048c983455b81ae13f43228033054219943e287210f8e1c5c2ad84071e7a4c1c091916506620bf45de458f89f613f4203916517c5156e06b84fd09ea191401986650f8e1c5c3c3866109ae0a347f984d912764594a0190ab277a2f0a26cc645006652649b98bfe89af13ec32286650f8e1c5c3c3916528063022150c0d700660a84506864509ae3fcca438a2e89af289c27b8a21080e4dcc51442a181ae13ec27e86450066135c1508ff30cca19143e290df080e33dc79e933e89af191401984d71fe619949b987c521be31dc69144d781ae13ec322803317a63264a5391ee8543101c6774209833607e2074c4072f31035e019820901ae311450386690f8a1f4486f874101d232341508abb03361f9c5a684d7305e321cb7b8c3289af082406b855a81d3082406b97a101d2082406b8c8109ae368403b818f09b1135e019820901ae311450384d7157644bcc2a44d78412035c7f984d681af179c2c782a10b6a035a2f3c209054200cc33487c70f0e500ca4245b5880e44ca2c7c209054229ea269c2530bca59ba1c8d73d25ae148c14a87ba863b176cb57919f2bea4a7c3044209863a16d42c784d3041200cc32286630fa21d043e6869f13b200cc53a8a8f164d08261c88209031e035c3d584d30b1e0c742da80330c8a198c3e887410f8a437c3e3872d0bda174c8d285e68bdb00cc32286630fa21d0431687c521be377c2f6462d9642292c53745ed9b9203fc6e145e799ca03fc66f45b58b1e00cc32286630f8a437c06b85b50d1e5ae486345b5863a134cae1458f863a2894269c0f5072111866ef8d20872300cc3228391063b16d401986450b1e198c3e6869f09a62dd40c782a101ae179c203913315fe2b9c74092d9063a200c230849d16f9179e2c785b50066191433187c70e5a0a846e78acf233d16d626990e316e9163e2698b75041a5e8c2e795a70ac24e7c95a40e98b9e03a45ba44d396ea035c07a84d30ae244ca269cb7501ea134c57c457188024552269c0330c8a56b2145cb7b1ea5035e06b84070516134c2adcc81170613666ef8c8689af31e42888c6289a70a2c15094851706134a23bc5d927da118430443cf978214445df43738a22302219bc9eb05d714444f3428b85160a86019866101ea3462145c0d7080e2e0c145803305420bacad685b485d700cc5c182a105160dcc17588d3079e1454523819b066d0f3eb3f89ba879314444da4373ab5a2c72194c9ab0a2a279a175c28b2b590a868708ddf17060a2c01986630f8a1c841e795ad193909969e989bc828b14546b740d78cc22bec07a80d68257101421640d7806635ac5c1812b01ae051413285151875099614580330cc61f443a087cd0f2a5e7c28a8c4b13fa316c63085130336006c2ae8c5d07922e14c24868f058a173cae3414581ae2e0c5598ab915762abc2ae85e53091035e09580d717060a2c019814504ca074457382a105d60dcc2e7807f080a569c7e38ee7029e3dec03392b485d7074401985151f8e06840cd8a4485432e0c145826515ce00cc33187cd0ea60a8456d8adf15b2434456b42a184ca07440a2812b041a035c5c1828b0066198c3e684d705d62bfcbd18fc72c1642cc2079493160509960a2812b01ae2e0c14580330cc60a841948ef3041a2e0c145803306e6173cbd195a72c1614542f68c9504ca2d9467d8253081e410a1b9c0330cc61f343ca85151b9e340400d8cfa86531f443a087cd0d3e00cc28a847706520dcc5b6831d1a7911de10680330b9e01fcad3826508ee2844a2d89ce88ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfbc8dd809d0406281c32c831887fb08349cf83ff05ba0e2c106836d137a1a4c04e83e9037202a429490c6864308341b6809d07fa450c31b838b0d260fbc19091bb06330c6427343fd86da08349cf83fd07a60e2c55943ff87160f4c3498ab887fb0b741b6838b22860c0c10689bd273e18dc349809d07d246ec0dc84e70152108c95a4319849e0c64ad1859704990c861c589fe856b374c847420d86da02749ce820d056a0c0404e865d07fa4524101832128625d2c06d9400869f17cc2a242b581e608341c58def0d5e0c848c486af096608343c98ec500fe03b415a912b145a17ec1a7808d012e073a1a7c09d097e45e41f88abb1dda42ec8628abd1ced0ad610686af09661e4c8a4809d0cba0db415a82312df20f9427492810f9e26ca15ac20d06020274a05865d06da0d3c15a83fe8643452404e886f00d6446a106c36d041a4e7404e4305ae9610ac45084e4841b08349cf830504060fd495a4305841a4e7c1b68f1d22850836182832105ba1abc259836d0aca08348c4879301de1f0c8404565a286092c181822e860b4e7c04e8305084a159443c95a2860b4e7c04e85652b46196407983048a8b2aec847432181e60db41908303063209142a29897158208ba2a2c321273e21e431b80ed013a03cc6d7432181da4e7c079836d013a0e2c190892d04061512357c2ef01e61bb216ac7690d5e1c4416a8ef11fed2af60168f248ddb0e2c348836d07de027437683010cba4b54a2446ed87161a441b686ec8d9741547938ffb1cbe1b2a55cc5530a9e034c95d8a8f890612da311c8170c452a3632589ba94673884721826b1c75228605282948f9f2aec728409d81ea027221cce4120ba10e482c47c39ad234fc24d8d54813b0db404e4371947e28cc24d8a36831f011c7e3409d81e60e2c0c78059011a03b41b88029060602721b8c0f3031e016404882ed019202341f28093256a0ef41c580f3031e016417680c9137a0dc4202808f28fe0c049ac90ae8a8b09345039841312e1a4c56041b59572298c24c8a44831f06d40c7854522864e7c4508d7b151a175222ec45d015115160c780f30a8a1f3c17787c304992a1e5478e268f8751fc0dc87c304060e2c54398968f9f15140c7869307160c049e684090f860bbc1fc863b069209322a2c18f0a8a15ec4504545836a5af40c7c0f30716063c8a4914306064e7c95a87cf0d220fd46bd9891051a1e4c95d854507dd1bb61f786ed07cd26c60c283bc8f9f063c8a1830322924e7c95a83f51af662444d8828c831f03cc0c7947f0f860bbc516912b030a44c431085fd06322b422a2d12b2261063e079818f0f9e023c10684b3231239c455e96cb0a8926de04790ae831f063c9f2959a811f26dc04741b581e606d2560ca2d07c92af604785f321922aee6b094b09573125c24e8a4c936f42744db4ab7a00a04947884ab38d26043a54eca9d0b06161483b4a9d9ffe16048054a6994d238a42c08e30951f3ffc21c900286e30e2c1b8868d07dd2a36177824e95173f1c73881211ea52a16880924094d3160c6ee49ffa2860c0c4ff4a4b815e46fa51ad1a1096d26ce81189b2945b024c05181ce944b2b042a74a07849a625c1f349ffb1320f9a4ecc4830a9d273e246982c937f08ccaf049bd8d2645ca4ddc5db2e4926de4db84f909d6296a4dbca6509e6366a4dad08320f2170c81949b189661e4a4d6c51b20e526ae8f68ba4924f296c6cd819d16191eb63d685509157125c6c8488d896641f2433c0a723f520e60c99833014e0ef2401c0d109711f4eae08dbe8f9f0dc488847bb91aa223237dc55d0bca560c263858c8d7b13f42788a528d4b4b5ca0b8523226611fc59146998c7e176cc90439b8ba20e6a2d0d547271e560a1cdc2e70452168414d40d78736035c15097a08c5b07dc13a40d78c5a035c0788633880a109a316c5ed0736035c07894848bdb00cc71145a7874a52a21cdc0d701e6191401986650f8e1c5c1cd898c853301a403282988ab71a943e2439b8736156c15085a68b6b174403480652cd20a5a2d3c5230b4d156e06b80f30bd9135e201979887370e6c2da84d70ab6035c07884070c5a145454e84f1153118b65f784f117bd0d8ec17836289af035c2da80f109ae28d428a869889af156c06b939f09ad17b62da80d701e22a6a1d0ccb50a22330a07ec3a101fa0cc22adc645006619943e3871705421bec2ad458f811a026417a45718bb64f5a26bc5cf08c3569c202895a873703cc06b4391812a2f62194d7410a150a8607880d781ae0a841948a0709ea13f46378c551276101c6438ddf19010ca615083290722249a194c3910652035c27e82a10c8a00cc1cd86650fa21d042308a4b15e1118632280330cca1f443a0893b080e18b46ef8a4b16350e6e1508cf51276349c203846087230a84322803301ea39d403b432981ae13d415086450066343c33287c70fa21c5c3a0832914962c22194c0f513190a86150832901ae0e6c26b89fd072214544d64391880e27ec20284f70722280226bc2a101ae0e6c19489ff09e2101c4fd439b85420ca40198e2314050ca619480d709fa0a841cd84072ffd0e6e19482a1006618fc9b99484865300cc06b82a109fa03d41948407227d0ca607a80330542388c5d994dd185d0a8606b832907360a8426b8571080e44cc2f69597208115c6203858e89af) (q (ReplayFast.packedGroup 6 0xfaa101c1f5305e0a840fa8203080e196cb1e855f045257ac2ba93a52e361eec04682f51e2515d61b3963d243208a4af5824b01960bd210ac8990a1107d620382150bbe080c33097990d2a00742ef84390cc25e64150939f03ea3fbc282d39f0f7510e607885de842b101c10a425da67260742a7421584060a842ef80f1042a174c1ca8299080a21cc7f798612916235401582212c06097498883510dd2057414d42158d9a177c0788a7d273e07d631f82030cc200cc2a286650f9a1e5434f87c521be141420296cb0f8e1e842f985df029a0a844448873004a158c11081f5235a098c15980930146029c8eb8059225212dc58a8439042a119c40488b88a0b18fc2ba8bcf2dc2141455d964a94fb105c15049d9a83a14a40d94075816601d245ccd711b1a34f4ab98d8890132e3c40485a12dee340a366c5df0cc2173cbcc84ab0d1e22e430e457589fa1b3427885748df727642a942159fe239a410a901c8a0b14146768cf50df633ca1b1c363072d25f6c748c448a0b13c42824809970232ec5fa90291a0115d652c89d1193e290a282cd111a1a45ac67d41bb83760fba101c40704050d4615c98bb04ce0094894420384060d442ef86612f32141415080f10ae9141600c85052f391eee20287ba8bbf2c3488d435186a2080c15080f1186615d6404909d080a03ac3dd435184060a842a283512336427436f8c4486a30a849348c5b18565e34a90911a8407177c17182030bbe0a84159939f080a4ff44398b308693070c98b42038692177cb1e82c50066198410182a10692177cb1e836106a25554823850581a62a3a1a8c22913310d262ef82e318de177c16280330cc2080c2ef8349054214142a28c4518760acc637897d00665b2c9fd93d914f90d262ef8351079a0a841d8850518761a4cae790fd029615d412583490c750d461508c3b0d26177c1f4867b29164b7c1a845058bbe141416280330cc231bc1014505aaaa411c069850498df0bbc2ef477f8d26154a2efc2a10bbe0e3c3bf85d305260a6c15c8361048a03c4a19477f8bbe0a8461d939f01e21014439877f00b2024c13180eb00562cc611096028eff10143bf82448bbf15148cd8a9b0bbe639a53ec5f30c7e37ac53e91911661316eaaa95fd2235311675b937d01ed30ee1b082a098670d843a64c2bb01e0db2614c1910a152d7e0d8923e965f03c4b0f89ea854300cc2a282a118521b54a6e8b5e8dab2ebc2888bb08c67094496742a18daa18cc150948b0ba60574a5946d598521514019948b0282526403b86450cca1f1c3968c2b0a222cbc36a8bbe98572ccc36a8bc0985318cc150979d0032120c0e18693071e30a42038ab92f7249c425b4c298c660ecc1c782a0982b1b4c5e04bef8ba60a6a5ecc48509224c8a5e7d91f1a9213d451f4ba591423cf420787da972f06340544b8f992a2d5c924964a94fb2d5c28a8a7c970b0244b2b4b83a44a2c9a5bec021004615a25bad86f0d2e154a593d11d236d2c8e17e916c96432c5c2a54b1f8ff6154a58ecf831e1e04847104a619b2e13d45304b1b9522144c5cc4b19881e2902566cacd04912c5eb738bb695970b0c58845c3811a01622a2c0f50a8a109c01485c28a8b18cc2a2439187220154565439187222b2a3ebc07b25d2154a18bc3170c750dc601580db09c906d60da837088734184720905908723fec76087d6962b3ba47618de31dca3b6cc0a8ea6962700bcc0c4b11a9d65e2c2854b0d87ee109a584d1af23f238fa4d4c9d30a2626a2582c1a503362c5a57fd8071cf92bf62888c6682f303640bc46ed8dda2b940d28b1695f74cec284974b26e24d52572ca310dda2b92565c4ab0d1e2b2a577d7f10c152ba6a548ae38fba1e1c5564ae195c2049c0918df295c3383c0928efa95bf396456ec1211e812b6e172824895af088c12449c3965214546c741a18342270a568c0d72e1d2b3e02c823f0962189a566d0f52af20162565d923039a154a563d393049d2b16bc8842e94df500ca348a6e95875cc4a5f4ac1819a12da55ecabd074a0e8c64a4abd98520e7461d4ab3a10e3eac0918f368acb0ed42b24ab1814e541253fcdbb0a22362a539d0a7212e10fc72d4a078aae16349a4856e93ff4634a5449b38b061604806492d812602542fd42f5856e0bd2456c64b0d0630543ef48a1a4860e946158c9690f34b2c126486fafb20a4a3e1d0cf0f851f3e53c8a73235e29b2388ca7f20cd1bb60ce819b1a391abe2d58a788b874e7c35a41a194ca068451845978a2a270a2bcd0992076170c8514565ae1e374c8364545ab56446a274c0d72b351176051809105e910967cb86071f61108e2d58ba687ff049c7d543fd938614545274319863264221c5d35107c90db6ba7850a86bb362c28a8b2486a736d42898b1e8633374c7674303ae7a1174456420d9c9e3eac0908f368407570c57f96af2b3502761b6809c81db5afc148409d81da027410691490602197411a835d06a601640888203011a2432106c20d01e603b411f912507ca468c02c420da73e450c0768879060618dc892809d041a091c1f29897057e492c1de84251561083607680cb01e60162076c0f5041a452404e865d06da0c0418c835303c608a40764321804e4df2076c0ed09ce4894a184319813a452432e83010222502c88e890d0af238ca106c20d07fa0c841c5836d0d26) (ReplayFast.packedGroup 6 0xf3408741ad86c25fda017c2450436460415481ad005e0bb402c402f835a00bc1b08693268e0ec41d78b1b07de09e4b75862284f350cc8c496c52012091c8288095125a033413f842f211e420481b93db1f5218144d586ee835b00bc1d883610646093417788d1231211ac804824b1c9e3eac01c8279016a40dc030921f054e1bc435f816f02da3cdca998f70805f0d84349934707620ebc1df924b204200bca198239046a2c6c0d6980d0c4506b68c48ecd1f5640dc1d690511e6e3f9c14f803702de1f52017c3610d264d1c92582210a661c241df82ef046246247d58e4f1e6e08347f380b5005e05bc0d642a98436070c7ac424584361a4c8c083610646386c12283e505de0b742a9854f100e202c0c895f1069a003c706918920423eac7278f71075a41ac79b9037016a03641544245a24a086c0dc869306c2386c12292d105de1752122c69306c2386c3e5834d048a4a4408b47cb86c20884384c211049d11ee7ff8479200d0eb6235842f0bf641d423d908e843746041b0808f075a0e3c10d8709192a42ba384c3b1075e0e3c1b0869105de4c4c60180a90e125f4c725470988d6413434885ff077e1c2481a8c2123591c2605b8035029a0c8c03087cb053e593c802870b0e12492c35987431e6602140ba8ecb02b23dba10dc361043655c485743ada302023c1b083ad215e0bbc5a68b1b19592d3659c8f508de7004c39443ad86c2318c07b421b86c208a4802865b110e15fc1df832320ce57c45a6821b2a660b8caff86f31ede0eb481a4cdf80ee480466c8cdf235e33926b5c231052d34f67cc8fc11f9a18147ce4d279f1a37da594d78d0832256a569c96105210ae62e9820b2a3e0ae49074623815212a431194c09523121c28442ff8cae0bfa4bec8a91522349c4be4a91915234044be44a39a021a4ca028dd32916050469e851516522c945698aa909462a4269ecbfb1982362c5c38d8f09470bec2514537abc614dca634d279a4e58f2699c5e500ed349e114944f10e654e47ef47f18fe2171a68cc5cf080a21ccb1a8cac9a03157caf582292f0e123c68082dd0bf13406114855f0cb65c64bc38d012431340e137902a8d831774360466f8cae19bc33b94910abe08a4a2097191a030fd47ef4c158cb6305265fc7e5242932f6adb896c99770c1c1848f1b01ed27fe4ff98aa996b12649df42778e361c5438291ff04ee52044bb442388462eaa656c2ef0d225d8c9924c9f973227740ce8a90963719dc33d83ee927b369c34247d3967220221d4c93d252d0c4e3e9831316350e9e1d383a922b53276afc8dbe993757ec6e04c29aa6630a41b64c958cb6221c1148c632ea600ac1fa92a498c70c2406d8c62991b2de42d78ba6990330942d58c1e98f35b9499f4c6fa79e592a455c55731611f0e3e18dc1115635a2437c1f310dd0c4e2ac81fb2236637c22b82fb04a60c4ca5a4b2f965e13ecb0d4c63845255a260ad56901b65d4a3d9c30723291e263c487b294fb29f4a324bbf80d2019414b4b8f84420804123435b844a0d6a5abc1b9247d2d36114865b07ca57c4b82978e968b028c05285fc92e301a4bed4887804a0c1c110975290cb033c4b846d590ca41aa28bc545063b00cc18e43e98d2230821e7d1bd07d1069e7d58e4f041a3cdc766816f034d06ee1c7837703750c7636a82690bbe145c18e84fb01e214444f389fd169a284218ec6d504d20c7471185170a2232f45a68c62863b0efc36a82690fc61f3434f8517079e1f1486f8511110e222c18e8076879f0f3c36a8269168a2fe46328cbf169b1f8c3e287210f8e1cb431f83a526e62d5a5a2c5110a2f1f8c3e387870a2e2d34a018b450bbe15ac5c780f10e1e33f46ef8db6971f03bc27e80f129ba28525a2c5df01e22d125a6c5170daa2d3471187e30f8a1c843e3872d04d231e466883a516af377c8c192a0969b145c1e787e30f8a437c3e6869f0daa09a41df8c0f1122225418e8c0f17621f8c3e287210f8e1cb431f8bc1074a0bf463746d58a2e1b525a2c56b2c1e27ac27e80ef12765a4236acb4d0daa5adc3f187c50a222d1236ac7e30f8a1b542888bbe968b2d5c3698b44969b1f8c3e28b4d2d6e2d643698b46969b1f8c3e28c150da9145e2ef869303864ee45a682e3172a482428b854f0032064c3fd82bf1fde100487a89610491145e5a682e3079e177c90488670a2e064c1de809316bb12dc00c4b4d879e15ac2ea8a35a46a177a28bc86727721a4c8d9851714690f3e2ef86911842177c640939f05de18fc3f187c50e422d341e793bd074a0bf464685d7065e18841098951171d0f3e3f187c70f0e0f3cb5b940316b92d3631f86d52d6e4dcc5a64c8da77a1f8c3e3872d0c7e3234b5b93732bad323603b983523a932062ef82ef222531de84a858b202531be70f93e90dde0cba62dd34d1f3e1e12622d293042130ee8b287151183437c39088c098672ffc9798c08977f1b4c5df4c2b85de5604a93925930fe61325fac2ef0dbd0c0e0118302881b19442064b8fadba518a5c0c5451c6d2cc62a29288962b02f48824b0daabe4caa547c3bf26ed29f60fd8de494c34b6c67e4a5782ea47a245cc519321920260c0850a8eff4bb471a470f94c213b427d8a568d9b1a5cc37877e8aeb17749eb417988fa05e217ad3c328c10b0e387841081ab0334b974053895a014c06a42a18586))) (q (ReplayFast.packedGroup 6 0x5fc34e8ced1a8a35242ee85370ea62dbc6a3855d194e0bec1299863074a460462647538d3a33b429b868d043a350c00e87528a6f1d4c6a48d4b02fe35148ef87c521be1f3434f85dd0b621ca41cc964d0d3a33b44538537058a48246a047d384a640b490d47cb8416080a34ecca702fe59341ce869d11f61a0a34ec17f1a8a17946a3421d994e1f2c10e81fb2dfe351a10ec17f1a8a329c3e5869d1a9208745b7469d873a2ba2155d40f0fb90876497893302fe3514b268ca70f9608746a59561014231342eb88fb29c908761ce85ad31c6537cb5b8729043a1a7405d817305561774aa147cb994e0bec0bf856b2c9a3514499892f19da4d146a5828d0b5a1994b7d87d30f8e1f340fb8b6f06c21cb434f838d074e3524ab8985723e50e9e2d694d90bba1824c2f83a72bc9188e1bc8d7e82ff188c0bf46cd8a8a2f820bfc7cb0d9a35246a187d504d21afc2eb8933125e352c31f85b72bca1ca4a3c8665054605fc3e6869f0c12202c8ad46cd8faa1f2c6a186bf0bae351c3118d4b0c7e00cc36687290cca07dc3e387a12cde09448f98ced10170e7465347d58f96350c35f85d716de15145f081fb0faa31348b48ced0a2e59dc6a547d596de15145f087cb1a861f4caca8d4a8fa7004cb5b47cb9e2e157c7908c4d0d7e192c6a385d716de329c384d835074a51ea377c1f704051afe2a28be10c46352c01986bf0d9a350caf591f718991b366a3855909b51afe3118d4b0066351c0fb82031c46350a311cd470a8a2f84b3b8ced22323524aca8c4d0c3b5944293d4950fb9136e019949c80a3192c028832e896300ccb2944a3898e13447a94489975a07ec5a1446b8e3e486a1eaccf9073a32ca1e9d2e719650eb61d6820510a651da1e6c51b17ed0eb61d6847f2f46080ca0d954f01d2566a1d8d88b16a10eb623f806b0b9e1a3c999861d2462122c1d6850710ca53021d6c5270a150ea680b84c91e290e2e3489018841335340d28cf083f307e40ce82091a350db69cf835306da08a4bc383f511b50db69cf895086a7145c06b43518246049470b432583ca1514108431995c6531a166c1fb05990c4e0fd92b8859b15145dd42b989be4472154c4db22390a3e9cb807d051e43fa153c48d2e96449caf4427f98be0e8c67f425bae0e24b4a5e85fa848b28041d18a2684632b8472a421bb1f620b2106c53d14a106b61ef8b3e834f024c95b415381b22072087c10f008e069c32d888718c6054a0d3c10f008e565404789b7064630a41a68b11252a028c16f805903aa5cea0a9cc29042a461c1a6410f82a64274087415382a6011c0d6956105ce174411481a704420e54424904f3255069e04781a71d6e10b483841ad82a655840478229035a08e411a9433210e5d7c6468ba0835b054cab0808f044208447f282792b5630a428792d51c19069e04781d11f4e2b944938b0516322a3a0a9c2292b2a26da023c02f080e011a05bd75b0599011e1b080b7005e069c02386930b9e38741778acf0499011e1b081a702a6004c0d694332fa63b340238faa835b0d8405b8153002600bc0d382b91a0207d412688a90d9a3b342bd804725a23eaa0d3c15300260d848c0821a82a700bc0a98693035a069c2e78acf1c39069e1b0802f02a60ae40d341ad86c200bc05b81530572093417781a79152128a05bc02f016e101c11a8239045250cc1b094c903ea054c3a68e1d094502de017840723020d840d38013043622a41b0802f230208a40d3801304360ae4810822503ea08c45ab80b708d60eb405485cf12f212c492a40b79c9e00d481b83bf06462d5c8288bc7268202dc14f8f371ee205d452b81ad23a6083210dc08f210d069e017836102a622a41b0802f02a60ae40d382ef0945069e0178153044a0d845ab81a70b9e25e412d9254834f0d840a982b90945054e8c08361011e34643e1888c821f004c843402f86c2043c3498533005e46044548cbb02a6305461580f701b60d341cc83af07622c7c3fd898907a6152c5ec8519091a069c6e980130439069e829900b211e41dc955908282a70d84017810f11521a4c1128153047203dc5ab80dd091226220a9c10f005e08a4112869316421fec0dc93b4821f00bc1b0810f2d1608a44398c14821f043c1b0815305c60bbc11c81a7069a1754b6141a7aa664ce4c5192632f91054e1b0815307160ec40d3838f04364c4c96a836c84370d8401781a704362e3c78d421b834e054c1b09181048e07dc1c583b1075e0e6497d836d0752057418c8013048906b6828968d27b6499476641a782a60d8410d838a82a700bc087822102a63c6c10d415384423c6c1b083e51672399c285410f86c2043c32d82292fee221c1718324821f054c08782ef05c6069c1d883d5035a175487741a786c230a41a64153821e08c411082e3005e408478d82ed05c61a6c8c082ef08660d841df827f18520a9c0098fab034e054c76642a786c20a9c1a9831319010a9e7d593d9193d09fe3e9924c84f358444ee410f86c2043c12642458c7e19943e387170f0e0ec41b681410732337c18a93bb1865043e110802f1e36043c10dc3b1035b4d041b6410f86c20f949a8836107ca043c5af87d2821f00bc3e5838d06c20894c2683e5021e058c1a88296821f44ac5428bb6805f00bc122821b0d260aa41d78a250aa500be1b0802f04361a4c1548245035a) (q (ReplayFast.packedGroup 6 0x3dc1488025085a559411741f98ac6635c323859d17722f6c5e481f907462c8a2cec5ab17aa63545a9923c872315141c8438b86e60cb419d854507160e462038380871708ec9cf832d07220e2c3458b211e36087cc3087fa872319541c8438b8a8a0dcc1be832d080e158c1b486f9273e08dc119838b05223c6c014815d0651158e4f689ef0b5627ca1c5c373065a0da41be939f03fa08dc11d82330df2101c2ea838b072307b478d438b8cd619f4469907b02ce10b21b9c32d273e08dc11d837306d2559c1c8838b1e36087c929847f2e1910be28889ea885b0ed40d6c1ad04610f462e8884e87230dcc196956706fa07f42a2839115350e2e310859d08a90dce196939f067607f42a28bfb06e6145455443738a8a03c41bf82211e350cb619d8545065a2fb4b0b9577184a5e642a295ae865b07f411b82330a8a0df41b4832d06e61a5c1c54373846608dc0fe837d06d20cb411d854500ee17cc41683d1045e029c04984b706e654d4026948a87a31be42a28029284e10b41da866307a10dce2f98077045e625c04980a3014e075421783d11a7a0dcc2d98bcd13ca06945f1432d84261514344832d2f464ccc2b19151034e08ba196c68923c61a6c5e68be7175a27940bf83a301f60cb435187e50d391a6e34491e30d3616bc5ea89ed17662ffc1d184f3081e03ec35b87df0d3b34cc9c4469b8d12478c5da8bd713de300432583a301f60cb435187e50ef61a1234bc69717ce16ac5f246978b7216cc609438b982e0e2c34e46638cc616cc5968bbd1e7a40fa331cb370fb640fc5e243d197722f6c60e869d0bca0e8c53943b797a6303c1658b32871716e42d78c1c8703320460c437397ae27bc0d28c0a86832fec2888c10867700cc31f854503fa08ec10986650f9a1e5406b836706760d041b998ab00ed0dce2a28bd713de15145e298e3073a2b7a0fec23306c207f428b820306e507f61b08379046e08cc1098545183e2eec32783b707a22cf40fe8bcb074a0e2a0fec545046608ec11b837706f20d841db83d103fa0e045dd82130cc608cc1bc836103fa151411d823706ee0edc1e8986f0701198e0ac8bcb05fa0e9498f888c87170bf41978e9921090e0659e8bbb13ea1be444f8381024237641c58bcb074a17cc4994381967a1be43318f7d1f1e3e5c1378e930d3605741c08f5c8cc72eec37c86970cc63e4234bcb3d04da09ac7488f7f0d3605747ad838187022f2a1c5c69107163f8434b489f967a1be444f8e792eb25f24961489f983e1a6c7f08691184a32042d989ab18311a6e34d80f7012658120fec54506f20f4459e83b706c21be41df8237047608cc5198bbb113e26240fe8663207926265dd866320ad227e5dd8feb0cc70e945e543d1876e0d8437c823704660a441c682930cee01ec1f543b786f215141b086f90466084c1cc9897076e2cf4a13866306e50ede1bb8361312e009490283d106f215144fa86f9077e08dc11d823313122c74519889f076d26261b0989703de0de42a28c1f04662624bd18c250b6626ae2038bec931315141bc836117760e6460f864f04260dcc4c4832f0d461f942a2962c9313151418e8bbb05fa2f2a44fc989024228ca331cc1f23e601dc64089ff18490dce1b083790a8a304c60c8bb306e6198c60b43b79e4607f47944373847600cc1b085170df20de41bb83bf046e08cc2a285ff076e26241e8851717e6177c90483728cc74fa45e143b78df2084c2a2889f076e080c60b89ed176647cc59a8a330242049c33187c50e4226aa44fcc251832227c8f9807d1d3e2cf24d5c33305fa2f0a4c4ce171f063e740fe8f928b3b4d84014859c9267396c72c80331ba524be17182ed23ad240e48184910aa1229e0df80a88fab07dcc5046878d0e1a740198d688d0f1a746b486870faa33dc04e8beb0d3a35a43f187c70e2e229c0fb92131961229e34e82031ad11f563ea839d19611f563ea869d1ad21ca46b2869d1ad2175c1df8d612bd6035a3eac69d1ad21a1e34380ee8d7f538490d469d981a1a747e5410781f645847a187250a321cf4083469d8d161a7435f8c2302fd1afeb678c57196237c40788a3e8d3b565434e87d5147e1afc0f0817e8d7f32c445383b518ae0e9417e86bf1876419a493c71522c9229e3ea837b147d1f5634e87d519612236325832f2e1645d23eac6bf05f61f54b67944318ae629c0bf4887a2c22196a4a87228fab1afc6a9881d19ee1a3417d87d524fa315c0bf83a51e7520760d28e648d7f0da435f837d147d1afe40e817f023e1afc416c655060b101418287b4903b1afc62b854517d60df451f80fb06f233dcba486a30fca2aeca7246bf98ae194c35f866c9017157c32989be8d7f194c2a28beb0cee1a34345949119ee354c0fb91692ce23eec2eb85190a3603e427286be8fab5b3c60646cd9c9a210234ec54517d51a1e009863f1ab64dcc6b24537a6f6358a0bfc17f0d99087637791f682ff1a74676821d1a8614dca238e1d03ee1f5462695510e2a437c8ff85d702fe593465383a5241a211434347d58a6e1a7467682ef043a350c34893330faa202c34b944716de0d84ab090ed1a96004c9ed480b8faa1a7467685370d2208748188d428fab1a746768537043a350cbcc8623043a350c29b869d19da5e648c08c4d05f205fc6a28b6f1a8e15742f28ca704a61d4e1d298628a6f) (ReplayFast.packedGroup 6 0x3ff451f80cb0192113c1f28f3c810f40240048637147e26dc80180950122024c0468e27010e3e14411883b1d463fe40168607083609a413697c71fe9021e03986a70d8e104c4dd40739c4e28fc91c404b8096014e0048637011a014c27383f510e6468a029c0090686468a027c6ad2471012e04a8093011a3ff40278ea300963e14064883b1ff20a8c029817725aa3d82029ce27005a017451f80ab0d75012e7fe81950096389c06583e5200a012c71380cb1ff20f041518171009e3a8c02e84bf001228fc4db9003012202342a18053023e048c78884dd052a3ffc439803b07e20b0a029c05d1496244c48080531001012e0b8804f1d46017425f8a3f136e400c0558035005a40142a1812700964e4435386ad0d8e1d0c371839f25ea49ec9c58f61029a4b7c788404f936e400c06080c50186389c7fc8f85078205c402790048097150c093924727210026004825f1d450026250808d012a012c04980731f0a20ec7fc80091c4e28fc0438a7f0f49021e250808d012a012c04980731f0a20ec0048e27136e400c048811f156e2f1c06d84df09ba48944b380871ffd12864db8467200501ce0048e27005a40140258a3f136e400c2a19391024e1aa435686b10d661b8c3b292f51ec201cc1fdc46307f501ce51f89b7200602ac039849f08da2892004c0091ffe032c7fc804b147e26dc80183f5089e5d2c80485990c0e1884343400981823a8c02589b72006002422dc463069757f48004009936e400c23780c91f0a40140258a3f012219343b187610e921d5c359834b0012104425f84cb1e2204c45e3434b81823a8c064834b1f09021e7fc8fcf010e48ac195442b9ec20fee2839000869702ac039946d14490cfe062824c809726dc80190070096041629d90048097401c0258fff04be3a8c0828f85019205f60be8827200105f604a95f2820b05f44db900308e20cfc71380cb1ff204143b08757069640041f9846308b50d2e1fb9916867f26dc8018471147e02ac19f876308ce127a19fc02d147e1aac215417da01605f47fc80cb1c4e033c7c2803b147e26dc801833f0bc61bd43b185eb147e02443a486ab325e609cbdf84bf1e22047c5e3433f9c4e00b47c2805d136e400c51f8e030d4e10aa0bec05d007626dc8018471147e02ac04882a50c0a0cfc58a87630ebe3e143558743270a479c064808702fa3ff47b08e27104e3c44bdf900101c2047c08a834b223a226212fc0c501820932043ce2716263f3a025d0070096097c80083fb010e3a8c06284a0810f401c025825f20020fec0438e27019612867fc82a5322e402a043c9b7200611c42508ff9019e021a250ca3f020a1d8c3558768810f097c8008087136e400c2388a3f0156164c35386b10eee1d942508521097e178c24385992015164e7c2802d147e10aa12fc9b7200611c451f86c50ec61d8435586b304be3fe406280cf01963a8c7c28e27005a10ae9c8900484bf28fc4db900305460a9414f8ffd20163fd412f8ea308c60cac7e781e50ed2389c04a808d07ea113c015842b224e164cb84425f9fea26dc80180c11c4e4024c0d8fcf0502097a362ca3f136e400c055849f08c63a8c0628a571ff1012e4db9003200e11c40258ea3018203140618ff9020a389c7c289b7200628fc05589ab006a1d8c3af86ab1c06000c0244105947e26dc52b9002809726dc801900708e202ac02e804b1e2200dc0be86c50f02148403ac4c92009012e4db9003200e11c451f80ab012a024c04680751f0a03240828e271ff200b402586b10eca295ec0b9008904f389c01689b7200611c451f928680eb01744db9003200e11c451f809314ae12fc4138e03006a000471380cb1ff229cc800807514ff09a4138826d1f9e4bec7fa4a73806a389c02a90d2904f28fc4db900301561a9c3af849f08c640048699005089e389c016882694af401c0b9805d136e400c23880ab0efa065451f89b7006a389c02a854d126928fe4db9003200a28ce2209008944b26fc8004a01a00a111c80449bf829e26ee2838f60857b1e94195826904da3f3c15e8ff4936f0334069824c9357049c80249898c9e0e8c2ee945292930d8468049338dde546a314c2530707176c1c198630e6618a43f2933e925f176c4a495f4922b193c2d58559281e360a44fc5f3211d213eb91802a906b195cb8047fb8ab252b431598628ef7192c1d2910c8e130b2cac4435590e60d5235bd38524cd198e1058812885b10b4671459d858a09441e8442d885a0c3490d835d1a560e7460f871521be47fc4bb814114fe505c98f893c86bb0d746714391a67e1f8434f94ad26da2bbc4dd435d86ba0e442e9838d0cc61674592466386ba0e442e9923514fd0e466e383911ba2198c6458dd30c960e9434187dd0e5a1e84b638457122a143a1c8d49f06bb0d741c8842c8d3b0bf4c1a83a50e5e1c948b0439194fe2e9c1c88dd08d37192c384466394fe0d7407a8c1f0d26070c6e88663174e1a5e1b093468cc70d741c8cce32436459c1c8459d8a2643f46dd442d8a8a307a1c8c2fb04a651941c181410732070c1c79209125e05a210dc21b10690e2e2a2807686e743d407892e88677029425a8ff32f710cb621996cb16f63d120fecc0f0b5630220fcc373065a0cec0fe8237047608cc109854507160e441be8369080e1be42b181f90d1649d459088d325d2)))) (q (q (ReplayFast.packedGroup 6 0x4ce40c892af1f0a150c49c814b10d2353c2988491201617946a84105899603940988f108187005cbdf86ad0d621b8c3b280c3098e132c8038f1126723e142a192f50c9a0fec7b040c3802e5efc35687710d4e1b1c04485012002150c29d8f85200e4ce428380c31e21032e21c900501c2400c00b840701960414227817d0306107c0c485430a763e14b81900683132974532836d0bbd060e8049005002e2edc58b8073014a401c5e384c91e2105f6887817b962e2a42082d009200a038480180171ffe03945218a51093629648d5803314b5039626384cb200e506478840cb81c2101c8048433200a400c00b84bf06be032c0bd8fff08aa1514c5184e3315e0394082834a82f700248e68ea3002e1084072817788c6548480040cb86be03842039009200a400c00b80cb08aa590407295212002118c751807b1f0a150c52e8a5f0b5a2992065c0eb06be12fc0708401080e40249cf8433200a400c00b844f102a3ffc07281052002117c804848b0066032c6e9900a820b005c70a84630e963a8c3b8807b0a02150c7c240e5948e293c2d68a4881c7038cb108a6c81c716b435740e188fe03842298e2708660024bfc8fff200a40040719007090612e407284bf13225daa072c0171c2a02243a78ea30d624e5cc5992bb1ff1038e1f98017098e5f0c0448f8500f63a8a070c0092ff212cc25a8485019740248d585a5153a00cc2164089887a0222061c4131ec1022692b97be80e7295440d8a5a802f005c7c280732006030c7138ab7267246ec32e808901961de489840cb802e3e1403990030186389c55b9339237619740448009023e060c06d80cb02ca15242a3877909c24c541d9924e8197073404e80f6818b505c99c408980e6400c00b8f8527f6002408f80171f0a01cc80180891d46030c7138ab70306032c7fc80e1267246ec32e80c481c310cc05685ff0956129c0ea90cb077e1a4433e83e70c2220c416a40cb8186389c00b8f85156e060c0399003023e002406584ab0c32186c0e790ef03a9032e00b8f850186389c55b933900e6400c06585471619032e00b8f850186389c55b9339237619740399003018b1de440140c380e6400c08f90f48163122c800407380e6022600b807b1f09021e0b18735013a4502039c0171f0a01cc0c3880880e7021c78880731d46005c7c28089200a2adc7139125201210cc22780b127023ff2058cfff09964e7c0188037016601740bd80b1200e22f48058a9d05621d24c9740b19ffe02cc29d80b1304240042319106816319fc8054089802e3e148e2834c810f021c00b93391f09021e00b8f850306047c0438294805b389c01684bf09260fe41fb83f52e8a40047ff8a872f964502043c0731d46005c7c29009273e004c03a802907f20fdc1fa974520023ffc8a08463086e0d7c78d8d3e80eb060c8e1835480e73fe475180b300ba005c7c2811f0012151412690092d8a091c303844f1ffe00ec23780731e2201d407b802501ba101c7b0821102ea09a405891a71fea0a8c1418ffd030a380203ac0171f0a113c7ff846f00764024303939f1d46055c7b0817501623fd40f28fd480e7047c00b8f850a8a093400496c5048e4e7c029c44f267245043ae82b91fa9012e2219004806311cc238900b117a401a00bc0532012047c00b9759002654cc32e818901c2019c4d58e2700120d7c2a280591ca610b42278a9d1976138440b98ac802f26ac713811f0012036c2a2805901ee113c28592c1303a56542009009273e004c5308355085a205c54e4009802e142c018814d001202440724031936e400c00b9007020a012c7c280c900623a8c00b817d200d012e4db9003002e401c23880090156024429f817300e63ff40258f1100ea14843c086e70352048c8024075802e01d48034073802e401c4db900300e606ac1e08ff90196389c6fd900480e7005c80389b7200628fc37387650dea19fc2ff92dd201500c64db9003002e401c23880090156024406080c50186389c7fc8f85006a14fc018804b1ffa0f941e082a303561b749c2854d122d012e07181731e5e0d0c25f81150a42047c3c086e7035100c64db9003002e401c0618f850a7e03040558f11313661f437086ab00e5005e80281771c4e03047518009010e3e140488017029a053c0728f60802f005c0bb8e2701823a8c004804b010e3e1412f89b720064a6c3738765011200c41fa83f71ffe4004231864c811326dc8018017010e3e14004804b04be150c0bb8e2701823a8c0658ff901124ab212fc17102de3ff47978f108063030475180090c6e02340188fcf01be614200bc0871f0a012c00486390c6e024408f8123002e3c420bbc0871f0a26dc801804502ee097c788816f200a150c03986ad0d621b8c3b2927b058640044df833f1d450b0e4db900308da1b1212fc00900960244071811d060e3cbc7fe80871f0a50ac802825f029a446a12fc171136e4a9c8014177810e012c00486390c6e024408f80173135021e02580090c7218dc04880c91c4e021c0468095012620ec7fc809110463a8c0648e27136e400c22d817681130024049826904e202220bbca3f2f7e1aa4359800901261e941958269011309b47e78ff503ce0982043c11f002e2ada029d00502463c42025c4bf136e400c025808908de11b47ff900109ba3c44029834d02ee389c55b808682ef) (q (ReplayFast.packedGroup 6 0x4feca73417daf320e5a0bbd7e9128105d65b0839d16d505c654e990a82db0b34642401ba952463400d415380ee58645e0414b87320e1209fcbf9017a1b0a098d40300ed02f605e8c17020318fc2f38076817b040445882030abe4d9c05e84072dd9040660e88b1020203746ef8c17025f080c082c4051fbd040605e94172dda377c2038c16817b040408281b722f61f1c3d087c521be02f460e41058202035c34994c3180a2ee45e49839074a27cc0788407208e0724aaa91530ce62a9c3eb84b723463dd2080cc1702022ee418e8bdb21b21f1c3e2872d21be51ac1d185190a16237c5e44101982e004c0808bdb0cd21f1c39680132a6e18bc5e498c1108a5dba080cbf911621a4c28a8aa701e262fc01740e581ba057407b40e3a0be5852070c2530ff503661ce87fa81970efc06140c5819649fc4f785570c8e03141558682819727d439480c5873a2782061c0d700ee00cc4f1863f0fc61f1c3e287a121be030c9b989ec818702f44f795eb0bae02e205ec5a100ed02e605689e0816700a410840b1af9a0e02057ce5915ba3eda056c39d0de5022e2ae85e500e502261ce85db0c92514a043cc1b275609ea042d9191c1101d61d1945280e7094c17e875280e31eac5f7406d9172167cb134053885a5c3c6f3906a80975c3c7d0402d8a8e5caa00bd391240649ea00ac68927a90046999823f2f4500268028011005a14cc00b80091ffe005480192e91d46012c800805300da389cbdf80890d5a131c26586e3200e3c442a381911f0a4bd49a08f6080db014c0048fff009600548019005005a114c4158f1109964b5c0bf405380123ffc802843b2011012e00a847f200500560048fff0096014c7139005086a00540618ea280a73ffc802843508de124c0168533002e04140bf8501226e101c3b6876f20121d143b198171c2a10547fc90010afe2a74039982102725bc2025c493005a148c018c75d0a990026802802d00120fd40188e27089e016489281311e2204bc02590030a9a28cc291817e806300c4801804b889a43e4be08659090200248e884b7273e2552018c0151d4605dc00b900508865efc35887650d5a1b8c35486b3015a00b4299849f08e211cc236900720164004283806b057a3d847fc92f500623e1200ac009239a00460088ea302c63e140ae8f6102da05340168009002a01d402583731c4d012e7ff8533002e02d40d486e10dc61aac0258fcf00e210f4802404b80fa6044140828f1ff23fd423d808a802b004475181631f0a05747b0816d029a00b42998017200602f40d486e10d56012c00a8e27150e48e200ad00300963ffc23780111d46058c7c2815d1ec205b40168533002e053405e81a90dc21dbc802854d086a0054788813103222f1c25f85008097002402580b91c4d012e0088ea302c63e140ae8f6102da00b42998017029a400c05e81a90dc21aac91c804b20050046016814d0a66004471380531f0a01b4801804b015a005cbdf80870d5a401c371891a80db01b47b080531f0a0044713802d200a019c056814d0a66005c00480751ffe10f4bdf86a90d5a1acc37181a91bf605c48038ffd0906250c4068ff5010a3fe203ac44d2f821204a2191d12f3212da036c0531f0a0044713802d0a66005c97a86e10d562804bdf40538022053401681571ec2014c0628f1080a7005c0ba80530a8e401c802991502a61b22029ce27200640240ba8017088a5efc35386d7283d00460a6802d002e401405780b3200601b47c28157224a3d84219844f20123ffc9cf846f00a63c44265817501b2004489186d1053a1d1c54e80b10365014e2a2912523764ce4029840100ea091a036c0b3200600b40578009200a01b40a68533002e06542a685532a6a19e4347816900ce03740c680b91ffe10d423780151e2204c45e382950f76402440a801301c610b200ac16f30fa132c00a86dc8173113c0788058816703c487a40af816602bc8018f85037a43d200ac7450d8e104400a8100810f02f400b97bf0d521ab435986e326c64bd4215404f85f251cc8b2402d802e03848019005019600b47ff804f1e2228cc0728e2701720fd40438a3701e603c409f8be315d6065409785010eda1dc436386ad08265efc038915902a904be25f84c9085212348034087805a3ffc1fa80e12006039471380b9200a032c0278f111466005c00485430a763e14803848d030e10a425f80871ec2104c89086ad2f7e01c47518fcf00ca058c154895b039d03960709003200a032c0168fff146644947c285431272002402c80e707ea4024072823f025e402c3008687235600cc6aa412f87ea24e494295df197a443c6aa82030519039680490031ff2091c30398510d0e449c2478620809f40140709003146640140709003019600b47ff92a3200e14ec00b8a370262142471390d3200a03848018443005a3ffc0658017097e1374803853b146e14040978771009e3e12016c0e5097e4014070900308de102c065801700124e7c0168f1109c614bc29680a9053a60ac7c291251c4e02e41748f61010f055c8a9402da73e0394065900501c2400c004814b0a8614ec7c29007224a061c043812f237614b475181d5005a02a41d783548297039425f900501c2400c21a80cb002e28dc28081310ee23aec71340e5a00a03848018435019605fc26384cb01ca401c78880e701e2) (ReplayFast.packedGroup 6 0xaf41618c110fc61f443a087c521be2f4c1348891112a168c37991930bd217ac01e974728ae489a15ec2c318221f8c3e290df05790b0e1548c0f17a656545d880ff0fba1e1c1618be3080e2ab460442c38fc21a7c2ba8bf0857b2f4cb7b803c85531a241408bf11842563214ec64f0bba0af2095c12b268a3042140c153181e01dc0958c1105522ec414e82a917620a046048153181e2ccc03b8c0b0bb21dec01e42bd874631ba154c12b2b2a3042140c12b1822225c14082a917620aae1b4866e855301dc0a98c0f02563044140829dacee0edcab58bd28503302c0958c1102a6303c140836906f22ec45e983b713110a066058153181e01dc2ec85f3211e16cc2038be282a7054c605812b223230420a9c03d00ee04ac6088b332ac2022c5d8412b8256302c3208b330502303c2d886650f8e1e840a9428185022a6a147c1050a2d0a06095866101d25a44604412b8256302412fc36d1535077e1d28628825700cc03b866117e22a6c2039799165e0f2a082c0130fc61f1c3c38130820356540808c10807b04142a28bc1007a33341a9825f19a900f6203803c820b0414aca8cd4820b00f40828407199904162a28bc1002652bc668403d83be335408282ab007a30b42a28933178100f62a28bc103be335408282ab1952004c09595eb0406175c65b81f70502334ca69803c85030aacbcc98e68257077c66a8013020a0aac6548ccf0502330c095840f21650a0615581df19aa07d4476840506423f7a0efc2ab195223b414081df06d219bc1af812b199e0af486e8cc283bf0a042a28bc10556334c0828ca9051e194c2af96772bde60bc64c8b59196e12cc16584990586077c336905d0cee1ba2147c281020a0af49a282a885030aac34485cf23c61014ab094d5050104160828cd52b2a041466a82ab19520a3c50a84f319860a74161c655142a30b447687bf23c6326433b95b92b4e10144448ac8851f041466a82ab058657bc312828f19a50b0e08281e119a904161558ca911da13f450a820301ce0412155c545178233341618cd5059a097e15595ef04bd0b361618cd5199a32a465b956106d2334c25985b92331097eb3b825e8587333465485bb0c7e4dcc668428185023334155c2ab199d0a0634491e30502189450a42bd999e334c2d585b309b23332158c7150b065b7a155c2b1142a30b42a28bc1268a3264adc8ac9057a16ac6699567198603ec15542bd876a2bfc64c8a15178230b415e8cd322fa195466180fb11a63d0215ec52701fd0ac61be91ab268a334c57f82b085732ab43c387b10f0a437c2ee94a92b76531c07f83ab0c150ac61da85ab20d5097e64c8a150ad6194c616825f2b722b2467e988f221d097e50a8c2d198603ec61482b083bf28540ef825e856332646168aff076a56e4ba48f4115921a8c39287e50e7a0ac4a7283c30c06334a158cc99185a0aae7dd81fb11462d62154caff076a428214ec54517810a3e61684071952330c667840f0b660a3c50a837b196e2bfc65a428f89e603ec19696cb20e90a066618407195213cc2e786892ac2101461694d5199e103c2a28bc1124e330c61687210ece10341cc825f06f22bfa13dc68d15fd097e6618c2d01f6047c33a868d15fe07964698f2a83bf5bf450a8c2d19860e6444341cd81862d3c50541b9873a34c20d9cccb143e03ec61b416d82da2d420d5c5130791032e2888a10818b1514061c337036603144f280cb13e6030c4f696a313de06e432a81ab13d106e606181b301961a2c06296a3280a277c4f789e513e627b42dc87bf13c60e8c91e96e9277d030e0d980c513ca032c4f980c30932279a0d9c9f5017227b406581a913e5031606589f3018a27d405c81a913d903169a28337080e49d406241ab8b72224a065c9e70372032c0d589e7080e06cc21741b98a2227ac0bb868f13da02e44fa8c2303674d1406241abaace032e4fa80b9080e27b2062c9e32d46032c4f689ef0d1606ac4f985630bba03120d5d561129a549cc4089de81975a8c4f789ed13d219244f298f50b5e1e143c7957300ed030e345840724ea030c93f89ee818727a432489e50bfe1b0428c98c281731984061866106a602e44f780770ab2032c4f984db03ee2fd2065c35305d627ac2db866100ee030c34980cb0bb60e341b0939a8187030c4fa40b980ee27d41a981ab13c6179405c41ab93ea54a43e6869f0f8e1e8403b85590066190487581f7077e1fcc3f780cb0bca09a42e3825123e627cc1d389e0819727d44e280cb13c6145c00987e30f8e1e1c3d080770ab24eec0fb869913e62fd44f084d313dd032e06589f4835306a420389e4835306ac3e6869f035106ae2de87e28353279c2de857100ed05de2ef81770d1e154c2e78979095257cca1441838c8e17940c141898a8a2fb20bec6cb1c8105de2e7868f02ee151c9cf894082ef539c0bb85cf220105de0bb81bd039215141b1417782fa173c347854b095612a40ef805902ee06e41ed861f03124e7c46485f4831354fcbfb85fc82ef05dc105868f0a9612ac0c48545072d06260c4979882fb1a3c2a584ab031205dc18d83d923e205f20c4c5cf03521a3c33e9119031244dc2a38e050dd2187c5a2862502ca3f120d4c5cf0d1e553cbf381919282539a0c4c68f0c6a19b20c1c55d0fe216320bbc18327f658f42e7868f02ee4fec3478e388307))) (q (ReplayFast.packedGroup 6 0x26ba1d3c3a704b10ac612c82b1143a16ac50c83a7ad46032a158c2590d121514061956124fe46ac4fb8a1906f2283402782b122c90e6e50e911914310e4692c84ab226e5a8c1218b1729cd096650f803304b10dfe32d95b70c761ad465d43738a8a0dfa12cc3ab142e0e443e290df0f9a1a7c3e387a10f0e0e9c50e839b1426287c3fc8a1b0ab2176cafa93bb30da533c1b9851d0a3e1a640ee82588757101c1c887cd0d3e0e9c50e8015143615c450843a7874e05dc06543a78196285c1d38a1f14360ecc1d589c88767287c1d383910f8e1e1c2df96d500290eaeb5b80c4874f00cc50f439b943e00cc50883910f9a1a7c1cd8015074e28742b88a1a874f28441c68a1702ee0b521cdc38d080e285a1c8c7e3143d0e3650f80330ad61f8c3e387871422144401e852326f23f0c53742a38c8a1f2401986648197032c01e425581ea030a05fc56b002a02fcab089c724ea0be44e8924f2d464d144eb89cb0b5e63d420783a3216623043c240bf8ba21a2c878856b061a3d6200aca3d0a8a030c1cd8a21017e15ac18d80150c3a1a1a00ac015017e15ac2a280c306360e6c51082a30d12173c12a85d70bca187c51d823d2c7909562e7864b05f245a4a72807503ee1f7c1628725313a2b3200ac0bf0ad61514061831b0736288415182550d0e00548bf8a3b0c6a179438c97a284ab0be41d185db2ad601443ea9168838f07dc12340bf8546022c1d381c7077e1a341bc96770c460e3481382e3147617cc55d86870732414c32385ab13fe4efca5680bf0722245412a41c78a8a030c1518a2107661a1c30e89fb06d2071c323910f1475071e51081c7073a283a0e3c5450186022c51083ab07661a1c30e89fb0bb607dc1d382a328a652b41628251038e50121d9ca210a8a030c1d382a32ac202844fd85d70a4e53921d5c5450186568404543a78116151406189cd03f60e6c51096ff141d0e6e9a282a3818a0a8c343839b02ee60021cdd05b148200cc04587e30ab20d4c26d96b70f9a07dc4e683950ba20b9c1cd90b10bca28ea151ca4100660a8c711808a8547416c52080330ad61f8c2ed84b10f9a1f1439482c50d3e437c1cc892f146e4824510965106350a3e01987e30bb612c43e685130e5251e415185150d3e0a3c304439f874a58ca1cbc407067e20b21c0d56d06250dee0d286cc84f71a2c13d43738b6e1822016c0d1005908ae2b3822a86c7157c737434b86ce1eca1a1c13f18490cfe2038f0c866f16acb71425d81b6097207ec65101f902360468946865b63041ce82532ee21464bb481410b961432195cf3b0c621daa190c68b31890c6e045831b05850c7667c82cb16f10c6eaca831b063a08243e38717040607dc18a431da1262bd44a2830d01e20c741b0897d008d0c7665983d52436604c38a814121be142ca0b851931d605fa18dcbe90066080c0fb96fb1cfd0b56288803c8587022c161868702ee3a72161c08b2ffe0b547f782c3168631542ed85ff184e0bec129862907323cf4b3b838f0d1a0de42f983e7056640e216ac2d50066316216ac2d518b2080c0fb96fb184d0b5662597fd0bfe0b54b3b837918a6177444f42d5989603ac1618b430bfe30e42888c4f0d165a8c3398c53262a177428c964b097a531a161c8c3057b2354790428f817e11c435b420980261f8a045ccab05aa022c6ae828d015b18fc00991f48117022c67880ad2ac2314469b820924ea05fc3128df114710826056956118a208246a6408b815a022c311808b015a1a446ae828d0c7e004c33296fb051e1f1c0fb872d258a47ca045c0ad16e6022c6ae828d0c7e004c33296fb0f8e07dc3d08bf51aae4edc6ac408b96e60af46288d5901161e6a056c2c318a202b4678809d17ca0c6c6ae801329ba32aa18dc2c318a202b48c08cf085d71a4c2a7979d22821392161c0ad19e20b0c28c809d17ca142c6558141074a604a174cf0702fd0b0e0568cf1013a2f9465588fb316908262a28be501e242e451c40ad995602b4655828d05860ba41df80f501e22f9451c82091cc90ba6655828d0586314417e839d0d1649d40bf80f1020e28e2161caed0586355c3298513229e353216ac54517c902b60568d58857b5b3c4d240ad934a1a1c2ed80ad05790b0e34396f70fca15142358be4857b5b3c6ae428f87320e94628825f86c2386a080c1fd1822040414087cb051e30220fec101020a303c3118280820b01dc08081fd020a4604608410584be302408281fc84bf0a04c178c0b03fa0404140951f230209449678c1083fb040414081fd1812097c608982f2a3e18cc605425f850207f4604810105c6547c105918a83fb2ec408085171822040434681fd050209a4448889524fe0ae460541fd8ad617fc08081fd2cee302a080c897057a302c12f8c0f17e201dc2ed8a9b058630242ac91d917c60404154c659084258fc78d410185863024154810117610aa65fe807704be303c5e98a9b2ca21f7c392803d183603c44f5425f8552097c60480e91535097e1548c11057a097c60542c3857a302cc178280857b0af4161801318220a0444b9561181e07f42d98be308063fbc54d42c397a600f41618bb129ca1f7439696c9059b0504a4542c3807a529c5e98bb10746193c15e8281112222542ee85e90bd6160c44683a304d25eec8b6872502e61cf4c1e9226857b0b0c60880d70502) (q (ReplayFast.packedGroup 6 0x7dc9a980eb00ce00ac07a814101ae0944bf186fd2e1e5a04054906c81cb022c34380ef0a6e1f0c57b835c81bf1eac0188f19184500c601184391276151421c80311b01026606e948a806300c417180eb00621514200843900461eac9cf948b116603940ab80850cee3f849768ad2810b48cc14d4031810a4b5c291847f2a4200c2042c0850132101c2a284390046035c60c8d2514da321485c8db48133021404c843900460dcc06f81d10342012e1da804a81bf02642a2843900460dcc075973d022a522c96a83b52e1e3e847959067024607341c640998046035a042c545080210e401187ab268a195493a87b5083a113c00f80851c4a08040f6973d15b502163d58439080215149a2927523c6007c32a8677080e222416080df01ee5c22010c5830109007e010801f0581008e0ea802302c60434200865d223a2e0c9358111121a447c04c85df01ea46a416d410d82c6008c32e8113021a0a6493581ef06962ca214cc11302c64a4c719896c8227058c011865d0532044c0f7cb7d0c75044e0ea85df080203ac015822103aa044c9f99809083a113c56d411383aa008c32e811306ae139c0c9841d089e0b948f2411383aa10040f7811309ba0c0c1aa830705ae201c1218454860f07542ef840101d600ac32e95fd03e6413c5694303867a0d6cbc542db8bf2614a0f7c1d500460a640b1940b16fa4524c3a8f1b03de0b8c8f5429983aa49ac0888023120d0a1e9ac840883ab058c011865d2cc506d60f9914482c7101c011885f281615843d585d304160a6449b40f78ad22c9c43740a9885a5c7c97e8d3280470c1c184802300ca00ac20083f52f1a50cc3dd865d09ce623c1a2824d050e2662011c4170cba0c1c184802300560fd42738339068a02a420084b3036a5654a279189215e058c83a84352101008e0da83010612008c3d58e3303aa4e8407b41d580464f420dac3070f56174c33140a9860e1eac16d820b060e1eac16d85d106020c242da896105ce1004bbb82968047008cc5f80a882c746241a740a9860e4e7c32e80a902c6174c4b681d11e365decc47802324fa02a40b185d1060e4e7c4b681d11e365964b8385d30bf207548c49081211e1f0c0da8fd7157507561838309309e00aa0b1c0a9273e1eac01190f103a23c2c0e29319317620ec69340a9a73e0c1c184830112da03dc171939f060e06fc3d5802306c20c2401583e7075e0c0a011c4170cee1eac0118873177e0f8c1e040238cee0c1c3d5802312da02a49688163145a62ec6934163860e4b54424850e81530c1c011896d06a219dc3d581d107b2058c05480a302260614c5d8d6b069902a60ea885d012602a21ecc3070cee1eac1ec435186120c1c3d583e107820d4401543d980f6204a1e0d78330cd0d46183802307c225b40e88f1b061219743dd988e858300acb0380f683431bb40d0429395160d441ec4239a092418c1e08fa2815362ec14b400f84721a4400790f524aa188411d83e7030a0b040648235052645241a383ef102e02a424784e3008d0fbe36f97e8801f1a4411a82932df20fbc92a8eb3090a2fd4ba6800e87df48b41f743ab8cb23cfa149c411047208ec2068b1b046a0eac14c829b052610c4a1981eb1e350eae20982350406103411c823b0a8a08d41f7869304260f941cc83ab0826145c2ef93a1046a105478d81eb24c600cc74f4415a866542cbaf4413842608ec11c8545081a0f941cc83ef0d264d1420a8101082631f220ac40d047208ec2a283e5073210549a28afc882b084c9a2864b07365a521d5d34507562d4459e84138c960e6a1d5d3450406145c34983ab1726275459a855b310d10461c785de881b177c892840102ae0ca21fdc48d222d0fc677e81271be90f666fe81271e050dfe78393c70e450bd617a955286eb5b2c3c942f385361dfc14842b18126025425782f32e510a262a28c00831f16ac2d786868253035c34980b9006604a4101818f07b20dd20c7c2890d262dd40c74289a77208149fe41298562035c2ef80f505120e3c00c93b92f3a070c349807d2f9243bc55c818d0baa4824308881f057e3114094428983860a2491a42b186ee035a0c7c18f1dcd06a62a2834281730fc42ef803301e203d405c863f0cca1f1c38b81a906fe13d4061921b05610dfe66294dd17fd06a61018177080e07dc5e783fb062a13f40d440b98bbe03d4078803306a6377c05c85ed0bbe03c49cf8af31b4605fc4a8837e817313d432180b923ea032a201d21b01950fee00a84f502fd0fc62ef803307e203d40788101213a1c3c20394af16150fce90d803c87e313ec28884ed01e2290a1edc54502010f2e2db842c810b021477a43c99c323f2478243b78d121744a9243b3a42600f21d5cb490a2e2d421d3c51102010e6e17c91b922c9032e06582b184b24d142a28a0d04b20e6c06183a7142e0ac450e84ab2ac2539c4fb85190b7e59c40fd89c885630964b518a190bba2834323868b056250144fc923d2dd25c921d3ca0d04b25a8c50c868b056205dc3368a1d0c6a195c4fb8f21053a27221cdc01514220ac412c8a1b0736285c0bb8a1d0ae21ec43d787a121be1684b518a1887370ac412c94030f0a1e1c86f879d0f6216842b8839a856309641588a17080e00541d38a190b66287450d868923c6284c0bb803d0b9e1014ad387ff0a36561422b8513109e) (ReplayFast.packedGroup 6 0x9ce45f839d1175059e02e806102cd08d6139823500be018428d864711d65c5448742738afe121c00b850b02ba017403098ff0b163a8433f92211d59005e285808300ba408487694ed04c6028c0a490b70caa195c329811d090e212c0ae801704e619fc752858b1da109ce76c8ee11d06134445042578fda2014165882083e7017403081f2848f017c02e8061122e00f4435897f26524c0c982423580be018c0308917007a25ec99493ad0b910706030805f037b0da47b1416786d23aaa0afc05d00c20dac75540839146020a0adc54510fd0566288890881db1ccc65f40838106017c0318061122e25ec4bf891d0f521ccc994803c8107144402f806300c224244a9894f123a1ea4399807ba652239a001c16300be018c0308003072a53a403d8285010605747b34083abfa020c0ac850a81071a2c2a7407b914620fc02e806100f65a34758952131fe141ca62938d1d6a54cc73d84d1121e2574475896912ca0e742ed87fa80f70174031807b1d160e54a74828304fa3afc1348533029a020c7698dbd02ae3a52041c2bb26a6195c076407ba8ee1a2c28394f6802f3aa4775858b1db9000e0b185450d16000ca9a84950a960704026807b2bfa3a2a001c15f02b65a8c25684ab000606f4026807b0469000e256868b0a6605342a793f702ba114c21985070006020c031805d1dc63a5400b8de082bf056c02d94e90322057cb518167046b212c02f805d00c23a1c74590210bee3a1474785831d190646345894d095606420adc15b10fe221442b887d1116017c123889b046a22bc88c884b31ea1e148ff95612d9221ea11ac05d00c216e424c9305059608d2123c68b00ba01840bb927f115e212c24c9305059616cc11ad3310c1d056e0ad823503ce239447082570e061c1c38287830f721cfc12388f72bce446447798f51095091e34582cb0fce06542a984930c1e16cc123425780ba01843d388ef260a05dc47b415b81e2056a123d27f1095085e42c81618c965c820adc15b042e079c0b088eb09e6239211ac1e710b505860f396a311ca23ac02f805d10962b142078edb02c23dda10bc05d00c220143f687fd266e1cc438287a7260a081e40c8177104107ce98296830fcd058e9a281630343068442a4163933e151445a816313264be43d48733266e23f20b1c1f302c61a4c00e41f390ea267c0b1805d00c2151445a81f30dfe1c5413982c50e9a0d848b288dc83e7058c0f9899302ee269c0318061273107ce02e80610eb107be48e899e83d34cdc0da41e7a6424cda0ead3ad123907362898511107905c60b88984836b151445a416382c64d140b841a18a2a255a0b8c51112ad05a6877810c82c74d144c241138a8a2f42088c92f00ed02cec41853528dd01561d791e0801f4e7c08f800f0222044c6bf805501662fd2089d0f5154502ce32d80b3042221ccada4055801e04441778691023e044c30f8621309a0154a2284512d0d044e00782ef02221a4408f85f100aa43d43134111801e35fc177824f049a5fdc1118227273e0154992859b0b2a5c244664055963626c4c26400f9afe0bbc007824f0bea093411080552fd2044202ac2ef001e09342fa8221049e35fc02a8111a88e084202ac00f0bea047c02382ef049a54fc02a83470bfa61fc24784e280ab0bbcab883e5273e49547598b45118d003e177811f001e0efc17791111afe02dc08992630222047c11a8d7f05de1a440b181690c4e2a8c310984d01660844c3f81e92fd201544718867091e220c023416982c6015422884a7095605c4ba68b45219655c20b1c2ef26260f9492a8eb3094e5d32089c2ef023e01640498095019a5ca2007c00f048d0446216803320a23b3481b93db053e3bc45ad8ba30e1a1c2c12b86f10d66085c00482351fce49cc0a685de816f408405b410d8a2620ba07bc403018503be1f9810081cb0c6c5f640c180621a92038c0312b564b5c025802309d1012e07287ab006203c403880c10152008c077837301ae0ed4b878e4520ce012c00a8a7714f2282c22384431519012e1da970f20ce391438881272376012a077c0e50f5600c40788071018203ac054802321ae03bc20283f5051a1e4c19d84b7096604540e1986481df03ac9cf802b0062509c94940e58f5600c40788071018203d4054802307d23fb41b980d701ca0ed4b8790671c8a111c83540e5802a33e46aa8c5921722fb2060d12500b203040b440a981e2008c32a87b507ea03ac9a280f50062037c34591db12ce59ec1b1839680e303c401180672eb203ac0ae80710caa139c1fa80df0056259c33b81b480e303d40ae80eb00ce00c401180710cb224c4ad1830b03ce07cc8a285d32cf501c607280a902ae03c40119759006201c40779189156600544cb924f0f56138c3c9910b01a6120cc2190fe81df03ac03382bc80e30394054815702ba03c4011806700621eac0778071040e4ff2077c5f32eb2462455980ef07ca035c15a40ef87324bb4179829703ee2c6c06b87ce81cb00c435280f100460dcc0ae803129920b8c05480eb00ce03bc5698291096608cc120944f07ea1e4c07240ef81e2008c1b9815d29920b8c05480f502ae03ac03387ab25da0fac33b94b3010a25841198241289e00c4011830b04ce0a3404980a7096e2bec3c940a985ce17440ae87ab0536021414b949f004643c4078868906e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c3e4820880b7000c00683bf01ae016c001800d077e035c02e884b00be018403c806304121f1c396932911dd018e001800d077e035c2af963d045a000c019806300c247241d6904480f3000c00683bf01ae08243e3872d02cd017603180610b990036001800d002f005c31f8002802f00cc3328002801b00343e3872d00f6020c07f85450e5a527c00b87a10e5a1c04001805d00c2145c97c80790f4e01da07fc0030cc223dc99b81a881071f1c04188f70d22173c89680030406216c380805d00c218b2041c5450f8e1cb499b80030cc20d0c0bb87c70e5a4cdc080869106ca05a203dc00d00f61f1c07f80030a2e262c00187cb010503fe3d0806300c22472041c08310b21f1c39680611c3e216a041c0ff0a8a020a07fc7c70e02018402e827503ee1cb499b80030a2e080c47740838006145c3e3870100ba018444d862d0406000a03dc00d0f8e1e1c03d80830f424be439680fe821b008c01740ff81fe01da041c00300260c048a481f7269a15bc425855526ad01e62b5805f00ba018442d933710ae0d648a483251d563d8ca11815d00f101ee2a287c700f6020c03b87c70e5a03fe99b88f481071e840018061259e4c2c9a7884a80f71cb42a28017a822226a006c003002e00343e3820880b7000c031806125ee0822006c72d0019005e0ad830d117e000c151872f02b100362a281588007058c001801700f5000e02d8003001a151442b400d8006016c03d800d0a2621aa006c00300f6016c006805f00ba020c3f6819b02aa1b6c8ab91652d9e2162041d0d50019000e03d800d00ba01840af800301064c1437f90df0a2657bc42580ff2b2a232a041c00d0006057c041862512fd000e0af807b02c2000c28988108007057c2a2800302e20434080417180f6066c0af800d00be01740aa86db22ae4594289897f2ac2232a0b0c15f00f6017403093050e0a1cfc2898f4d1021057e006816121aa057cb6787f682bf003402e815f00c205840b893052d46212c37f90df01fd05c60b8819121aa081a0c8c05d00c249e20b8c17111ae18943fb4171aac2436c410416182be01ec006805f00ba01840cd81f32bb6055436d915722ca0584ab08177119d0586b6788d682bf14cc2a2807b00b600340b0956102be22bc0cd81f282c315141b2807b001a21ec86a80c3033607cc457817724ea226c447839101f6221427991192356212c2d7828a82bf0a0486d80c2826f45dc913407b800601ec001805b026e057c4288177286d057e001805d02c620dc02d882900c24c1437f91ff266e20ca09bc003026d056643f933711c104de0e6884280f71514417405b84d200340b1805b00f604dc0ac88f5124226741ce85d10a2625ec0bb893f0322262c03b87eb0c4a02fa0acc07b026e058c0ac815f02ce144c0b0416780be018447b93291249058602f806102c24ca448b893f10fd058643e893f0079057e0ac807b026e4cdc28a88e682b301ec09b800d00c60184398879f25f21734425816102be056488c88f682c3083c4c78513127e25ca0afc003115e043444d817702010566006865302b2144c8a7897282b3017c03085d3292207dc97e41378006017c03180611066213442881590ba21cc43cf92f90b9a211c4259491041e07dc97e882e80f7000c031806100f6144c42681d502b101ee0318061026e24743d4873300f614540acc00302c6017c0308833265220da03dc07b02c6242203dc06300c224743d4873300be01ea09bc163001a000c02f806111ea24844bd9329073a04dc39989650fca1924342851901c5020e00181cc802f1454484400d8342000e00686ff23fe058c001892900be018499488fc801b000c00b8875001a058c494805d00c24c144d3817713261e9c0da4017800623f4001800d03d20184398879f029a63cc0318fed03de269a006c1710007058c0018017001a0da402f806300ba3b240ae8f6c802f059c0068017076a017c031805d073a3dcc0ae8ed2802f017c47088bf074a483439987e526d245d2006c05f002e14640ac800d11c222fc9069223316900362a28159002e146402f8061001a21f40b0887a801b020c00b851902b2057c1da800d0a0e017c0de803d11760e8c1eb8f6b034a0df43fe41bd80be01740309721073a4bf4323864b1d1207dc0fd884b26365244467415f80be018410b885a82b3020c2a2815902be216c0f3885682b3056448b415f8106057cab0824682bf020c0069021002e141c28c805f02be1cecab081bd11ee0b2c1e1963907321ff41b588351ed207c4aff41bd80be0184b90839d0c8e095c425415f80be017403087010e5a4c14994956111ed003600b850700be018400681bd11c2017c03083b5117e0e947b2400d802e141c02f8061001a07041da88bb07463d92006c51900be0184b90839d0c8e192c3248f65076a064c1dc82bf1ec63d7c19e800d1ddd005e030815f002e142c02e815d1d69057e041815f10d61444431415f82be059e01e851111cd057e0b3815f1096020c02f805d00c20e1c39887050f3e08d4123897b25f209d4aa58972846b059c02f8061070e1cb439d823484af017c03083870e5a1cecba383c3034a57bc12b42358a7214441e2890882cf005c285815d02cd057e285815d0a16005c11a865500ba01840b38ead076a057c755901b09c9059e13e816704e509f61d183a511c1) (q (ReplayFast.packedGroup 6 0x2dc4540832101e20c6c0bf814b0029062633d80df0116000caf3868705960c6c4c4956b222a5a8c6af41458cf619dc06f808b1e32000caf386871a762db4165956b0635041e33b810e81bf04c40838ceb020e000c0a286871a76037c2f291191a71037e0838003028a1a1c06f8b6d03f645a40eb4145820e037c0a28b6c82bf23ecb7b414583f61c24083867700065014625410fa80a000a083c0df0ad604c433b8003021e1a1cab085110c4a0054611817f020e2dc46778c4f03f64af2083c677000615ac611817f0262037c0cf81fb2b4233d462a82f9020d043e08785110cee000ca0280df0bfe000c0a28b4316e237ac17c832101e205fc0838014828b0b2c0fd92e72b12309a087c51101be17fc098867700062d8c67781fb2d4650146798f3d031e177462d40df828a44540a2815f021e34d433d8003266a1a1c33b8ae701be05fc53380f10fca00543a081a52e8e39fa087c15f0ad6051428889390cf6000c99a8687061a19dc57380df02fe03c400a814b189e0da4087414b81f6052a0afc1311c5605160a296cf0005051633d8003266a1a1c0988145189634ec30e8cea82975944b859748828b15ac0a2867b00064cd434381310cee052c2ed8515184603c40bf8aaf15aa1924ab583a322d20b14a5681f70fae5eaa0acca9515ed052e33d8003266a1a1c2b5830d02964de428c967b0632194c629414b85f2052c00a41078cee0e8c083414b800619dc611817f026237c479e81071925051633d8003266a04c433b8c5519ea0be41d1851506422bc40bf80f1020e0052098d3450005016e0ac81008007016c2a280330006022c1a982090f8e1e1c098805b0006022c1a982090f8e1c5c3c380332806486c657400380b60514001856b0066087418d400382ee1a1c2a2888100ee052c0018a988297151403b81770d0e00cc0a58693071e070c808414b8a8a1f2c596807702ee1a1c5e682cb096105160a5808b00b6051410487c70e2e057c10198f71cfd057e2a28a9e828b052c045805b0066035c04e81450c8a19943e687c50d3e437c57397990d0e087408881048297016c573836d1bbe027a072ca970411016e0c480e50116052c67c822d0d0e016c5bc831d03f60f4a02dd09315ea012c0bf8649045a052c3438cb307aa016c6b340e581ca424c57a80f1002a012c0bf856b061a08f465940e5829608b4343831d0ad60c3411f815f0e761c5c072423f82960f52072d16501c908f66f880e482973c045f4809d17da32cc0e18693045a359c11e814b0d2e2de20a5c2fb0d0e052c314423d9ace02745f68cb3045a1a1c62c82358c960e9402d422d83122fa41168b79046a022c0fd8cb324261c548ff82fb1e0208f467c96ff1acd08f61168b79128a070cc308f571ace1edc1cc9768846b5e64780422d8ba23c041ca8d3f0a2225e46aa4217848215f2107cdcd068633a4b5588aa81073f440418e971d71081e01e8f071b2507ce15b82a083e33f849cf88d080f329a403c41ef898e24620f4c21b01c607060e08922839b07342e78689265e08f433a41cd8b9e1a2430f8177223250b4203972e812f025c04d853083230ecc080414585862eb207fcfef09ad038e07f80e31b3a258c0a28b07080a509c44440e381c60644216801304121f1c3c394031b450646aca80e398da49746b78d950a8a300429381f11a1a151460080ff28d614640c887d10a2a2c1c071842d1fe650246d24191a9ca51ac23e83a305f21d0438f86a307860f14aa8914b017605cc0c840ff851207346ce8b8d03f607c468680ff1b4a0b2c9738cc681ff07346ce80ff0a8a30045c681fb2ac231b40f88d0d2aa61c5c39d871521be59c49f5853903d103fe0e68d9d171a10b42a280ff180107360e681f11a1a151460081ef2d9e31b40f3d1650e2a1c5c86f873b03cd07c69a28289085a18fc66380b9232107362168545039a30020f7d25d1b2907a64af946b07464faca72847d078602ec0b982a50335079e345946b157e4faa0eac379001d07360e681d518d9073637781cc83ab08243e3871703aa484c66341d583ee07d20e6c03323ed07064d98c7681ab429429e8fb68023173c2be8177047e035400841bd84525574a99949a836b1964210963f0421000e001828e8343000c8e0419b80061df20c8c00328e905c6001943c82d3000c3a141678006469a0b1c0030f8105866c78b8704a633020afc3c319f1056e36c847482b35874a5541558a465552076c0ed254104360fd93c52aa103fe01996b681d309b41388fd281073f4476b826f1fb101ee2a2810c80f338bc731858b1ced018e2418b9680c3192ca3e405db096293c2cb805d14621a4c0e1806102ee29e400e89c11eae151406189dd14ee0174518882501960bec314839911a23f82030ca6d00ba28c453b8545018620947ab9861291605040658a7d13ba0b643ec920880bf000c15c405d84b21514061805d13ba0ff402f8a7901d209e4b7f8a7680bf27741ce854501860bec3148a7680bb01741fe8ff3309501761fe839d14f21514061804b14b6192453b805b91f64cfa00bc3c90246049c6ff400d863e3602001c003001a1f1a001c01700050036006805b000600cc02f80610f0e1cb42b6862f071223d202dc003006650d4006c003001a0efc06b805b00be018410487c70e5a4ca447a405b800600341df80d700b6) (ReplayFast.packedGroup 6 0x25dc5d08d2507323d5c7ed4137826e62f20eacc8f074a339a072c23102b60f7c6de8fb91dfa0494708405f80be34440ea8d0b01ca33ec28a851115b2342407a8ff322322f445b380e3022707ec1c0405f99f6044c07285111a121a2c0ea8d0b12165a8c07185ab280a30f4b3c805e83ab039467d854517a207346888d0f12220754c1782ab16ce30f417c81df192d075607281cd1a22343c2ed80e30be6191c20380030b6612648a68a932189039668981d501ca342a0eac0d704121f1c38b854517a206dc0fa81f72426325a072c0d70066039468741a1b02600f2082c651313d016e2f980d706e61592006c105080a109c07880030a8a00cc06b81d5034201dc06184fd0cd21f3434f800d0a8a5abcb1b919f058a3cd402d41a1834200cc0fb94db062907560068545034200cc0fb8661068618fc33287c70e2e484c61a8661001a15141a18033043a04120d0c2030209003606b81050b9e4c94551848505de1a440bb972f03420414330979903a6003470e41d386ee173c0bb93250d222a8c17784852e5e06868d182e082ab35bc52480fb18c1041606b851708720414a85917b0f8a145ca5286d3297104160828517000610e434994c30d7a546438f913c820b145c04e81a1182e0554b4d810482ab02740d08517176619140018c1702aa535c3e6869f0b7a1a4c0e9838f03862fcc24c860f058a40541f541d3813a145cac5415589fa13dc27880c3020205545ff41a1813a000c17781d3082206820e9c09d0a2e527c5d98b35006601dc9fc87c70e5a53420d0c4fd09ee030c7a38100833f41d4251908a83334b4c68b418f8bba4ffa0c4c40510e505fe2ed807682f316cc001417189f2000a0b4c1f70b39054e32583a5316a6294906868302f20cc20a8c499000502a61d187150e2e437c39d80a928d5052e05d8166826315145ea410f8e2a1c5c86f873b25c21a0a083c0bb02e6059a06fc58101c5033e0cc8168813f16ac1e5408b890619c203ac0cf03a500562f2801480a3370c2ed8dc4802b17746e440038a8a000c9a2801500a2000a00ac07519e6022c00180150d1601d404f863d0cae314c1d191650e2a1c5c86f873b0d0a02a655f83c4813f00548a780028117000c03a814a80a35a8c00a40478a8a011a00ac0152b2a000a00ac003013e59dc715809f00063a7406f805115d615140fe95b92bde0052028c0df12723a741d18003013e194c028854503fa041c054911901e22dc407587b507ea1a1c015929d2b4e022a083ce9d0006037c2a281fd05f2041c0a6893502fe043c07ec3a30e461cec3ee914b22c203f41e1946b29ca0abc05d851d0341043e00180df0a8a07f438b83f2820f037c74e83a300060f1439d87170a8a45940fe40df9d3a037c00a81a50746027c1e2873921be0f5c08386872ca21464657952f0e55041e88c800281bf027caf78002813f027c03ac07501be15140988bac80eb043c06f807500a2000c0a981cd0d0e17742d380610fba1f942a2872d0e822cb40839747041646940a883951531054e1d282fd01be01d43238003011605c40a9817f0a8a18945968015014203ec2eb83312e164e220a9c08b02a605c61d280750d0e063c72e803900bd054eab3800281bf000c06f810f02a61a24312801502e2478c0bf4171874a0dfa0a9c0df021e1a1c47d85a6821f01d45aa8f1f1cfe0e5402894e90005037e00180df0d0e162403a80df0d0e043c00195610c46028479e85d711f64e22087c6810005037e03a8003021e2d0cc4a8075021e2d542ff839d0636063c06f410f80a2054c878805115ce043c613815f280e30e20a9c0030d1a1a2c73f815f1c55037e2ee93890fba1e1ca34407582a6037c343807500060c6c91d81fb05ee0bec613865706d22c220a9c54501be1a1c2ee80750c8e000c5d68bbd028a46045e6414585965e52098c0032d9e2a7a06fc07500061514ab08bad01be0bec61340df800655842a28269039a022c2448bad028a0c3a03ac13100ea022c2a2800302a61a1cb3c80de82a715140018625002a0754aad8bcc828b1c6c3c58312826301d4045854504d2000c1d181310d0e189400a814529ca5a943ee87df034a1c5c392955302a649d41748bbc828b05142a2800300ea022c09886870d120e8c32380510bae160c30f82c507861cec39e87170e4a554cbdd8bbc828b151403a808b0aae043469980750116155c08685450746191ca72945318b61f74135872d1c3e2ef2098c5ab053901d63238003039a1a1c2ee8131059601d2098c003039a1a1c0a286a30fca169c0988c92828b000c191857f020e04c40a2801502e220b40bf417185f20c8c79e9160828b24140288460820f000c2a280dfa68a2f32028c0df026219ec0018145266a174c343808b0a8a2f345de807717be06240838bad2ad60b3c2ed839d0c960bf4b288061295a01443ee916f03ba1e8419b817108b25b1a0c4c1450ba6037c2a28131179a2ef41ce867b00064cd40458687235e052e5f396a3153d05160a2813101be000c2a28bcd177a2cb40a5956100ee2eb493a90d502fe021c00a414b8262037c2a28bcd073a000c34382cb07861ce486f96f72d462f9a0a2c545153e037e06f831b0cf6000c06f808b2bce1a1c098814519ea19dc78c8b6305f2077c64941458cf6000c06f808b2bce1a1c33b8f19028a144428a818916ee))) (q (ReplayFast.packedGroup 6 0x80c32486c100510826088802f028e01c42a2807704061924173823c828f01441398147005e08f4104821d05960ba41e1873d0e7e1ce4392869f21be52a416782f303ae0c0400184990c1a15142eb80772bd6085417c945522961464116430185e6101c0eb42f384120874174802f047a051c16583c30e72437ca5482cf0e7e1a7c39d871704e6081c17980031e3656dc07a898d04290bce24c96ac85d300bc11e839d022108260888273005e08f428882090d1e62fc101864907160b9e1ce81dc805360bc167400d801a00a20ebc00d03ad083e006820e85cb0034c834161801a0582170c00d2e6d0176006805c85b700341a041b9801a06e20b6c00d02d90b660068c9a836700340d94053801a014a0bac00d02e90b5e00683b0859f003421642cd801a5d52161c00d08450b060068c80857f0034b5542bd801a1f0a15dc00d21850ae600698f2856f00346e942b5801a5cd2157c00d2e3d0aae00688b68547003443842a1801a261a14fc00d13450a76006892a8537003427f4299801a140a14bc00d1b590a460068c72851f0034665428d801a366a145c00d180d0a260068ca2850b003468e4283801a34c213ec00d18cd09e60068b8684ef00345fd4275801a35ca139c00d1b1d09c60068d0684df00346c84267801a35f212cc00d1601095e0068b2a84ab00345ee4247801a2f2a11fc00d177508f60068d2e843b00346ea4215801a323a104c00d1b7d081e00689a0840700346d541d5801a17020ddc00d1891062e0068baa82ff00345cc4153801a2daa0a3c00d175104fe0068876825f00346e0412b801a31f2088c00d19cd035e0068cc0817b00345b040b9801a33a205bc00d186d02ce00688fe815b003464840a7801a2e4203dc00d167900be006802f00a2006464e402f8bbe0034017839903aa0d8498e8c9c805f003401781c3193900be0068c9d001a05342a28077175200bc0eb81fb19ce0bec2998693278e484c39187dd0e2a09dc8ff82c50e9a06ec1b0805d02a6323a017c00d19ce151403b8051005e01ec64781d5278e1f743fa917480f7003401781771baa339c2a280771342029c1cc93c70fba52a403d40a7805e0e14028407b929210b2028c00d138500ce2d78002805f003464e401582fe0d0a006c00d0bbd004e00a8050801b02b403d8fef0066003410487c521be1f1c38b802f0a8a004c02582e71fe64a4ca458215028e14c4053826707a207dc05981908027151410e807b1fde4e7c019800d04121f1486f87c70f42004c5e18cd90b42335c019800d04121f1c38b831105ee21a2009c07b016e00cc00682090f8e1e84396802f0a8a08740098077166a0cb45ea401380f602dc019800d00264f22056c07b015a02de0198003043a13dc27e80b901e21a9452e40ad806601ec10e800d0a8a02dc66d80ad027d02de00682090f9a1a7c0098003005e087405b8cff0ae2348205bc00d04121f3434f80130006087405b8d9f0ae232e205bc545043a01dca6e8cd880f73fbc9cf812e806701ec01880b9080e00bc10e80b70b7e00cc33487cd0d3e1f1c3d080d70a8a4e7c05e8f1b027e01dc5f995b708ee304a05ec07b006202e4203802f043a02dc2df80330cd21f3434f87c70f42035c9cf8f1b2b6e4f2465c8cd919b611dc66b40b7806601ec018821d080e03c4585802f0cd21f1486f87c70e2e52942a280b32436040203dc40700f602dc01780d704121f1486f80b2816f00bc05b80d680f7101c01780d704121f1c9cf821d0a8a1f3434f87a10066105c78d80b9291656dc96a894d00f602f40888cd9015a01da088c02f01ae08243e6869f006608742ed81112c9633fa05ec02f0a8a087405e8d232052336a088c02f01ae08243e6869f0f8e1e84019821d0bb611dcb258d1e80f72e7c5bf8b9b08ee2e72017c07b031600bc05bc2090f8e1c5c2a280ee805f01ec0c5821d0a8a00bc10487c70e2e1444a52921b17e500be05b939f005e151410182051fde233205bc18b00f608243e380b70a8a1c5c28980ee816f0444177802f031601ec1b08013077e15dc03f8a83016e4f6a088c18b0222081cc734111831601ec10487c521be1f3434f8013005e15140958111027d081e056807a831701ec1b081299152177a03dc07b0d2662fc03d802f0252062c2ef407b801a101c10e802f0a8a01ec4c18281007a18fc0ee407b843a52dc10e820700f65292103c21d0a8a5a6a03dc645074a0772017c21d005e00343e580310c7e01ec2ef80191616199c3e290df0e4235b4103823d047e62dca5b423f843a4aca103c21d1306081c63a407b8f9608745ca92ea805f177c07887cb0046004c2a2821d005e07dc03d88f12df62272017c2e30a8a25c4017418b83861a4c1c7931d137a0f3c0c58348847b08744ba422d84262cea059c21d0a2252940598cfe843b0d4c00982090f8e1e1c2b6862f0a8a500c9e08076810b0b14042420b8d1e12ac4a6992313b107f62888b64832703c412a4029806e23644c0896b13e223e200cd3b903861a4c171920903fa153c0c980190df63c6c2568831004a00a4194815d15a507f60e186930d2e0b8c904886703861a4c34b82e32412468c7f98b5c83eb4afc8b041d7ab4a36140eb41ddb026486c0a087152d42142a0ebcdb501ea30640eb8715243633720ebc0f51832372c8ff8cdd059a61844ca9465317a) (q (ReplayFast.packedGroup 6 0xe8c2a290d5017e030a055c4ab01824d1434591e301ba02acc428d2281574d1434580e9124e4d1434590df298e146486a80ab0a9d03a6c428d1e81bb1a2c06e85ab01c662142d582f9268a0c8c86a8a2b22ca1c543909161268a1f6a06ec323226e2dec9a281e71a52017c86a8a2f124e03ec17c8721020a02ac2c283f11e89030619182cf03ae1514160809f05f20374aad82c301820a5c21c88d300ba0dcc07d83111e663cb438a84c32af503760eb809f227603747a581a281bb15140eb82c105f2027c167805d02260b0c01882e300520a5c8b287152b421c840fb9689020902a603c8407095a12942558453273e1514054959503ae02c404f80dd0d26015412f8029057e568206ec079080e114c05484ab0a8a565405881d7013e12ac167864701ba077405c40dd895606e405c40a9895602a40eb809f015902a625585450d16478c89b9345229e43545bd863d015203746208a03168202fa06ed13716f616ac9a28c47141202fc1ce8c34817f02ac1da823081534d146448c43176a1f6c087921b186101e60db90d521f206dc89b97d524ea453c32b8b7b05a21a2c9a285450a664e7c03c81771eb256acb429293029a228c466807d01ba030c0b5817d006602fc07180e9015255220bec0c305f2294c51491650e2e03f20b5ca030066281206ec17701ba05ac0c7817d176a31fc5a581fb076a1f6c7f4417d806605740e48c5e82d7038c0198c6a81bb039402f80e3006662145ff4079836e4d1489b92750a8a453c32b8b7b2faa18f48a890f900f2038c07480dd018628145388155a2ca0e8c08740dd81c643e40c780dd01f6322408b8c7f1e42055403e847f0be6321c2ed90bd08ca3ba2074ca2b188603960c780fb01bb3d141838df880f306dc9a29137229e195c8a880ab0d161bec019817924ea2decbea84b7125a5b3406e8079050216041838e7281bb29ac6918c83074608c203ccf2100f102ae2a380d1009a142a03cc07d02f249d45bd97d50a8a1a2c29990f90df612dc04980ab01a624b4b6680790af6092411781eb1c4a03a40a680e513b501e60bc939f265e569c11988cd00f2070406e81931eee3ee476d817d029e05aa0dbc2cf026a08640bc817704de06dc2a2939f08fe1a4cbdc850f0a12148c241854729f2011c25b91a303e10866167813502f205dc13781b702060174202939f06e60864ad3802b01ba11fc287421982ee0b3c87c85d3067e11fc03e8297031e05740e4d0a908ca3b6a0dbc17702f203c40d1c51504ad04d6167803303ad04460bb81a31af1040e87a8009273e44dc02e81111c960c1c838848107ea5f0494191270206383426e80db06e2259c4744111a1ea00249cf913700ba064c1408e4709020fd4be09283224e040c70684dd20bd040e2a38549218e56dc1b84009a26e017400490f51c9e421c9fd83fe801342040048e4f036e421a004d081226e017402c80c90012421c2a68ab30616137483a4009a102002483a830b210d0026b65982d139e422c04a857f091e4204843854d036e393c02c8219026a047c0e4800931f255a479b8ab10992040c8354015802a0442024c43300910c762199236853710cc14d429988660a620eac43303a9000e225800286371124001430f886e000a185c43500050c2621e8002860f10fc00142f38882000a140c43b0005081e24e8002836f110c0014193888e000a0c7c4f3000505762078002828b13ac00141178b72000a04dc647031d02160528084811300641a4406380ce018a042c09b1205006e16d801b068601067f985de8037177c0a280030bfe006cbcd85f304ee3fbc2888247020200640428fc301e2095456586772916017408b839d25aa573c118401b85b6177c0a280030bfe0054014801b03ae0aac06081931e360a2c12386491be2081c11f8041013d02162ef801904aa05140018029072a0aac060828b1e36522c123815d010a02220a2c01b03ae0bcc13b401b84ee0e9c12385d302ee101ca03834300060954060839d0516177c078805d1be208fc014801b036e0b3a088c2cd00520d0c123869b047e04440a282cf04aa58c43cf87e127120e641b085df04ee4c7428882808223091c014830702220a02183c3430556051412a894906c2075c07092070bbd05160a2839d0c5618a2181c2fd074a0e0a007c36110c2003c02e43019fe601da179c5b909320ba6a65802885cf0e7412340fd87461cec07e83c485ab05dc0eb82b983f609ae9968028840f15642b693f10f0a115c86f88f30a1103a610380e91d5e09ac75e40e981d2340a139d0a109963d020f7c1ef057209cc19a42b98b02128a0f7c1ef066a132485a4273875213242c190b2847b0dd4001422d85f60be405b421d8a2205fa10ac2d501ad08260bf851104f1081e7e98e9b04da3f720d0c1a10201080e15c8fec82d309dc0fd827881db125c001402f87d2012c076802f07d2012c07682db001b00340a3c511025500360a682f9001a144401e8327278e03f2076cad104ee099c13880d704ea09f428d9671079a05a4076407780ee0b6a088c51104ed01de1f4807701fe044413380d711f62102088c3e900ee192407f851105ce00f207fc2710a220a1203bc04b00a309d4017c511051900a6028802f047a00a428c850b022205041ce8545302601da014c209028e09cc10380ff043a101c00184990096) (ReplayFast.packedGroup 6 0x5600a807a81534d1405480c7059e101c0bc82ef05c6062c2a28343059e02e401482b70aba1f4a063c0a9268a0bbc2f982b7146a19ec349908f07ba101c55c40a9a68a0b3c17182ef058a151405480b183ae0b3c1728113016103162ab959e8153075ca3487870f6202a42b99649031502a6b248342814b3794c1a408f81e24ee41b0874d11a214a4023407d8686054413b40638386177a016c02d080e170c202800711d2451a016c40700b2032404880930b86265c10b86770cf618ec0c4866d06e60ef41f54027804e006401a844d20be443c329917d229e2e149cf939509ce036c0998e6110d2072a013c019006a194c8a7917d0965006600c80350abe10149cf88db003200d4c17807d080e1014016939f004e034c06680a50056256c031808e814b081456b408f805a01e61b98102804f009c00c8407006a60bc03e855f080a00b49cf84b7090212142d29523044600ac4ad811121ea01e4031805d15a20dcc3884079805a01f4558806389aa177a00cc01903ae01e408b85df089a100401684ad08a600d49cf888901e208ac11185a5011e070c1c7869301125e740f98062811f0dcc43c401983ae01e400c811680f301e4013803504de11342a283430032062c0d1857f03aa1e648e581d7273e0aa478d80f1052e0764115954900ba1924056871505f203ec3908333055a458200cc035089a114c016939f0bbe3c6c0788019044608041158373049501e60138035273e5ee4b4291d1126254ec03c85df004e02b402580f1052e047402e90f501c901e601a802723a24e7cb4289312a7615141a181d7057e02b417c826a805b009c2598035005a00fe9cf82a90bbd00b6016847f151100b601a8481090a16941148481014a009c02181d7006a00fc02e90f5052a62bc0168117015a039414b402d8802029401f829521ea017401a8481090a169404a857f273e088c44492e9039e00b400b8e0d077e08dc0ad86031bae60940ea87370e2500fe01a8481090a1694013939f01e603c407384b30446381a016c05d03a200fa013c5df194a01e42a280350152089c1148223018e19642cd80c5004e0fdc014830100fa0844130802d05de2184469805d21ea0234067965b011e0ef41ef82d70af1033e0449211241100b656883b5005a03c402e90f502320dcc784402d805a1422063c035015208a403c85452cda03166528408815332948e880350b4a184c308867d21de00d4952939f12a203c4bc395a301d6059402e90f5023200fa03cc035273e114c22685df1e3603c4111822b0b4a185c3098611049a43bc1b9403f86e6383201ac035059e01e4054803f080e075c04f812f018a177c2a28076818b1514080817f03f60c4c3c6871f032102a601a82cf00f2151401f84070152144489d80770bbd02a60eb851104ee044c13c403f806a04d403c80432f32177a01ac079007e00d49a280a90182031406395bd017e1f7438b8545019e03c407b40cf8c4a06aa063c545268a03149699345018e4d14ac840c78d123084a17811303f9031606285450c4a040451382f90646459438a872115fe4582062c6890a8a189408080c5148a145452f89b92ab630844e940c585f20e8c44340c1815200d434491e3007e01e487c80e30d12478c9a2805f01821514312810114a256e4aad8b0318422e22060c68923c64d1402f83a306460ed42a090910b02161445682fd074102a601a93450d12478c01f8079015102fe277851b07460caa054c1cd0a8a18946b6836f0152017c85c8d9281530be40548d1512de56e407e80ab8e2e03ba054c0fb05f20c8c5a98614806b01e401a84b2813734a40198d2280eb5b3455884ba806b01e401f803521f2114c9a28323170a01bc1dd809b00ea5dac08d965901520e8c68d805f145e13bc28d8e2c8153086c1188a5880eb4d1404d837d01e252fc03a98408087101c259403f806a565401f80790d9d00feab0934500f200fc31280430d12478c0e680a9188231ac50181a50d9a30ba054c079007e010c3448a7b0a8a30842888baf02260422021c689039a31d462e85450202145455a8c2102262d1a01fc079007d00d603c8035008616ac01fd595007d026e0f086550f69010e01a80790086101caca94b8808717fc03c84b2806b17fc03c84b300f243e422984070802026c2d585ff268a0c8c5c2806f07764e7c02185e10c06178c0cc8323074602a4a3587df0fca1c943a080ab017e0f1c01a958902c65d2201ac035016a049c062831d01e61a9c0678100817f4154403909e8157395c4038e3c81531464a6280e3255e086a021c5ab0bfe4d141918b8500de0eec97180a901d20e8c8518e5b0156031407980428157049cb5240a98c9616ac0aa93450331026e2ff934506462e1403783bb25c6026c0548d1f19fe17740639345273e222401280f1170a59645148115002f005c1e48f55024239ca054c5a90bfe01bc9718323170a4d141dd82f90bba0e8c45682130381026e2ff92e30646124c098854518260e8c054809b03f20b14c0540a98746070203cd0f9092601e422984ab080e02a406093450156037405f81310a8a453c31e9137273e2fcc60985dd07464ffc0fc82c50596092459a82010a2a3c6c55040bf86461a2c8f1913716f64d142d580bf01d315145eb40dda68a12ac06e854517b5037634591e3226e0c8c5bd9345017f)))) (q (q (ReplayFast.packedGroup 6 0x3c2f280210fa60852033cca50bbd014e03380630872014c15b82cf0052157400382a102fe011c09580730079019e031843900a600a4003939f05b21444023816101ae0c0c13e4065880e044c0eb4053856e10e40318029059e001c02985190a16019c023855d000e146428484570b8a1e7c3f091b105c20e94056805b8256299c1484053856e0b3c014855d2b061f743ef87a10e4a171c128951f03ae10e402e806300520b3c0038051273e0b64023802500a6361c13e4053800e014c1708dec80a3001c028405581464612029c03d0936035a025c69d01ad00fe16782b7271100c6325826924361c5486f872123fe08d4b7b8aa4805b1d5438e402b800e09d42898e0b04b203c402e401d803a177a012c5d90b560562011c0252b6e046200fc007008d005e0fd817e8013051c00481fb074d00269b7878d0e3e554c0528246800f177c00f8017000e002409a802301e20eac0154009805a002400f80170a8a3112004c545000e005c018803f0012018c15e40098872007c00380710046001c1b9801f007e017401881d7002e012c00480e48097081c0b882bf1fc900fe21c803f00c6001c2a2801f007e527c01881d7002e008c0258007293e007c0eb802304fa09e413b82f927c600a2025c0ed00a604aa01fc023000e0dcc00f854500ba00c424981d7002e2b441da8fe3007e012c0b680550d1e14ac2a98295224a1c4202ac16900a703b408082f502fd00c601880170046014c0d384b32cb601542ef808d2e56247c28440558062014c2ef80172cb6069c01183bb000e03c41b98ad120d5014e0188007002e008c03185df01e201e201fc01f002e3d62018c01f002e00c485f924f215a0c24c928e6a8063001c00f81d7002e008c02e908106e6027403190bf1eb205c402580e4805b012c2ef402b803e005c204401f8bbe03ac00f8405273e3f7a00fc5df000e03c402e80172f32007c011803100560dcc2599799057a00fa015c007002e5e6401880eb00964e7c15e84b311aa03c402e801f080a00ac01f802d00a6001c11182cf056e17cc02a8f4f024a4302029c24905ba0accb01940d31922294153402d80b208ec049802d04c618dcb01403f9e6241f409281231c9244947d2403180c603ac2028007002e007c02580f12f3200c4015802306e6016c32c88e88063017403480650b864ee409f858f07bd007e21c80db00465d64960850a802f101c01f85df000e00c42a281d7059e155c011801700c6008408982d7003d0086014823f00f6091c6998072803f044c10e8084802f03ac2008007059e00c42a280f1273e00ac00b805d00460dcc1da8ad120d6009c832801f0122008417891d708ce3b1a010cad1076a0b3c323802103c6014c227824c804315145c08fe3049e084c0f5816d24c6020c1cd807a803f008c078800706e6075c0758401006215149cf802b002e082c074821f05be071a00bc031000e008c00b840703ae007c16780630a8a2b440588ae9041d007e011893b01ce33f400b80f324d6628c96184210cb2101c01881b52c7e093c70380630b1d005e2038023002e24ec0798cfd24d6628c961955f00624bfc0da808b158d005e2038545000e075c167803100460b6c16c8ae9013e031416b4013a2ea30fa003c023000e195400985452cf5004e32a96732ace00c42a280070caa4d1401191e30f6a49d449d867908321074598801f089e008478d81ed04920b1422e935f2206217414a845f0a1e050403f80990526005c118894b00261f6c2d581fb0cbd026606180cb13f2604a03fcb3f0462030c0658137139500869a280230a8a19543da91e306be113c00380311662107449d92752ace4b0c03f8e2503a2026422e823726be440c01080dd135100861498017046209ec3ed8aab033a008206ec0c304ca2be4aad8a7a8133074412486f9312e06b406180cb13f21afc74c89a8800f001c0f084070caa008c182400783c219549a28023221e49fc2af83ab0cee19e4345857d062e007c0034055805217947364023813214142a2959500aa177c078805d01d6008c06e939f1e3603ec048939f03ae088472982cf01b2044c10e40fb8bbe03ac06e8023273e3c6c02a81d70442394c16780d9022602f40ba98130282023a06cc0d9005103a601495a101b301ec1238255056a34cc06c40dd8cba623c06e40e582fe15cc08040dd8046177c078865d249e31142739663068a2662048c27701ae099c40e82708113144406e817e80ab177c04892d500aa022420097408113024496a966480ab4e7c9f983f510e606fc32e924f083a022402a82252ce9024604898dd27e502462ef939f01221974296851901ca03a41fc840107ea1ae4954988f1f7d03a6011865d0812222443995b703da0b3cb3a80550562075c16d83190226062a048c38f004602440c693f481cb197429182ea81bb075c080803d019f07ec17d826a818f0dccc4940a9897e5b2c167815d056e17cc83b836700ba063c85a408f8a16143c29295f2811306c4453408581ae058435f40638bbe5e749a2854500c6146409483610bbe48241cc91a301120504042823f31a2091a042c08530261c546ba80b6810b08b4188406380c6021416e82ed0bbe022498e818d011e0ef2031c0631f290216054823707ba4e7c04282ed0d26153c0c680890bbd021616e869311a202142d2848d0f59) (q (ReplayFast.packedGroup 6 0x101ca458ca50cee4b5437d8553158200640074021abfa143a008c00d080a004200fc071042900469cf80eb1fbe00362ef8011003e0032008c00d0022177c0118209002200342ef80230042151416d4023929a055c0474021804a00440eb81fb00b60192006c5df001a00440788021004a075c2a28401273e222401182bf0352016c0c54023804a0e7400481d7000e2ba416795b700465aa41da83732436043c83540218022075c05e854500ca091a006c0110bbe4e7c010802b1e3600941ce8009002203c400695b7076a0dcc83182010446113c125402b804a177c010839d01ea006c9e387dd007d008600885df01e24e7c00681d701723c6c00b95b7059e027c2ab880e802f002456883b500d500462ef8017007600440038021051a00f42a280510201008601085450a2200ac06b40218a22151401081d7022e004403b826e802f008409a81d7022e004401281f7002e099c13785450a2605a412c97e1005d005e0eb8021022e00442ef8511025e151400f8017020100ee0128011073a0852010c545002208540088021011200ae012839d03ae001c13a827702d20142010c01103ae177c00f82bd05d20b6200fc5450601004600880410056007c0eb800902ea07ec0128011073a00ec1578020807700240ba8ad10732001c16a82f7037a4d64194402b8012151401281d7000e177c078805d007600ac145801b00f6192401482cd01b2021ca5682cf047e175c32d82290b4a0e4c8698508805700ec17d80110bbe0534003802b04060b54053402b807600442ef80f1004a011c02e85ff03ae3fcc02881fb0546014c0a098bd0e5a00aa029c8fb31d901460299200807700442ef85450d1e00940eb8007051e035c12386491fe602f40fd904b0e7a1d6c3d187df078a0f0c34281950a321544284849308ae11a413692ef005100462a2801100a200ec2ef4051804a075c03d801f00fa0d0c08b965c8077004401280070076014413a827904de0b2c0234051804a0e740eb800700a20a5c15f94a300a7412c0a087df31d901460eb8025073a03c402e800d000e045c0a8965d014e063c18d93c70ea100ee01281d7017a035c15d80b902a25762008c1d70bbe03c402e801101ae0aec02980b88023001c008827504de19240eb8117004a0e7463c80288023006c0128269000e004414b829f008e4f1c015c649073a1cec3ee97470d061a1405d8197054a14740b340118022075a012c5df005600ec7f98009051200ec028854504aa075c138829d050600a40478f1b02820094c0982cf2b6e2b42028c009005600ec0eb827100a23fcc141805382a20ba2028c1d7001200ac01d81171fe60a0a01dc00901fd00ae004828903ae054c2a2825503f60bec13581d6804300340eb82cf026a191c503400d801200ec0348053001a09c4133802b04f9003601d805300a2177c0048021000e1444006828480a7177c029803b00420c3403b840b0bbe014c01d839500125e0c031803b0042002407f8069059e057c16c4071873a604a028c051007700ec03485df00a600840eb800900e601c4167807906323fcc0dc4079800e23ec49e40738012001cb548ad111f61a12038c0530012177c0eb807104e2002414e814d040656dc1418f1b002101c603485df00a600840a681d7000e080cadb939f1e3663c413a829700230544008403b80a6177c03880f100ba11e428c8069001200840a6803b03ae01cc284820308ae63c4141811727e200a2039c5190a660534004800700be142c1018141052e256409b80bb032e0b1c0cd407180d200840eb921b0e361e2c0389403005101c6010806924361c5c39d871d0d4210042ef80f100ba14642058009000e0064a12854d008a0654ba3812d098e017a034c21500d21464284850b25aa11fc2a6406983ae014c0388069042a001c14782cf02ba0c642df80b880e3002456883b5087201ae004800706e606cc0f240698bbe102c059806392a254ea029c5df0042075c003805303f6018c147806502ba0b3c078806905720bdc143406980120a2400380b703663eea032c0b300120a240fd800701e2019478d82cf062a56dc38a80b703661c84ba4406380a6008406781d680b75bfc0144053801200840038175017a63bc053404b8282604a023cbf7108a04da010c0210a8a006c03d40218a8a075c00485df04d20aac07880211e36008c06c82ce80470174123800904aa0e74003828b004656dc1da80c7047d0086003828b02ba0b3c0eb85df01e20174123800904aa0e74003828b081600a4070869d0bae538c11f401f801215141738254801f001c12e82928013018c00780090a8a0084014801f00290086004800f0a8a006c014801f845a001c16c82150622176c38a801f21be016a00fc8fb073d004608b82e8801f0084adb8009001e0af4003801f00d6004200fc0212b6e002400782bd000e142404b8011a74e011a007c3610042196c0048007001e00442848055161e124401496bf13690046010800700d6007c114810b301e58ac285400fab6e001c9ca850910a6142a004c5df00a615140038029001e218402e800904ea012c13e40098a8a003c00881d70052002402940118d22008400384070abe3c5c00894471546074c2f7965b2262006402e811b0525014ea4f82088043018c029949f0412018c2a28053293e0b3c014855d0bbe) (ReplayFast.packedGroup 6 0xee03f8002805b090c001402b8482000a011c13b0005007e00180110802101c09d942501a2029c026850a8023000c2a28011224a04ec003800f0a16029c11e4011800604ec0ab94f8801f01ec04280830872001c04f9703001b0034285400980e235c405f8a4c8007003c00f80230006421c00880088007000c0178089019e003c00f80a5004602ec0088009170a4e5495784531f56422c0a194bf041900460178089019e003c00f804301762e149ca91d1255e009c0cf4003801e007c05d80d7000e0044007801f004602ec02f8089321e5dac0018077028a1fa2001c00f003e02ec044990f0022017c01186e50006010c2a2817902ba1774015802d019a12ec242803b216900ae05d800f003e0224015402d8022017c001800f014a010c01194bf1c1a012c02d815d0aae17743c48608802302ec00891a3001e007c43384b68023004405d800f003e02442594011801e007c01186e5014a004411c971105025b42015d90f255d00a6041854e8023003c00f80a50176034c25984b701061bea001c00f003e02ec044990f00ea000c011800700364abc0088c8918e200a463d4011801e007c05d990f2ed60e8c0084029828a05748384011814a02ec8338fa1043641a429e8d988007003c00f80a50086008c05d85450092011c029809b0022020c04886e500be0574838818f00ae153c561804522ca00b400140118176008c024800f003e643c01f80070036017cbb5815d1359003e003802f0926029402180bb01720224014802b001e004402a808700da01942d5803e80db029401780b9092600a401585450176010c044800f00220154043810100da31d46c98db305f2181c0fa406d817616ac0368c7a810f1b54559406d8a8a040405d804300aa2ba46cc837f0079015652e8ae914c50046017849300560044052806b1f6900460178493017200a4bb080bb0046022402a8839005602948338fa121f641ac795906d02461804531400f805602e405d8089005e124c01480230022234c007883900aa41ac300906c801f02ec01180b90112124c014801101c601b42f9800e80db124c0148089014a008c05d806d0c022aca008c0111b7101b62498a7114be1804036402b8172021c0178493005202ec015844f01b602c407080d9015202b427787e881b3124c01780a5008601b424d85ab01b102c601780230161036e05c80870176022401784930052008c02a80e101b641c484390890b02180400840db805e124c05c80292ec202ec011808900aa021c05280db01c2150c7d18fad1df2132c06f40db9f562acc2a180da80ab015499e40b980465b2c05c82f3061641d201dc03b00bd02e601196cb20e20c3c84340a58046022406780b9013e5c0c04f80e70a12142c0c088c5014a2edc11e40b9819e022401180bb027203b401480f10172200a076c4b30479010e017806b010e022401180bb080e006c021801f01ea038407680bc8023004453840f5a0c60c2c83340f380d607a405880c503de409206bc0d70965030602f8c7114b233246f48d98802f1234003928a802b005c00a4011802e0042004c0c1001101d600b80748137005c04d4099802e0262009c017002503ae00b8ba481d3005c65040e7802e5dea072c3b70011038613d800881bb202c00440db802e091206cc01704fd035e17f8008819f0d7c00440c7802e2bfa062c017114102f600b8abc817746ac00440b9802e0712026c017009902de00b8aaa8167585400440a181420022058c0170fb502b600b89f88153005c0d740a7802e407a052c0172a39028ea9a8008813f005cb83409daace002204bd4c500110246a218008811f005c897408da4fe0022045d1190011022689b8008810f19d400440858cda0022041c68b001101fe335800880fb1954004407b8ca6002203cc689001101de00b8d1680e7005c690405f802e017a038c0171a0901ae00b83b480d3005c6914065802e3452031c0170775017600b8a2280b7005c5144057802e28ba029c01717b5014600b8d2c8097005c5154049802e34a2023c017188d010600b8b68807f005c68d400d802e0032014c029001100ee00b81450202346c68a8c3f1a2e045cc1f864b0bba0be42ab84c124a1009602487730531007e0049595002e009400f89f9320900beaca8008805700241af910f02f61152012c009004a00a61af8057221e05ec8b14025a0fa009483782812101009600d8023a21e002200fc009004639241af801f26723cc4092907c803f008c724801f1f49008e00480231f4a047c83e81231e62001caca88d28047002489b80170012047ca8e8185030e41fc8d5910f04b65c7200fc12720f900760048401000e49fc1fd8a908037001cb6540198dee075200bd345001100566028bdb017e2ee2008cd2901c60dec670400f9e7242342649088801b055c0e840098a8a177c006801102ee00240078283000e017c014939f080e176c144948b028201840dd93fd2b6e02a2007c5df002a0e74007801b0096522a00ac00d00224e7c2038177000e0a3c0788017031258d40544011801a019c0048695001e0074006400f8a8a0034033800f001209540a9800700be0034141840705120bec014825303be06ec0088f17059d00460ae81790305003e2ef948b028200346528015003e4e7c006948b0292235400780110af9003e078805d001a))) (q (q (ReplayFast.packedGroup 5 0xc04680e3000a003c051803d18d2000403081410016142a002c00900d6001c022800f004e114c05790a11e8239647db829b016a05bc3b680250d8e0012004c06b000e002400a8045003b1134013801c802b00240358003000e021403d801b004e005200ec2732129005684a804504e5004e00397c080130024008c00f0021002e2a281a102820082004c0a307b6028c035830d0012028c28581410015002628c830d0c921a1405587dc8007001c041802f0a8a000c08080e1007a03bc00f87150282437c2858519002663b47c58c68800700bc035801d000610e4007800711a6151433c808300f200d47da9261001208c400c802d00be06947db842501820052004c0c3019602640a081ab001214449fa805d006227f200cc23109de00ac0168043089e006201ac02f0047144405e401f810603840d040098a220024632401d800610e40078007005e234c0418079170a4e54037844d21ea009c0318293015a086c8528fb7041a4282005cfb50341000e005801b0006493a005c00b0872010c003802f11a6020c03c80590126025493085f91bb603ca005c02f0a8a00ec00580032cf5002e003808300f203b2001c677000e101ca4884050005000600085e507150006000800b0b0651a43c6871f22c9002e0278001001600cc2ab82f90c8e15fc003805f02ba16443c887970f7a1a8c19984c52d9642ca005c0010aae0be419185dd0c8e002c00f80e900f202748da805f003a011401190b3098a3d22011c4cf09863d4a00fc3230c8e0cbc39187270f7a1e542c8840b003e017c26784c3008a3d4a00fc0970a322232005c2f90c8e002c19787230d461c5c3f2830d0afe001c02f9215006a003c05180ee80170c8c2f2808e800317940008073000217742f2800a8003459417c871522ae1c848a586470bd617a400080390b0e2194ba483a30e7a1f7c1e283c328d60b240b982f90a72459438a8775099a066a000c5e50bba175c000800b00d20284020400b80ce0142000c2f90bba17ac32383a3003e00dc000800b010250547dd872503fe1cf437582d30785007e2eb85dd0bca012c024807d074617a42f58647003e5d2407c80230a321392025c2f90bca17a42ee85eb0c8e175c025804c80470f5c01194548097019c1d1843901422754436804a809b10e41d18a751336012e00f9160809336a403380a11715008e0b7814a803f1a8c39287e50e7a1a141e2810707850066807909b21423fa482a90910b0a076c3038018801f1004003800f0046007c1f690f9259a02cc04f401f8802008c00f80c9009a0ca2001c0dd0005011ebea8002808b2dec00140438476000a01fc13d0005) (ReplayFast.packedGroup 3 0x8c00040059f6a009c0024009800214cc0018007010a01ec00d8045001208f401f802d00860164049809524c25ca42fd80f28013000c042807b00360004299806b000e60140138005018a03ac0a290b2800b035485040018002031c00880a3000a001c02380450052004c001808500f603ac0138fbd052602b407892e9016e454c76f814f1ef1001600080c70022028c0038045004e114c149843901590006008800100d600140098047004e396485083092129001600380010a8a00240518c6902020014033808b1b26038c2ab8033021a03945c44005800e0024634864b0a8a04046cc8527267e365a000c0070012)) (q (ReplayFast.packedGroup 2 0x27cb8185330019000e00080230006001c0048001008a01ac00e8439000a0064288805c800b000c000806b000a13bc0d28fb2800b000400184390196151407b871521be2102001c007000200140228003011a005c035805f018a038c00584392c01002e11881a500863edc7d785851f0d0016000806b000a) (ReplayFast.packedGroup 0 0x2f000e000429980030872)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41615 : (runProg 6 (evenMask 217) (s41615,get4 s41615 0) p41615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s41615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3997,(R Z7591 u28 28),(R u1 Z3 1)⟩,⟨(R u84 Z891 84),Z4806,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 (R u98 Z1740 98) 106),Z5385,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨Z2884,Z6772,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z303 7),Z4265,(R (R Z7761 u28 28) u116 116),(R u7 Z303 7)⟩,⟨Z1108,Z4925,Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z5495 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6913 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z515,Z4421,Z515,Z515⟩,⟨(R u121 Z1265 121),(R Z5010 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2264 u42 42),(R Z5603 u102 102),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3528,Z7199,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z733 71),Z4665,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1461,(R Z5263 u102 102),Z1461,Z1461⟩,⟨Z2619,(R (R Z5739 u102 102) u117 117),Z2619,Z2619⟩,⟨Z3757,(R Z7407 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4039,(R (R Z7628 u108 108) u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z945 84),Z4826,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1799,(R Z5412 u117 117),Z1799,Z1799⟩,⟨(R Z2927 u116 116),(R Z6804 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4295,(R (R Z7792 u108 108) u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z4946,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,(R Z5518 u93 93),Z2055,Z2055⟩,⟨Z3337,Z6959,Z3337,Z3337⟩⟩,⟨⟨Z551,(R Z4455 u117 117),Z551,Z551⟩,⟨(R Z1336 u122 122),(R Z5047 u117 117),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2423 u45 45),(R Z5639 u117 117),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3572,(R Z7234 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z774,(R Z4716 u117 117),Z774,Z774⟩,⟨Z1559,Z5301,Z1559,Z1559⟩,⟨(R Z2660 u116 116),Z5804,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3803,(R Z7444 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4094,(R Z7669 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),Z4847,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1835,Z5437,Z1835,Z1835⟩,⟨(R u57 Z3020 57),(R Z6835 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4322,(R Z7845 u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z4966 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2190,(R (R Z5540 u93 93) u102 102),Z2190,Z2190⟩,⟨Z3386,Z6987,Z3386,Z3386⟩⟩,⟨⟨Z599,Z4502,Z599,Z599⟩,⟨Z1375,Z5209,Z1375,Z1375⟩,⟨(R u46 Z2467 46),Z5673,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3619,(R Z7263 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z799,Z4748,Z799,Z799⟩,⟨Z1614,(R Z5333 u93 93),Z1614,Z1614⟩,⟨(R Z2691 u20 20),Z5850,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3841,(R Z7481 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4210 u102 102),(R Z7729 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),(R Z4885 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u46 Z1926 46),(R Z5459 u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3071,Z6866,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R Z4371 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1217,(R Z4987 u117 117),Z1217,Z1217⟩,⟨(R (R Z2236 u105 105) u108 108),(R Z5578 u93 93),(R (R Z2236 u105 105) u108 108),(R (R Z2236 u105 105) u108 108)⟩,⟨Z3471,Z7021,Z3471,Z3471⟩⟩,⟨⟨Z686,Z4602,Z686,Z686⟩,⟨(R u84 Z1425 84),(R Z5233 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2541 121),Z5699,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,(R Z7322 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),(R Z4785 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1651,Z5354,Z1651,Z1651⟩,⟨(R u63 Z2833 63),Z6725,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3884,(R Z7520 u116 116),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4004,(R (R Z7595 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),Z4810,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u102 102),Z5397,(R (R u98 (R Z1761 u66 66) 98) u102 102),(R (R u98 (R Z1761 u66 66) 98) u102 102)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6780,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4270 u102 102),(R (R Z7765 u28 28) u108 108),(R u7 Z316 7)⟩,⟨Z1115,Z4931,Z1115,Z1115⟩,⟨(R u71 Z2018 71),Z5500,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3301 126),Z6923,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z523,(R Z4427 u102 102),Z523,Z523⟩,⟨(R u121 Z1277 121),(R Z5025 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z5618,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3545,Z7204,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),Z4674,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5278,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2629,(R Z5744 u102 102),Z2629,Z2629⟩,⟨Z3778,(R Z7419 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4055,(R Z7633 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z952 84),Z4832,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1813,(R (R Z5420 u93 93) u102 102),Z1813,Z1813⟩,⟨(R u57 Z2939 57),Z6811,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4300 u117 117),(R Z7819 u108 108),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z4950,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,(R Z5525 u93 93),Z2064,Z2064⟩,⟨Z3352,Z6968,Z3352,Z3352⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4463,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1358,(R Z5052 u117 117),Z1358,Z1358⟩,⟨Z2432,Z5644,Z2432,Z2432⟩,⟨Z3579,(R Z7246 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z780,Z4734,Z780,Z780⟩,⟨(R u63 Z1569 63),(R Z5308 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2664 u116 116),(R Z5811 u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3809,(R Z7450 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z163,Z4102,(R Z7690 u28 28),Z163⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4854 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1839 u34 34),Z5441,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6843 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4342,(R (R Z7851 u108 108) u116 116),(R u71 Z365 71)⟩,⟨Z1196,(R Z4972 u93 93),Z1196,Z1196⟩,⟨Z2196,(R Z5556 u93 93),Z2196,Z2196⟩,⟨Z3424,(R Z6995 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u109 Z632 109),(R Z4530 u102 102),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1385,Z5216,Z1385,Z1385⟩,⟨Z2500,Z5677,Z2500,Z2500⟩,⟨Z3645,(R Z7276 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z803,(R Z4770 u93 93),Z803,Z803⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5337 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5857 u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3860,(R Z7485 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4226,(R Z7738 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z4890 u117 117),Z1076,Z1076⟩,⟨(R (R Z1947 u34 34) u54 54),Z5474,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6874 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u74 Z472 74),(R Z4386 u93 93),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1222,Z4993,Z1222,Z1222⟩,⟨(R Z2241 u105 105),(R Z5584 u93 93),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3489,(R Z7033 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z702 u110 110),Z4611,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1429 84),Z5241,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2556 u117 117),Z5705,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3719,(R Z7343 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z847 65),Z4790,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1655,(R Z5359 u117 117),Z1655,Z1655⟩,⟨(R u63 Z2842 63),Z6750,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3947,(R Z7535 u108 108),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4023,Z7602,(R u1 Z14 1)⟩,⟨(R Z915 u66 66),(R (R Z4815 u93 93) u102 102),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1787,Z5401,Z1787,Z1787⟩,⟨Z2907,Z6786,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z320 71),Z4285,(R Z7778 u108 108),(R u71 Z320 71)⟩,⟨Z1123,Z4935,Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z5506,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3305 126),Z6932,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z535,Z4436,Z535,Z535⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5037,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5622,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3550,(R Z7217 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),Z4686,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1544 126),Z5283,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2637,(R Z5750 u102 102),Z2637,Z2637⟩,⟨Z3786,Z7425,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,(R Z7643 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z4836,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1817,(R Z5426 u93 93),Z1817,Z1817⟩,⟨(R u57 Z2947 57),Z6817,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4304,(R Z7827 u108 108),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z4955 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,(R Z5529 u93 93),Z2076,Z2076⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩,⟨⟨(R u74 Z574 74),Z4478,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1364 u28 28),Z5199,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2452 u127 127),Z5650,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3594,(R Z7252 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z787,Z4738,Z787,Z787⟩,⟨Z1585,Z5320,Z1585,Z1585⟩,⟨Z2671,(R Z5839 u117 117),Z2671,Z2671⟩,⟨Z3827,Z7456,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4111,(R (R Z7695 u28 28) u116 116),(R u84 Z184 84)⟩,⟨Z1023,Z4869,Z1023,Z1023⟩,⟨Z1851,Z5448,Z1851,Z1851⟩,⟨(R u57 Z3034 57),(R Z6847 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4350,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R Z4976 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2207,(R (R Z5568 u93 93) u117 117),Z2207,Z2207⟩,⟨Z3430,Z7002,Z3430,Z3430⟩⟩,⟨⟨(R u46 Z656 46),(R Z4542 u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1390,Z5220,Z1390,Z1390⟩,⟨(R Z2504 u110 110),(R Z5689 u117 117),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3653,(R Z7287 u108 108),Z3653,Z3653⟩⟩,⟨⟨Z807,Z4775,Z807,Z807⟩,⟨Z1638,Z5343,Z1638,Z1638⟩,⟨(R u126 Z2813 126),(R Z5864 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3864,(R Z7502 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z268,Z4245,(R (R Z7750 u28 28) u108 108),Z268⟩,⟨Z1088,Z4895,Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z5478,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z6879 u108 108) u116 116),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4400 u93 93),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u84 Z1227 84),(R Z4998 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2250,Z5592,Z2250,Z2250⟩,⟨Z3501,(R Z7184 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),Z4650,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1433,Z5251,Z1433,Z1433⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z5722 u102 102),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3729,(R (R Z7360 u28 28) u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z854 65),(R Z4795 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R Z5366 u102 102),Z1659,Z1659⟩,⟨Z2858,(R Z6754 u28 28),Z2858,Z2858⟩,⟨Z3986,(R Z7557 u108 108),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,Z7615,(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R Z4821 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1793,Z5406,Z1793,Z1793⟩,⟨Z2920,Z6792,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z325 71),Z4290,(R Z7783 u108 108),(R u71 Z325 71)⟩,⟨Z1127,Z4940,Z1127,Z1127⟩,⟨Z2042,(R Z5514 u93 93),Z2042,Z2042⟩,⟨Z3320,Z6950,Z3320,Z3320⟩⟩,⟨⟨Z543,Z4446,Z543,Z543⟩,⟨(R u74 Z1322 74),Z5042,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2401,(R Z5634 u117 117),Z2401,Z2401⟩,⟨Z3566,Z7224,Z3566,Z3566⟩⟩,⟨⟨Z768,Z4702,Z768,Z768⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨Z2656,Z5799,Z2656,Z2656⟩,⟨Z3793,Z7439,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,(R Z7651 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),Z4843,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,Z5431,Z1825,Z1825⟩,⟨(R u121 Z2962 121),(R Z6825 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4314 u93 93),Z7831,(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z4961,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u102 102),(R (R Z5536 u93 93) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3380,(R Z6982 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u74 Z583 74),Z4488,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1370,(R Z5204 u117 117),Z1370,Z1370⟩,⟨(R u46 Z2458 46),(R Z5658 u102 102),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3614,(R Z7256 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z794,Z4744,Z794,Z794⟩,⟨(R (R Z1603 u93 93) u127 127),Z5324,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2678,Z5844,Z2678,Z2678⟩,⟨Z3832,(R Z7470 u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4195,(R Z7714 u108 108),(R Z189 u66 66)⟩,⟨Z1044,Z4873,Z1044,Z1044⟩,⟨Z1874,Z5452,Z1874,Z1874⟩,⟨(R u121 Z3058 121),(R Z6854 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4361,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,Z4982,Z1210,Z1210⟩,⟨Z2214,(R (R Z5573 u93 93) u117 117),Z2214,Z2214⟩,⟨Z3443,Z7008,Z3443,Z3443⟩⟩,⟨⟨Z680,Z4594,Z680,Z680⟩,⟨Z1421,(R Z5228 u93 93),Z1421,Z1421⟩,⟨(R u57 Z2512 57),(R Z5694 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3671,(R Z7292 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z811,(R Z4780 u117 117),Z811,Z811⟩,⟨Z1644,(R Z5348 u117 117),Z1644,Z1644⟩,⟨Z2826,Z6717,Z2826,Z2826⟩,⟨Z3880,(R Z7512 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4254,(R Z7754 u28 28),(R Z294 u66 66)⟩,⟨Z1103,Z4901,Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5490 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3203 126),Z6903,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z493,(R Z4413 u93 93),Z493,Z493⟩,⟨(R u57 Z1239 57),(R Z5006 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2260,Z5596,Z2260,Z2260⟩,⟨Z3517,(R Z7192 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),Z4655,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1438 84),Z5256,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u98 Z2596 98),(R (R Z5734 u102 102) u117 117),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3752,(R Z7381 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z869,Z4800,Z869,Z869⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5370 u102 102),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6760 u108 108),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z3993 u93 93),(R Z7578 u28 28),(R Z3993 u93 93),(R Z3993 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R Z7592 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),Z4807,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u98 Z1741 98),(R Z5386 u117 117),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2885,(R Z6775 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z308 7),Z4266,(R Z7762 u28 28),(R u7 Z308 7)⟩,⟨Z1109,(R Z4926 u102 102),Z1109,Z1109⟩,⟨(R u71 Z2012 71),Z5496,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6916,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z518,Z4422,Z518,Z518⟩,⟨(R u121 Z1270 121),Z5022,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2266 u42 42),(R (R Z5604 u102 102) u117 117),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3530,(R Z7200 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z736 71),Z4666,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5264 u102 102) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2620,(R Z5740 u102 102),Z2620,Z2620⟩,⟨Z3763,(R Z7409 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4042,(R Z7629 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z947 84),(R Z4827 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1802,(R Z5413 u117 117),Z1802,Z1802⟩,⟨Z2928,Z6806,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z330 71),(R Z4297 u117 117),(R Z7793 u108 108),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z4947,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2056,(R Z5519 u93 93),Z2056,Z2056⟩,⟨Z3339,(R Z6961 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z553,Z4458,Z553,Z553⟩,⟨Z1341,Z5048,Z1341,Z1341⟩,⟨(R u109 Z2428 109),Z5640,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3574,(R Z7236 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z775,Z4721,Z775,Z775⟩,⟨(R u63 Z1560 63),(R Z5303 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2661 u116 116),(R Z5807 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3805,(R Z7446 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4095,(R Z7671 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4850 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1836,Z5438,Z1836,Z1836⟩,⟨(R u57 Z3021 57),(R Z6837 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4324,(R Z7846 u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z4967 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2191,(R Z5552 u93 93),Z2191,Z2191⟩,⟨Z3388,(R Z6988 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z620,Z4506,Z620,Z620⟩,⟨Z1379,Z5210,Z1379,Z1379⟩,⟨Z2472,Z5674,Z2472,Z2472⟩,⟨Z3620,Z7264,Z3620,Z3620⟩⟩,⟨⟨Z800,Z4749,Z800,Z800⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5334 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z5853 u117 117),Z2735,Z2735⟩,⟨Z3854,Z7482,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4211 u102 102),(R Z7734 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4886,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1928,(R (R Z5460 u102 102) u117 117),Z1928,Z1928⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6867 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4374 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),Z4988,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2237 u105 105) u108 108),(R Z5579 u93 93),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,⟨Z3472,(R Z7023 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u74 Z689 74),Z4604,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1426,Z5235,Z1426,Z1426⟩,⟨(R u121 Z2542 121),Z5700,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R Z7333 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),Z4786,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1652,Z5356,Z1652,Z1652⟩,⟨(R u63 Z2834 63),(R Z6727 u108 108),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3885,(R Z7522 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4006 u102 102),(R Z7596 u28 28),(R u1 Z10 1)⟩,⟨(R u84 Z903 84),Z4811,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1765,Z5398,Z1765,Z1765⟩,⟨(R (R Z2900 u54 54) u64 64),Z6782,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4271 u102 102),(R (R Z7766 u28 28) u116 116),(R u7 Z317 7)⟩,⟨Z1116,Z4932,Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z5501,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),Z6926,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z525,Z4433,Z525,Z525⟩,⟨(R Z1282 u93 93),Z5026,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z5619,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3546,Z7208,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),(R Z4679 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1539 126),Z5279,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2632,(R Z5745 u102 102),Z2632,Z2632⟩,⟨Z3780,Z7420,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4056,Z7636,(R (R u65 Z34 65) u66 66)⟩,⟨Z958,Z4833,Z958,Z958⟩,⟨Z1814,(R Z5422 u93 93),Z1814,Z1814⟩,⟨(R u57 Z2941 57),(R Z6814 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4301,(R Z7823 u108 108),Z334⟩,⟨(R u7 Z1145 7),(R Z4952 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2073,(R Z5526 u93 93),Z2073,Z2073⟩,⟨Z3353,(R Z6972 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z571 u28 28),Z4464,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1361,Z5054,Z1361,Z1361⟩,⟨Z2434,Z5645,Z2434,Z2434⟩,⟨Z3589,(R Z7248 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z782,Z4735,Z782,Z782⟩,⟨(R u63 Z1571 63),Z5310,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2667,(R Z5812 u117 117),Z2667,Z2667⟩,⟨Z3823,(R (R Z7451 u28 28) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4103,(R Z7692 u28 28),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4855 u102 102) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1841 u34 34),(R Z5443 u102 102),(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6844 u28 28) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4343,(R Z7852 u116 116),(R u71 Z366 71)⟩,⟨Z1197,(R Z4973 u93 93),Z1197,Z1197⟩,⟨Z2198,(R Z5557 u93 93),Z2198,Z2198⟩,⟨Z3425,(R (R Z6997 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u93 93),(R Z4534 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1386,Z5217,Z1386,Z1386⟩,⟨(R (R Z2501 u108 108) u110 110),Z5678,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3647,Z7277,Z3647,Z3647⟩⟩,⟨⟨Z804,Z4771,Z804,Z804⟩,⟨Z1633,(R Z5338 u93 93),Z1633,Z1633⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5858 u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3861,(R Z7486 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4227,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z4891,Z1077,Z1077⟩,⟨Z1977,Z5475,Z1977,Z1977⟩,⟨Z3104,(R Z6876 u116 116),Z3104,Z3104⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z4387 u93 93),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨Z1223,Z4995,Z1223,Z1223⟩,⟨Z2247,(R Z5587 u102 102),Z2247,Z2247⟩,⟨Z3491,Z7035,Z3491,Z3491⟩⟩,⟨⟨Z705,Z4613,Z705,Z705⟩,⟨Z1430,Z5245,Z1430,Z1430⟩,⟨Z2560,(R Z5718 u102 102),Z2560,Z2560⟩,⟨Z3722,(R Z7353 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z849 65),Z4792,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1656,Z5360,Z1656,Z1656⟩,⟨(R u63 Z2843 63),Z6751,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3974,(R Z7537 u116 116),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4024,(R Z7603 u116 116),(R u1 Z15 1)⟩,⟨Z917,(R Z4817 u93 93),Z917,Z917⟩,⟨Z1788,Z5403,Z1788,Z1788⟩,⟨Z2912,(R Z6789 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z321 71),Z4286,Z7779,(R u71 Z321 71)⟩,⟨Z1124,Z4937,Z1124,Z1124⟩,⟨Z2030,(R Z5509 u93 93),Z2030,Z2030⟩,⟨(R u126 Z3306 126),Z6935,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z538,Z4441,Z538,Z538⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5038 u117 117),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5623,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3551,Z7218,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z751 71),Z4687,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1545 126),Z5292,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2651,Z5796,Z2651,Z2651⟩,⟨Z3787,(R Z7432 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z88,(R Z4067 u93 93),(R Z7647 u28 28),Z88⟩,⟨(R u84 Z998 84),(R Z4838 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1818,(R (R Z5427 u93 93) u117 117),Z1818,Z1818⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6818,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4306,(R (R Z7828 u108 108) u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z4957,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u102 102),(R Z5530 u93 93),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3373,(R Z6978 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u74 Z575 74),Z4479,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R Z1365 u28 28),Z5201,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,(R Z5654 u102 102),Z2454,Z2454⟩,⟨Z3596,(R (R Z7253 u28 28) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z788,Z4739,Z788,Z788⟩,⟨(R Z1600 u93 93),Z5321,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2672,Z5840,Z2672,Z2672⟩,⟨Z3828,(R Z7457 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z185,Z4114,(R Z7696 u28 28),Z185⟩,⟨Z1032,Z4870,Z1032,Z1032⟩,⟨(R u98 Z1857 98),Z5449,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z3046 121),Z6849,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4351,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),(R Z4977 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2210,(R Z5569 u93 93),Z2210,Z2210⟩,⟨Z3433,Z7003,Z3433,Z3433⟩⟩,⟨⟨(R u46 Z667 46),(R Z4543 u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1391,(R Z5222 u93 93),Z1391,Z1391⟩,⟨(R (R Z2506 u108 108) u110 110),Z5690,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3656,(R (R Z7288 u108 108) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z808,Z4777,Z808,Z808⟩,⟨Z1640,Z5345,Z1640,Z1640⟩,⟨(R u126 Z2816 126),Z5866,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3866,Z7505,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z269,Z4246,(R Z7751 u28 28),Z269⟩,⟨(R (R Z1100 u30 30) u54 54),Z4896,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5479,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z6880 u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z4403 u93 93),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1228,Z4999,Z1228,Z1228⟩,⟨Z2251,Z5593,Z2251,Z2251⟩,⟨Z3503,Z7188,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),Z4651,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1434 84),Z5252,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z5723 u102 102),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨Z3732,Z7364,Z3732,Z3732⟩⟩,⟨⟨(R u65 Z856 65),Z4796,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R Z5367 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6755,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3987,(R (R Z7562 u108 108) u116 116),Z3987,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R Z7616 u116 116),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R (R Z4822 u93 93) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1794,(R Z5408 u117 117),Z1794,Z1794⟩,⟨Z2924,Z6794,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z326 71),Z4291,(R Z7787 u108 108),(R u71 Z326 71)⟩,⟨Z1128,(R Z4941 u102 102),Z1128,Z1128⟩,⟨Z2044,(R Z5515 u93 93),Z2044,Z2044⟩,⟨Z3326,Z6952,Z3326,Z3326⟩⟩,⟨⟨Z544,Z4450,Z544,Z544⟩,⟨Z1325,(R Z5043 u117 117),Z1325,Z1325⟩,⟨(R u63 Z2407 63),Z5635,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3568,(R Z7225 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z770,(R Z4709 u117 117),Z770,Z770⟩,⟨Z1554,Z5298,Z1554,Z1554⟩,⟨Z2657,Z5800,Z2657,Z2657⟩,⟨Z3799,(R Z7440 u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4078 u102 102),(R Z7656 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),Z4844,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1826,(R Z5432 u102 102),Z1826,Z1826⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z6827 u116 116),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4315 u93 93),(R Z7832 u116 116),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z4962 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2081,(R (R Z5537 u93 93) u102 102),Z2081,Z2081⟩,⟨Z3382,Z6983,Z3382,Z3382⟩⟩,⟨⟨(R u74 Z584 74),Z4490,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1372,Z5205,Z1372,Z1372⟩,⟨Z2459,(R (R Z5659 u102 102) u117 117),Z2459,Z2459⟩,⟨Z3615,Z7258,Z3615,Z3615⟩⟩,⟨⟨Z796,Z4745,Z796,Z796⟩,⟨(R Z1604 u127 127),Z5325,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2680,Z5845,Z2680,Z2680⟩,⟨Z3833,Z7471,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z194,(R Z4199 u93 93),(R Z7716 u116 116),Z194⟩,⟨Z1046,Z4874,Z1046,Z1046⟩,⟨(R Z1893 u45 45),(R Z5455 u102 102),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z3059 121),Z6855,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4362,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1212,Z4984,Z1212,Z1212⟩,⟨Z2232,(R Z5574 u93 93),Z2232,Z2232⟩,⟨Z3454,(R Z7018 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z681,Z4598,Z681,Z681⟩,⟨(R u84 Z1422 84),(R Z5230 u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2515 57),Z5695,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3674,Z7293,Z3674,Z3674⟩⟩,⟨⟨(R u1 Z814 1),Z4781,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1646,Z5349,Z1646,Z1646⟩,⟨(R u63 Z2827 63),Z6719,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3881,Z7513,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z4255,(R (R Z7755 u28 28) u108 108),(R (R Z295 u66 66) u102 102)⟩,⟨Z1104,Z4922,Z1104,Z1104⟩,⟨(R u7 Z1996 7),Z5491,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),Z6905,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z503,(R Z4414 u93 93),Z503,Z503⟩,⟨(R u57 Z1242 57),(R Z5007 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2261,(R Z5599 u102 102),Z2261,Z2261⟩,⟨Z3519,Z7193,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R Z4659 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1439,(R Z5259 u102 102),Z1439,Z1439⟩,⟨(R u98 Z2605 98),(R Z5735 u102 102),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3753,(R (R Z7393 u108 108) u116 116),Z3753,Z3753⟩⟩,⟨⟨Z882,Z4801,Z882,Z882⟩,⟨(R u65 Z1698 65),(R Z5371 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2876 u127 127),Z6761,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z3994 u93 93),(R Z7584 u108 108),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3999,(R (R Z7593 u28 28) u108 108),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),Z4808,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u98 Z1746 98) 106),Z5387,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨Z2888,(R Z6777 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z309 7),Z4267,(R (R Z7763 u28 28) u108 108),(R u7 Z309 7)⟩,⟨Z1112,Z4928,Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z5497,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6919,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,Z4424,Z519,Z519⟩,⟨(R u121 Z1271 121),Z5023,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2268 u42 42),(R Z5605 u102 102),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3531,Z7201,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z739 71),Z4667,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5265 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2623,(R Z5741 u102 102),Z2623,Z2623⟩,⟨Z3775,(R Z7413 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4044,(R Z7630 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),Z4829,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1805,Z5415,Z1805,Z1805⟩,⟨(R Z2929 u116 116),Z6807,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4298 u117 117),(R Z7794 u116 116),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z4948 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R (R Z5521 u93 93) u102 102),Z2061,Z2061⟩,⟨Z3341,Z6962,Z3341,Z3341⟩⟩,⟨⟨Z555,Z4459,Z555,Z555⟩,⟨Z1352,Z5049,Z1352,Z1352⟩,⟨(R u109 Z2429 109),Z5641,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3575,Z7241,Z3575,Z3575⟩⟩,⟨⟨Z777,Z4722,Z777,Z777⟩,⟨(R u63 Z1566 63),Z5304,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2662 u116 116),Z5808,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3806,(R Z7448 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,Z4096,(R Z7676 u116 116),Z141⟩,⟨(R u84 Z1017 84),(R Z4852 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1837,(R Z5439 u117 117),Z1837,Z1837⟩,⟨(R u57 Z3022 57),(R Z6839 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4326 u102 102),(R Z7848 u116 116),(R u71 Z363 71)⟩,⟨Z1182,(R (R Z4968 u93 93) u102 102),Z1182,Z1182⟩,⟨Z2193,(R Z5553 u93 93),Z2193,Z2193⟩,⟨Z3390,(R Z6990 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z621 u45 45),Z4508,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1381,(R Z5211 u102 102),Z1381,Z1381⟩,⟨Z2488,Z5675,Z2488,Z2488⟩,⟨Z3642,(R Z7274 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z801,Z4768,Z801,Z801⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5335 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5854,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3858,(R Z7483 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4212 u102 102),(R Z7736 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4887,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u46 Z1933 46),(R Z5461 u102 102),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6868,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4375 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z4989,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2238 u105 105) u108 108),(R (R Z5581 u93 93) u117 117),(R (R Z2238 u105 105) u108 108),(R (R Z2238 u105 105) u108 108)⟩,⟨Z3473,(R Z7027 u108 108),Z3473,Z3473⟩⟩,⟨⟨(R u74 Z690 74),(R Z4607 u117 117),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1427,(R Z5236 u102 102),Z1427,Z1427⟩,⟨(R u121 Z2547 121),(R Z5702 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,Z7334,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z843 65),Z4787,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1653,Z5357,Z1653,Z1653⟩,⟨(R u63 Z2836 63),(R Z6729 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3886,(R (R Z7527 u28 28) u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4014,Z7598,(R u1 Z12 1)⟩,⟨(R u84 Z905 84),(R Z4813 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1770,(R Z5399 u117 117),Z1770,Z1770⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6783 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4278,(R Z7767 u28 28),(R u71 Z318 71)⟩,⟨Z1119,(R Z4933 u117 117),Z1119,Z1119⟩,⟨(R u71 Z2021 71),(R Z5503 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3303 126),(R Z6930 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z529,Z4434,Z529,Z529⟩,⟨Z1288,Z5027,Z1288,Z1288⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5620,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3547,(R Z7211 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),Z4682,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1541 126),Z5280,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2634,(R (R Z5747 u102 102) u117 117),Z2634,Z2634⟩,⟨Z3783,(R Z7421 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4058,(R Z7639 u108 108),(R u1 Z36 1)⟩,⟨Z961,(R Z4834 u117 117),Z961,Z961⟩,⟨Z1815,(R Z5424 u93 93),Z1815,Z1815⟩,⟨(R u57 Z2945 57),Z6815,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4302,(R Z7825 u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z4953,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R Z5527 u93 93),Z2074,Z2074⟩,⟨Z3355,Z6973,Z3355,Z3355⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4470 u102 102),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R Z1362 u28 28),Z5196,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u109 Z2438 109),(R Z5647 u117 117),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3591,(R Z7250 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z783,Z4736,Z783,Z783⟩,⟨Z1574,Z5315,Z1574,Z1574⟩,⟨Z2668,Z5814,Z2668,Z2668⟩,⟨Z3824,(R Z7452 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4107 u117 117),(R (R Z7693 u28 28) u108 108),(R Z165 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4856 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u98 Z1845 98),Z5445,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z3032 57),(R Z6845 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4346,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1198,(R Z4974 u93 93),Z1198,Z1198⟩,⟨Z2202,(R Z5566 u93 93),Z2202,Z2202⟩,⟨Z3427,(R (R Z6999 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z652,(R Z4535 u102 102),Z652,Z652⟩,⟨Z1388,(R Z5218 u117 117),Z1388,Z1388⟩,⟨(R (R Z2502 u108 108) u110 110),Z5687,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3649,Z7284,Z3649,Z3649⟩⟩,⟨⟨Z805,Z4772,Z805,Z805⟩,⟨Z1634,Z5340,Z1634,Z1634⟩,⟨(R Z2745 u61 61),Z5860,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3862,(R Z7488 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z247,Z4229,(R Z7740 u28 28),Z247⟩,⟨Z1079,Z4892,Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5476,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6877,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z4396 u93 93),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u84 Z1225 84),Z4996,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2248,Z5589,Z2248,Z2248⟩,⟨Z3498,(R Z7036 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z707 7),Z4614,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1431 84),(R Z5247 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z5719 u102 102),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3725,(R Z7356 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z851 65),Z4793,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1657,Z5361,Z1657,Z1657⟩,⟨Z2848,Z6752,Z2848,Z2848⟩,⟨Z3983,(R Z7548 u108 108),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4025,Z7604,(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R Z4819 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1790,(R Z5404 u117 117),Z1790,Z1790⟩,⟨Z2913,Z6790,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z322 71),Z4287,(R Z7780 u116 116),(R u71 Z322 71)⟩,⟨Z1125,(R Z4938 u93 93),Z1125,Z1125⟩,⟨Z2038,(R (R Z5510 u93 93) u102 102),Z2038,Z2038⟩,⟨(R Z3315 u127 127),Z6940,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z540,Z4442,Z540,Z540⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5039,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5632,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3563,Z7220,Z3563,Z3563⟩⟩,⟨⟨Z758,Z4688,Z758,Z758⟩,⟨(R u126 Z1546 126),Z5293,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2652,Z5797,Z2652,Z2652⟩,⟨Z3789,(R Z7434 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4070,(R (R Z7648 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z4840,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1823,(R Z5428 u93 93),Z1823,Z1823⟩,⟨(R u121 Z2955 121),(R Z6819 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4307,(R Z7829 u108 108),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z4959,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u102 102),(R (R Z5533 u93 93) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3375,Z6979,Z3375,Z3375⟩⟩,⟨⟨Z577,Z4485,Z577,Z577⟩,⟨(R Z1366 u28 28),Z5202,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2455 46),(R Z5656 u102 102),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3610,(R Z7254 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z790,(R Z4740 u102 102),Z790,Z790⟩,⟨(R (R Z1601 u93 93) u127 127),Z5322,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2674,Z5841,Z2674,Z2674⟩,⟨Z3829,Z7458,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4115,(R Z7701 u108 108),(R u84 Z186 84)⟩,⟨Z1038,Z4871,Z1038,Z1038⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5450 u117 117),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z3047 121),(R Z6852 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z386,Z4358,Z386,Z386⟩,⟨(R Z1207 u20 20),Z4979,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2212,(R Z5570 u93 93),Z2212,Z2212⟩,⟨Z3437,(R Z7005 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4546 u102 102),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1392,(R Z5223 u93 93),Z1392,Z1392⟩,⟨Z2507,Z5691,Z2507,Z2507⟩,⟨Z3658,(R Z7289 u108 108),Z3658,Z3658⟩⟩,⟨⟨Z809,Z4778,Z809,Z809⟩,⟨Z1641,Z5346,Z1641,Z1641⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5869 u117 117),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3868,(R Z7508 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z270,Z4247,(R (R Z7752 u28 28) u116 116),Z270⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4898 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5488,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6881 u116 116),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R (R Z4407 u93 93) u117 117),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨Z1232,Z5000,Z1232,Z1232⟩,⟨Z2252,(R Z5594 u117 117),Z2252,Z2252⟩,⟨Z3505,Z7189,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),Z4653,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1435 84),Z5253,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u98 Z2592 98),(R Z5732 u102 102),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3742,(R Z7366 u108 108),Z3742,Z3742⟩⟩,⟨⟨Z859,Z4797,Z859,Z859⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5368 u102 102),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6757,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3990,(R Z7568 u28 28),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R Z7623 u108 108),(R u65 Z27 65)⟩,⟨Z943,(R Z4823 u93 93),Z943,Z943⟩,⟨Z1796,Z5409,Z1796,Z1796⟩,⟨(R Z2925 u116 116),Z6795,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4292,Z7788,(R u71 Z327 71)⟩,⟨Z1129,Z4943,Z1129,Z1129⟩,⟨Z2047,(R Z5516 u93 93),Z2047,Z2047⟩,⟨Z3333,(R Z6955 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z545,Z4451,Z545,Z545⟩,⟨(R u74 Z1326 74),Z5044,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u63 Z2418 63),Z5636,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3569,Z7227,Z3569,Z3569⟩⟩,⟨⟨Z771,(R Z4711 u117 117),Z771,Z771⟩,⟨(R u63 Z1557 63),(R Z5299 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2658,Z5802,Z2658,Z2658⟩,⟨Z3800,(R Z7442 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4079 u102 102),(R Z7658 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4845 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1827,Z5434,Z1827,Z1827⟩,⟨Z3018,Z6830,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),Z4318,(R Z7839 u108 108),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z4963,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u102 102),(R (R (R Z5538 u93 93) u102 102) u117 117),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3384,Z6985,Z3384,Z3384⟩⟩,⟨⟨(R u74 Z586 74),Z4494,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1373,Z5206,Z1373,Z1373⟩,⟨Z2461,(R Z5660 u102 102),Z2461,Z2461⟩,⟨Z3616,(R Z7261 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z797,Z4746,Z797,Z797⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5328 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2683,(R Z5847 u117 117),Z2683,Z2683⟩,⟨Z3835,(R Z7472 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4205,(R Z7723 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1050,Z4883,Z1050,Z1050⟩,⟨(R u109 Z1908 109),(R Z5457 u102 102),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u121 Z3060 121),Z6864,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4363,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1213 84),Z4985,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2233,(R Z5575 u93 93),Z2233,Z2233⟩,⟨Z3469,Z7019,Z3469,Z3469⟩⟩,⟨⟨(R u74 Z683 74),Z4599,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1423,(R (R Z5231 u93 93) u117 117),Z1423,Z1423⟩,⟨(R u57 Z2518 57),Z5696,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3677,Z7296,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z817 1),Z4782,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,Z5350,Z1649,Z1649⟩,⟨(R u63 Z2830 63),Z6720,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3882,Z7515,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),(R Z4259 u93 93),(R (R Z7759 u28 28) u108 108),(R (R Z296 u66 66) u102 102)⟩,⟨Z1106,(R Z4923 u93 93),Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z5492,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z6906,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z512,(R Z4415 u93 93),Z512,Z512⟩,⟨(R u57 Z1248 57),(R (R Z5008 u102 102) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2262,(R Z5601 u102 102),Z2262,Z2262⟩,⟨Z3524,Z7195,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),Z4662,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1440 84),(R Z5261 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5736 u102 102),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3754,Z7400,Z3754,Z3754⟩⟩,⟨⟨(R Z885 u20 20),(R Z4802 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1701 65),Z5383,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6762 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z3995 u93 93),(R Z7588 u28 28),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R Z7594 u28 28),(R u1 Z6 1)⟩,⟨Z897,(R Z4809 u117 117),Z897,Z897⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5388,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2897,Z6779,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z314 7),(R Z4269 u102 102),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u7 Z314 7)⟩,⟨Z1114,Z4930,Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R Z5499 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6920,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z522,(R Z4426 u102 102),Z522,Z522⟩,⟨(R u121 Z1276 121),Z5024,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2336 109),(R Z5606 u102 102),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3534,Z7203,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z740 71),Z4668,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5266 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2626,(R (R Z5743 u102 102) u117 117),Z2626,Z2626⟩,⟨Z3776,Z7414,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4054,Z7631,(R u65 Z32 65)⟩,⟨(R u84 Z950 84),Z4831,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1808,(R Z5419 u93 93),Z1808,Z1808⟩,⟨(R Z2930 u116 116),(R Z6808 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4299 u117 117),(R Z7796 u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z4949,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2062,(R Z5523 u93 93),Z2062,Z2062⟩,⟨Z3351,(R Z6967 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z564,Z4462,Z564,Z564⟩,⟨Z1355,(R Z5051 u117 117),Z1355,Z1355⟩,⟨(R u109 Z2431 109),(R Z5643 u117 117),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3577,(R Z7244 u108 108),Z3577,Z3577⟩⟩,⟨⟨Z779,Z4723,Z779,Z779⟩,⟨(R u63 Z1568 63),Z5305,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2663 u116 116),Z5809,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3808,(R (R Z7449 u28 28) u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4099,(R Z7688 u28 28),(R Z162 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4853 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1838,Z5440,Z1838,Z1838⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6841 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4334,(R (R Z7849 u108 108) u116 116),(R u71 Z364 71)⟩,⟨Z1191,(R Z4970 u93 93),Z1191,Z1191⟩,⟨Z2194,(R Z5554 u93 93),Z2194,Z2194⟩,⟨Z3422,(R Z6992 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u109 Z629 109),(R Z4518 u102 102),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1384,Z5215,Z1384,Z1384⟩,⟨Z2489,(R Z5676 u117 117),Z2489,Z2489⟩,⟨Z3644,Z7275,Z3644,Z3644⟩⟩,⟨⟨Z802,Z4769,Z802,Z802⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5336 u93 93) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5855,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3859,(R (R Z7484 u108 108) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4218,(R (R Z7737 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4889,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u46 Z1939 46),(R Z5462 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6870 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z4379 u93 93) u102 102),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u84 Z1221 84),(R Z4991 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2239 u105 105) u108 108),(R (R Z5582 u93 93) u117 117),(R (R Z2239 u105 105) u108 108),(R (R Z2239 u105 105) u108 108)⟩,⟨Z3475,(R (R Z7032 u108 108) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u74 Z695 74),Z4610,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u84 Z1428 84),Z5238,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2548 121),(R Z5703 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,Z7337,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z845 65),(R Z4788 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1654,Z5358,Z1654,Z1654⟩,⟨(R u63 Z2840 63),Z6748,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3939,(R (R Z7529 u28 28) u116 116),Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4022,(R Z7601 u108 108),(R u1 Z13 1)⟩,⟨Z908,(R Z4814 u93 93),Z908,Z908⟩,⟨Z1773,Z5400,Z1773,Z1773⟩,⟨(R (R Z2904 u54 54) u64 64),Z6784,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4279,(R (R Z7768 u28 28) u116 116),(R u71 Z319 71)⟩,⟨Z1121,Z4934,Z1121,Z1121⟩,⟨(R u71 Z2022 71),(R Z5504 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3304 126),Z6931,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z531,Z4435,Z531,Z531⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5036,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z5621 u117 117),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3548,(R Z7213 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),Z4683,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1542 126),Z5282,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2635,(R (R Z5748 u102 102) u117 117),Z2635,Z2635⟩,⟨Z3784,Z7423,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4059,(R Z7641 u116 116),(R u1 Z38 1)⟩,⟨Z969,Z4835,Z969,Z969⟩,⟨Z1816,(R Z5425 u93 93),Z1816,Z1816⟩,⟨(R u57 Z2946 57),(R Z6816 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4303,Z7826,(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z4954,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2075,(R (R Z5528 u93 93) u117 117),Z2075,Z2075⟩,⟨Z3357,Z6975,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z573 74),Z4477,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R Z1363 u28 28),(R Z5197 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u109 Z2440 109),(R Z5648 u117 117),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3593,(R Z7251 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z784,(R Z4737 u93 93),Z784,Z784⟩,⟨Z1584,(R Z5316 u102 102),Z1584,Z1584⟩,⟨Z2669,Z5838,Z2669,Z2669⟩,⟨Z3826,Z7454,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4110,(R Z7694 u28 28),(R Z166 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4857 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u98 Z1848 98),Z5447,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z3033 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4347,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,(R (R Z4975 u93 93) u117 117),Z1202,Z1202⟩,⟨Z2204,(R Z5567 u93 93),Z2204,Z2204⟩,⟨Z3428,(R Z7000 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z654,(R (R Z4539 u102 102) u117 117),Z654,Z654⟩,⟨Z1389,Z5219,Z1389,Z1389⟩,⟨(R (R Z2503 u108 108) u110 110),Z5688,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3651,Z7286,Z3651,Z3651⟩⟩,⟨⟨Z806,(R Z4773 u102 102),Z806,Z806⟩,⟨Z1637,(R Z5341 u102 102),Z1637,Z1637⟩,⟨(R u126 Z2809 126),(R Z5863 u117 117),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3863,(R Z7491 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z267,Z4234,(R Z7749 u28 28),Z267⟩,⟨Z1082,(R Z4894 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5477 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6878 u108 108),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u74 Z478 74),(R Z4399 u93 93),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u84 Z1226 84),Z4997,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2249,Z5591,Z2249,Z2249⟩,⟨Z3500,Z7176,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),Z4649,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1432,Z5249,Z1432,Z1432⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5720 u102 102),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3727,(R (R Z7358 u28 28) u108 108),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z853 65),Z4794,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1658,(R Z5364 u102 102),Z1658,Z1658⟩,⟨Z2857,Z6753,Z2857,Z2857⟩,⟨Z3985,(R Z7550 u116 116),Z3985,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4026,(R Z7614 u108 108),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R Z4820 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,Z5405,Z1791,Z1791⟩,⟨Z2914,(R Z6791 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z324 71),Z4288,Z7781,(R u71 Z324 71)⟩,⟨Z1126,Z4939,Z1126,Z1126⟩,⟨Z2041,(R Z5512 u93 93),Z2041,Z2041⟩,⟨Z3318,(R Z6949 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z541,Z4443,Z541,Z541⟩,⟨(R u74 Z1317 74),Z5040,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),Z5633,(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,⟨Z3564,(R Z7223 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z764,Z4698,Z764,Z764⟩,⟨(R Z1547 u93 93),Z5295,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2655,(R Z5798 u117 117),Z2655,Z2655⟩,⟨Z3792,Z7435,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4071,(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),Z4842,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1824,(R Z5429 u93 93),Z1824,Z1824⟩,⟨(R u121 Z2957 121),Z6822,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4308,(R Z7830 u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z4960,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u102 102),(R (R Z5535 u93 93) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3376,(R Z6980 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z578,Z4486,Z578,Z578⟩,⟨Z1368,Z5203,Z1368,Z1368⟩,⟨(R u46 Z2456 46),(R Z5657 u102 102),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3613,(R (R Z7255 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z791,Z4742,Z791,Z791⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5323 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2677,(R Z5843 u117 117),Z2677,Z2677⟩,⟨Z3830,(R Z7459 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4191,(R Z7703 u116 116),(R u84 Z187 84)⟩,⟨Z1041,(R Z4872 u117 117),Z1041,Z1041⟩,⟨Z1871,Z5451,Z1871,Z1871⟩,⟨(R u121 Z3048 121),Z6853,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4359,Z387,Z387⟩,⟨(R u84 Z1209 84),(R Z4980 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2213,(R Z5572 u93 93),Z2213,Z2213⟩,⟨Z3441,(R Z7007 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u74 Z679 74),(R Z4547 u102 102),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1393,(R (R Z5224 u93 93) u102 102),Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z5693,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z7290 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z810,Z4779,Z810,Z810⟩,⟨Z1643,Z5347,Z1643,Z1643⟩,⟨Z2825,Z6716,Z2825,Z2825⟩,⟨Z3875,(R Z7510 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z287,Z4248,(R Z7753 u28 28),Z287⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4899 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5489,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3201 126),(R Z6883 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 (R Z487 u66 66) 74),(R Z4411 u93 93),(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨Z1235,(R Z5005 u102 102),Z1235,Z1235⟩,⟨Z2259,Z5595,Z2259,Z2259⟩,⟨Z3506,Z7191,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),Z4654,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1437 84),(R Z5254 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2593,(R Z5733 u102 102),Z2593,Z2593⟩,⟨Z3750,(R Z7379 u108 108),Z3750,Z3750⟩⟩,⟨⟨Z864,(R Z4799 u93 93),Z864,Z864⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5369 u102 102) u117 117),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2874 u117 117),Z6758,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3991,Z7577,Z3991,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4038,(R Z7627 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z944 84),(R Z4824 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1797,Z5410,Z1797,Z1797⟩,⟨(R Z2926 u116 116),(R Z6802 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4294,(R Z7791 u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z4945,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,(R (R Z5517 u93 93) u117 117),Z2052,Z2052⟩,⟨Z3335,(R Z6957 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z546,(R Z4454 u117 117),Z546,Z546⟩,⟨(R u74 Z1328 74),Z5045,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u63 Z2420 63),Z5638,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3570,(R Z7228 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z772,(R Z4715 u117 117),Z772,Z772⟩,⟨Z1558,Z5300,Z1558,Z1558⟩,⟨Z2659,(R Z5803 u117 117),Z2659,Z2659⟩,⟨Z3801,Z7443,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4086,Z7659,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),Z4846,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1828,Z5436,Z1828,Z1828⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6832,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4319,(R (R Z7844 u108 108) u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z4964,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R (R Z5539 u93 93) u102 102),Z2189,Z2189⟩,⟨Z3385,Z6986,Z3385,Z3385⟩⟩,⟨⟨(R Z597 u108 108),(R Z4498 u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1374,(R Z5208 u93 93),Z1374,Z1374⟩,⟨Z2463,(R Z5661 u102 102),Z2463,Z2463⟩,⟨Z3617,Z7262,Z3617,Z3617⟩⟩,⟨⟨Z798,(R Z4747 u117 117),Z798,Z798⟩,⟨Z1606,(R (R Z5329 u93 93) u102 102),Z1606,Z1606⟩,⟨(R Z2689 u20 20),(R Z5848 u117 117),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3837,(R Z7475 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4207,(R (R Z7728 u108 108) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u93 93),Z4884,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5458 u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R Z3069 u127 127),(R Z6865 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4370 u93 93),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1215 84),Z4986,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2234,(R (R Z5577 u93 93) u117 117),Z2234,Z2234⟩,⟨Z3470,(R Z7020 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u74 Z684 74),Z4601,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨Z1424,(R Z5232 u93 93),Z1424,Z1424⟩,⟨(R u121 Z2535 121),(R Z5698 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3689,Z7320,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z819 1),Z4784,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1650,(R Z5352 u102 102),Z1650,Z1650⟩,⟨Z2831,Z6724,Z2831,Z2831⟩,⟨Z3883,(R Z7518 u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4263,(R Z7760 u28 28),(R (R Z298 u66 66) u102 102)⟩,⟨Z1107,Z4924,Z1107,Z1107⟩,⟨(R u71 Z2007 71),Z5494,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z3231 63),(R Z6907 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z514,(R Z4416 u93 93),Z514,Z514⟩,⟨(R u57 Z1253 57),(R Z5009 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2263 u42 42),(R Z5602 u102 102),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3527,(R Z7198 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z725 7),Z4663,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1443,(R Z5262 u102 102),Z1443,Z1443⟩,⟨Z2613,(R Z5738 u102 102),Z2613,Z2613⟩,⟨Z3756,Z7402,Z3756,Z3756⟩⟩,⟨⟨(R Z887 u20 20),Z4804,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),Z5384,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2878,Z6763,Z2878,Z2878⟩,⟨(R Z3996 u93 93),(R Z7590 u28 28),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41615 ok41615)
