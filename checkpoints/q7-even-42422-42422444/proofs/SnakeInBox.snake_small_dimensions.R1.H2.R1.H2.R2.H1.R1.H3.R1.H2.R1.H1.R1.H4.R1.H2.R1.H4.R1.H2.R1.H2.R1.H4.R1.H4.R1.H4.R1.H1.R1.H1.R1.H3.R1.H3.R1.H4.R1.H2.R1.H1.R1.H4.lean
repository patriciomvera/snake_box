import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s34932 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 88521223381137) (lf 7379562404179991855128) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819292335) (lf 8634058111277509328950) (lf 12819292335) (lf 12819292335)) (node (lf 58830516477995) (lf 909804095509004300) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 352267) (lf 94567328596012) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 8412535038512355262492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 1053947873035124800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712130791) (lf 101165807435796) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1116992772206690358) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 981879282807029804) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298487312) (lf 128649974775884) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211535) (lf 720660609754202138) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 1080981567373705302) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091751) (lf 8412580087702768582708) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245099727) (lf 999873890375335944) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359035) (lf 7453277332776530870314) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 109960223064075) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 1026904284635693080) (lf 3422904355) (lf 3422904355)) (node (lf 106115557171361) (lf 109956263641146) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175177901) (lf 7674539165976971395084) (lf 16175177901) (lf 16175177901))) (node (node (lf 774698310208405636) (lf 1116987274916986924) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101166882259080) (lf 8486367050803601473564) (lf 101166882259080) (lf 101166882259080)) (node (lf 1646729) (lf 8486529200181396406336) (lf 1646729) (lf 1646729)) (node (lf 140754200477880) (lf 108858631045140) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 29139004465157) (lf 900825487650652224) (lf 29139004465157) (lf 29139004465157)) (node (lf 11216124835161333678096) (lf 8412616112101741101100) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 65427317907527) (lf 1035945568885276758) (lf 65427317907527) (lf 65427317907527)) (node (lf 3424537) (lf 7674737332057157451802) (lf 3424537) (lf 3424537))) (node (node (lf 88521223397517) (lf 128652189450336) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653868811560468630) (lf 963869282746941492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778806339) (lf 6125039683181291503624) (lf 6778806339) (lf 6778806339)) (node (lf 3211591) (lf 936853188446388286) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 83571944030232) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 1080947480969609240) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630403) (lf 136347495530554) (lf 1630403) (lf 1630403)) (node (lf 1892527) (lf 7305676342096147333132) (lf 1892527) (lf 1892527))) (node (node (lf 1433745) (lf 98965375418420) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 1053928081825824796) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 8412697192288196706376) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105537) (lf 6493992586751244533782) (lf 2105537) (lf 2105537))) (node (node (lf 100615985504407) (lf 963880277192015879) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 981879283209945132) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761481) (lf 1035953265466703968) (lf 1761481) (lf 1761481)) (node (lf 3227941) (lf 7674755349754201849888) (lf 3227941) (lf 3227941))) (node (node (lf 6375596059) (lf 6346382606463792283672) (lf 6375596059) (lf 6375596059)) (node (lf 12953526425) (lf 1026920777309962294) (lf 12953526425) (lf 12953526425)) (node (lf 1603338648727339044) (lf 7305676339897124077576) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342673) (lf 999907975907491910) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 864776899690758172) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 774704904257503260) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 1080989262411497530) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 792716001010696212) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 900819990092513334) (lf 5435957261) (lf 5435957261)) (node (lf 103915460010125) (lf 8855491083462813499420) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 9150639012831959007304) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 999900282413105174) (lf 3514795) (lf 3514795))) (node (node (lf 88520954929289) (lf 125353386082380) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347742228) (lf 7379517383576880857140) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698496154) (lf 9150666053121420951658) (lf 14698496154) (lf 14698496154)) (node (lf 3457325) (lf 6494019617145101828134) (lf 3457325) (lf 3457325))) (node (node (lf 53328528793625) (lf 8412490000317058220056) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 963870381587398710) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 891787499989942280) (lf 16577781959) (lf 16577781959)) (lf 3539301)))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 7084274890716363292816) (lf 8412580072309605793816) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738356162593) (lf 1035927976699232310) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630361895557480490) (lf 5682272791614206427148) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1400971) (lf 900814492802809900) (lf 1400971) (lf 1400971)) (node (lf 12416589991) (lf 85767007715356) (lf 12416589991) (lf 12416589991)) (node (lf 57729259986953) (lf 963875879816708160) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023639) (lf 87967909806100) (lf 2023639) (lf 2023639))) (node (node (lf 1812111379) (lf 109960223064122) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 1053936877918699564) (lf 12819226795) (lf 12819226795)) (node (lf 131955422773448) (lf 1053967664244621388) (lf 131955422773448) (lf 131955422773448)) (node (lf 3326223) (lf 6272640667264605274138) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 1026940571136852058) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015642841255) (lf 8412616116499787612212) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070879) (lf 6272568599774962565128) (lf 14967070879) (lf 14967070879)) (node (lf 3211583) (lf 101166479114282) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335435) (lf 126452897726475) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 1116976278525280280) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695649) (lf 1026930672914726970) (lf 141300197695649) (lf 141300197695649)) (node (lf 1974507) (lf 7305631306099873546252) (lf 1974507) (lf 1974507))) (node (node (lf 253969) (lf 98965106671668) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 900805692481929244) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829040083011) (lf 963880277192048712) (lf 58829040083011) (lf 58829040083011)) (node (lf 17181802684) (lf 7305604289999667413014) (lf 17181802684) (lf 17181802684))) (node (node (lf 10182836931262867980292) (lf 963875882433953856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460911) (lf 981879282807177260) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248672278) (lf 8634112172065223917654) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244315) (lf 7305658338692754096160) (lf 3244315) (lf 3244315))) (node (node (lf 87971467575436) (lf 136348502524000) (lf 87971467575436) (lf 87971467575436)) (node (lf 136901614297269) (lf 8855419039062914973748) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772459235) (lf 7305631303900850290696) (lf 15772459235) (lf 15772459235)) (node (lf 3342663) (lf 108864000032838) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 83569326358539) (lf 11074117765) (lf 11074117765)) (node (lf 12148056227) (lf 8855464059666025971736) (lf 12148056227) (lf 12148056227)) (node (lf 15235342531) (lf 119853210615866) (lf 15235342531) (lf 15235342531)) (node (lf 202317723664464) (lf 7010555458514021908492) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 1695883) (lf 1035926879402246196) (lf 1695883) (lf 1695883)) (node (lf 1351106279510458404) (lf 9150548916650155622428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 1026930672914923592) (lf 5436465223) (lf 5436465223)) (node (lf 3162371) (lf 828753600967917590) (lf 3162371) (lf 3162371))) (node (node (lf 6715326495144419672198) (lf 109957605818379) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959873587) (lf 8855419034664868462636) (lf 3959873587) (lf 3959873587)) (node (lf 2040009) (lf 1053968763756265568) (lf 2040009) (lf 2040009)) (node (lf 3211559) (lf 6494019616045590200356) (lf 3211559) (lf 3211559))) (node (node (lf 86441664369572614550798358) (lf 7895909108658213191704) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638576115755) (lf 8043645207327418089526) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789605) (lf 792708308187611144) (lf 15369789605) (lf 15369789605)) (lf 3342685))) (node (node (node (lf 9740205138888510980100) (lf 85771235721244) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 9150359765465805717532) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217785703672605851654) (lf 8043681241621995257920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 999881586956746772) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 981884783385329718) (lf 3288604689) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 8043591158634331406380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412361) (lf 1035945568885194828) (lf 53331750412361) (lf 53331750412361)) (node (lf 3211529) (lf 7674737329858134196246) (lf 3211529) (lf 3211529))) (node (node (lf 12416393367) (lf 128649974611979) (lf 12416393367) (lf 12416393367)) (node (lf 103366442524850) (lf 819754094670823476) (lf 103366442524850) (lf 103366442524850)) (node (lf 794701) (lf 6051162634893771505672) (lf 794701) (lf 794701)) (node (lf 3244337) (lf 855785095410728998) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293661) (lf 7379508360984463310872) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356211759) (lf 1035927976699068470) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108012517094375590) (lf 936823496263729160) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 864779649745617040) (lf 900803493458673688) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691421881) (lf 8486529194683838267446) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442795) (lf 675616916899020812) (lf 15772442795) (lf 15772442795))) (node (node (lf 80999653353768227677749252) (lf 963864887586111532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 1053928081825677340) (lf 11879620745) (lf 11879620745)) (node (lf 1477237857751474184) (lf 8412697187890150195264) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 16577650871) (lf 792726996127137812) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 9328918586) (lf 10403111059) (lf 10403111059)) (node (lf 1564847) (lf 8043645201829859950636) (lf 1564847) (lf 1564847)) (node (lf 1080978823360086160) (lf 1080990361923141708) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3277077) (lf 7010528444612839030810) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 125351037239303) (lf 1286173) (lf 1286173)) (node (lf 135802505322663) (lf 963869282075770932) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338129) (lf 7674521149379438624776) (lf 6510338129) (lf 6510338129)) (node (lf 3375425) (lf 936842187961401386) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 774702708119928856) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 8634040080386325397528) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545760) (lf 1117002666804314170) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1974479) (lf 7305649320498383061004) (lf 1974479) (lf 1974479))) (node (node (lf 385035) (lf 864790088797028363) (lf 385035) (lf 385035)) (node (lf 129204361732267) (lf 8412616103305648078876) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416439491) (lf 1035937872303718472) (lf 120410416439491) (lf 120410416439491)) (node (lf 17248805055) (lf 6493974572352735019030) (lf 17248805055) (lf 17248805055))) (node (node (lf 47832447000599) (lf 105562445185088) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686289) (lf 1053936877918847020) (lf 11879686289) (lf 11879686289)) (node (lf 14967038103) (lf 1080983764853325914) (lf 14967038103) (lf 14967038103)) (node (lf 3490079) (lf 792721502327144480) (lf 3490079) (lf 3490079))) (node (node (lf 103364831715468) (lf 1080989263955099748) (lf 103364831715468) (lf 103364831715468)) (node (lf 12416639129) (lf 1080962874132398132) (lf 12416639129) (lf 12416639129)) (node (lf 15504007363) (lf 6272631650169745866760) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 114361558171728) (lf 3490121) (lf 3490121)))) (node (node (node (lf 73735) (lf 1053925885017407512) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 9150638986443679940632) (lf 12148121765) (lf 12148121765)) (node (lf 1876163) (lf 1080983764853276730) (lf 1876163) (lf 1876163)) (node (lf 16175177905) (lf 936849886958714892) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433759) (lf 1080962874132037643) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 8855419025868775440412) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1117002666804510792) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 828755799991205910) (lf 3252619) (lf 3252619))) (node (node (lf 7896026205551422750854) (lf 1117002667811340360) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388643) (lf 1053936877919010860) (lf 12282388643) (lf 12282388643)) (node (lf 136353804779672) (lf 1117021358502264928) (lf 136353804779672) (lf 136353804779672)) (node (lf 3326247) (lf 7453250307880231714852) (lf 3326247) (lf 3326247))) (node (node (lf 14966595743) (lf 8633778871607937433624) (lf 14966595743) (lf 14966595743)) (node (lf 1414162721943142426) (lf 7896107283534492270646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731273252903) (lf 999900281473581064) (lf 57731273252903) (lf 57731273252903)) (lf 3318163))) (node (node (node (lf 13490004101) (lf 85768349646859) (lf 13490004101) (lf 13490004101)) (node (lf 10847144912192639614982) (lf 8043591149838238384156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007083520195) (lf 8633977051981774651456) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023543) (lf 792718200033984532) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 100064887046198) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 7379517379178834346028) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 119853210615884) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326217) (lf 936831192845123606) (lf 3326217) (lf 3326217))) (node (node (lf 828750302635278472) (lf 136347495530503) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1499191) (lf 98961147248692) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 7674476113383164837896) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 999900283486847014) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293649) (lf 7379517368183718068248) (lf 53330676293649) (lf 53330676293649)) (node (lf 96111964126363120197550110) (lf 8043744286519220420662) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66528037642343) (lf 720652908340871180) (lf 66528037642343) (lf 66528037642343)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 8855337958876459368472) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744825) (lf 105558217064506) (lf 141300197744825) (lf 141300197744825)) (node (lf 16175177963) (lf 6493947545257412608012) (lf 16175177963) (lf 16175177963))) (node (node (lf 95118293082253) (lf 94567328907308) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882275492) (lf 7896071240443822080028) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027399367) (lf 1035933474257371200) (lf 14027399367) (lf 14027399367)) (node (lf 25233924214) (lf 108863999754260) (lf 25233924214) (lf 25233924214))) (node (node (lf 29138736029715) (lf 128652189450298) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695672337) (lf 900814488574951468) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839151123) (lf 1117024657037197388) (lf 5839151123) (lf 5839151123)) (node (lf 3277079) (lf 7453277323980437848090) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 126452897726560) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925158) (lf 1035926877187440692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457250336) (lf 6272586614173472079880) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506497) (lf 7674737344151785357360) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 83571943882776) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338083) (lf 9150566928849641881624) (lf 29140078338083) (lf 29140078338083)) (node (lf 1597507) (lf 125351037075514) (lf 1597507) (lf 1597507)) (node (lf 15772475567) (lf 7453232280287582666764) (lf 15772475567) (lf 15772475567))) (node (node (lf 81605370723245044590002182) (lf 98965375254580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053937981860438154) (lf 981870486714155036) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1053955576127045770) (lf 963880277863219272) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1827007) (lf 7674566193072293806102) (lf 1827007) (lf 1827007))) (node (node (lf 84023517438318590189256710) (lf 1053947875249963072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460881) (lf 963864884700430380) (lf 12953460881) (lf 12953460881)) (node (lf 135804653068487) (lf 8855464095949909688410) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277089) (lf 101165808025632) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 1117019160485757030) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703129) (lf 8855473082258443518004) (lf 106115288703129) (lf 106115288703129)) (node (lf 8634112179769926238370) (lf 7305658325498614562824) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342667) (lf 936853183077679166) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122439) (lf 819740903148535836) (lf 1122439) (lf 1122439)) (node (lf 15369412773) (lf 7379472334386467536924) (lf 15369412773) (lf 15369412773)) (node (lf 1876101) (lf 128649974775866) (lf 1876101) (lf 1876101)) (node (lf 141303419117745) (lf 891789699013197836) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1187857) (lf 100059450884107) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 1053928081825988636) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712335) (lf 9150611991234194735176) (lf 1712335) (lf 1712335)) (node (lf 3326211) (lf 792716004769005590) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768329) (lf 9060483148) (lf 18143619768329) (lf 18143619768329)) (node (lf 29140480991253) (lf 8855464070661142249516) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 8855491123045232099428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260715) (lf 792723701350400036) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 7379472332187444281368) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 8486403093894271664182) (lf 12685058221) (lf 12685058221)) (node (lf 108203214755541699262988326) (lf 855758702970912776) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375461))) (node (node (node (lf 7379382255801213173892) (lf 1080949681804935196) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 819740899189112860) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 981890277923455040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986798679) (lf 84669374873620) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 1035927978913873974) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 8633895976193365557292) (lf 3154468903) (lf 3154468903)) (node (lf 62127843385361) (lf 1080983764853276748) (lf 62127843385361) (lf 62127843385361)) (node (lf 3260685) (lf 828750302701420570) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 117656804655190) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512780695877238806) (lf 7379562419573154644020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909938767) (lf 792708304429285384) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359031) (lf 936839988938145830) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972919787536) (lf 900803493190123544) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691372703) (lf 8855401025763917086774) (lf 106115691372703) (lf 106115691372703)) (node (lf 62129454227529) (lf 792710503452540940) (lf 62129454227529) (lf 62129454227529)) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 864774696439644184) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819292319) (lf 8855419040162426601526) (lf 12819292319) (lf 12819292319)) (node (lf 199018786078794) (lf 936825693675880460) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 614411) (lf 864785690750451723) (lf 614411) (lf 614411)) (node (lf 11879637157) (lf 8633895967397272535068) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 1080969471202000960) (lf 1646665) (lf 1646665)) (node (lf 16712130775) (lf 891800691847462932) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252833928) (lf 105562176487482) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 94564442914860) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298454544) (lf 131948912312396) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3244303) (lf 6272631660065350516762) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 1117010364392734806) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 900818886621462580) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070935) (lf 74773770174472) (lf 14967070935) (lf 14967070935)) (node (lf 3391803) (lf 792726999885283370) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 9060319243) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 1035911484024651800) (lf 11208532131) (lf 11208532131)) (node (lf 106115557105825) (lf 963880277192015930) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676909) (lf 693631315408535564) (lf 15906676909) (lf 15906676909))) (node (node (lf 774704907479523466) (lf 819754097288069172) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1400875) (lf 8633941003393546321948) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 8634103152771341254720) (lf 14027399305) (lf 14027399305)) (node (lf 2105581) (lf 114356189265940) (lf 2105581) (lf 2105581))) (node (node (lf 83417800140907063963435012) (lf 900825483422728203) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333661712) (lf 8486403088396713525292) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232641372183) (lf 1053959967663194198) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490073) (lf 936833391868379162) (lf 3490073) (lf 3490073))) (node (node (lf 103914654638235) (lf 131950455947360) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115288719541) (lf 981883681256456244) (lf 106115288719541) (lf 106115288719541)) (node (lf 7181492323) (lf 6272613635771236352008) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 104465953521726) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 963853892201398296) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 1116976278525444120) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 117654187327546) (lf 1663171) (lf 1663171)) (node (lf 1080992568866095278) (lf 7453250294686092181516) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1695889) (lf 1026919680147488820) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 1080949679992700956) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448781) (lf 8486484168583169130568) (lf 5436448781) (lf 5436448781)) (node (lf 17249018097) (lf 7674584207470803320854) (lf 17249018097) (lf 17249018097))) (node (node (lf 118209782161559) (lf 963880280480464968) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466419) (lf 8412697176895033917484) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 1053967664244621408) (lf 2040023) (lf 2040023)) (node (lf 3260709) (lf 936836690403262496) (lf 3260709) (lf 3260709))) (node (node (lf 4228112407) (lf 6715317487938654404632) (lf 4228112407) (lf 4228112407)) (node (lf 16711688377) (lf 1116992771199549494) (lf 16711688377) (lf 16711688377)) (node (lf 195719848542244) (lf 7674611221371986198536) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359063) (lf 936859780147445834) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133852209157) (lf 900805696441352220) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229436549) (lf 8412490002516081475612) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687883331) (lf 1117018059967332410) (lf 56630687883331) (lf 56630687883331)) (node (lf 811059) (lf 101165136265236) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 900819990360948790) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 9150666010240467468316) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695943) (lf 9150666034429723279432) (lf 1695943) (lf 1695943)) (node (lf 3547567) (lf 101165136936982) (lf 3547567) (lf 3547567))) (node (node (lf 101715631349911) (lf 125351037075467) (lf 101715631349911) (lf 101715631349911)) (node (lf 101716973740197) (lf 819754093328646196) (lf 101716973740197) (lf 101716973740197)) (node (lf 794715) (lf 630578715964833800) (lf 794715) (lf 794715)) (node (lf 3522861) (lf 828755801064947750) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293663) (lf 8633850929201975492632) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356244535) (lf 981884780365316150) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577781927) (lf 7674755336560062316552) (lf 16577781927) (lf 16577781927)) (lf 3359079)))) (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 725166411895472272) (lf 8633941001194523066392) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 175926223028272) (lf 1053942375477149750) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906726091) (lf 6051207673089068548108) (lf 15906726091) (lf 15906726091))) (node (node (lf 1663115) (lf 94567060308012) (lf 1663115) (lf 1663115)) (node (lf 11879637129) (lf 981870486714007580) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874249) (lf 8412679173491640680512) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023607) (lf 765702099425329172) (lf 2023607) (lf 2023607))) (node (node (lf 5570207763) (lf 9060319290) (lf 5570207763) (lf 5570207763)) (node (lf 1433771) (lf 1116987273641410604) (lf 1433771) (lf 1433771)) (node (lf 114912791167120) (lf 1080989262411497548) (lf 114912791167120) (lf 114912791167120)) (node (lf 3178773) (lf 828753601236353050) (lf 3178773) (lf 3178773))) (node (node (lf 981871590655615114) (lf 1053962168901124186) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015642841239) (lf 8486403092794760036404) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967038159) (lf 6493929528659879837704) (lf 14967038159) (lf 14967038159)) (node (lf 3244351) (lf 7453340383171314171946) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597579) (lf 702645113813434392) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 963853889584152600) (lf 11476983971) (lf 11476983971)) (node (lf 141300197630113) (lf 1035937872303685690) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175161519) (lf 7674566187574735667212) (lf 16175161519) (lf 16175161519))) (node (node (lf 385041) (lf 98959939239947) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 7896107269240841109532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 981894675969966152) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105591) (lf 6051252714582900473878) (lf 2105591) (lf 2105591))) (node (node (lf 1237015) (lf 981890281211904064) (lf 1237015) (lf 1237015)) (node (lf 16174686383) (lf 94564443062316) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419007622332438) (lf 1026940568519573594) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277083) (lf 747685506053357600) (lf 3277083) (lf 3277083))) (node (node (lf 103364831715482) (lf 136347495694347) (lf 103364831715482) (lf 103364831715482)) (node (lf 12953526455) (lf 1026919677798645812) (lf 12953526455) (lf 12953526455)) (node (lf 15369789635) (lf 7674566185375712411656) (lf 15369789635) (lf 15369789635)) (node (lf 3408201) (lf 936859785516154954) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1155205) (lf 1026904286984699928) (lf 1155205) (lf 1155205)) (node (lf 15369281699) (lf 8634112137980363456536) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 1026940568519524410) (lf 15235375299) (lf 15235375299)) (node (lf 202317723664432) (lf 7305703363693911605260) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1302663) (lf 1035926879670681652) (lf 1302663) (lf 1302663)) (node (lf 1351106279510458380) (lf 981870487116922908) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6376005711) (lf 1035937872303882312) (lf 6376005711) (lf 6376005711)) (node (lf 3187075) (lf 7674593214670058078230) (lf 3187075) (lf 3187075))) (node (node (lf 7895918115861830975622) (lf 1026930675263766600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282405043) (lf 9150566939844758159404) (lf 12282405043) (lf 12282405043)) (node (lf 1646745) (lf 1080990361923141728) (lf 1646745) (lf 1646745)) (node (lf 3227943) (lf 828755800930730020) (lf 3227943) (lf 3227943))) (node (node (lf 10805829787) (lf 702645111196188696) (lf 10805829787) (lf 10805829787)) (node (lf 34638576050203) (lf 864791190456238134) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676901) (lf 855785093397463048) (lf 15906676901) (lf 15906676901)) (lf 3162463))) (node (node (node (lf 9740205143286557491204) (lf 963856091224653852) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 56628540203047) (lf 810733698726395932) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848774) (lf 900825485033406528) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023603) (lf 82470351585300) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 981884783653765174) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486540) (lf 810742497369554988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434569) (lf 1053959967663112268) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227913) (lf 8191246163922941165590) (lf 3227913) (lf 3227913))) (node (node (lf 10805780617) (lf 131948912148487) (lf 10805780617) (lf 10805780617)) (node (lf 101167217918116) (lf 8412535051706494795828) (lf 101167217918116) (lf 101167217918116)) (node (lf 794653) (lf 6272523563778688778248) (lf 794653) (lf 794653)) (node (lf 3260721) (lf 891813892429758502) (lf 3260721) (lf 3260721))) (node (node (lf 35736342700049) (lf 810731500911099928) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356211743) (lf 1053942375476985910) (lf 35738356211743) (lf 35738356211743)) (node (lf 62129454243941) (lf 999873891047030792) (lf 62129454243941) (lf 62129454243941)) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 864779649611399312) (lf 900803494800850968) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115691421857) (lf 8634103147273783115830) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772246187) (lf 5903651734897633214476) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000833945388945089052676) (lf 981879286095626284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 1080949679992553500) (lf 12416491657) (lf 12416491657)) (node (lf 14027399367) (lf 8855419045659984740416) (lf 14027399367) (lf 14027399367)) (node (lf 2039929) (lf 909820588183601172) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 125351036928011) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 864785692898099244) (lf 1450033) (lf 1450033)) (node (lf 131955422724240) (lf 1117019159478976588) (lf 131955422724240) (lf 131955422724240)) (node (lf 3162391) (lf 7453250302382673575962) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 125353386082400) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322647) (lf 981883680853688372) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338081) (lf 8191029983444245594120) (lf 6510338081) (lf 6510338081)) (node (lf 3408193) (lf 891813893100847152) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 810731504870522904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 9150548914451132366872) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595480224) (lf 117653516156986) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1974447) (lf 738667311682322444) (lf 1974447) (lf 1974447))) (node (node (lf 385055) (lf 900818890580885556) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 8486403079600620503068) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314800843) (lf 1053952271081635912) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023647) (lf 828750302432985110) (lf 2023647) (lf 2023647))) (node (node (lf 47832446984211) (lf 1026926277217255488) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174686381) (lf 1080958476085723180) (lf 16174686381) (lf 16174686381)) (node (lf 16577650887) (lf 1117012562409160794) (lf 16577650887) (lf 16577650887)) (node (lf 3178785) (lf 891813892027105312) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 1117018060974129252) (lf 1302559) (lf 1302559)) (node (lf 16711622839) (lf 1116991671688233012) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 6493992579054663139336) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 122058139566174) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 1080947482513244184) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 6715389547731715719196) (lf 11611185285) (lf 11611185285)) (node (lf 1876169) (lf 1117012562409111610) (lf 1876169) (lf 1876169)) (node (lf 17248952497) (lf 101164465848332) (lf 17248952497) (lf 17248952497))) (node (node (lf 1695903) (lf 1080962875944468532) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 9150566931048665137180) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 8486529204579442917448) (lf 14027448523) (lf 14027448523)) (node (lf 3260675) (lf 7453250300183650320406) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 117656804573260) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 1080958476085887020) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1117024657037197408) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 765702103586127908) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 8855139800492854706200) (lf 10671579287) (lf 10671579287)) (node (lf 12953559221) (lf 8043681236124437119030) (lf 12953559221) (lf 12953559221)) (node (lf 56631493189671) (lf 101164197412872) (lf 56631493189671) (lf 56631493189671)) (lf 3342687))) (node (node (node (lf 10268844169) (lf 1026906486007955484) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 810733701276532764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023060679) (lf 8855337980866691924032) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121147495) (lf 101165404733460) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 1026920779659116598) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 819749695282135084) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 1026940568519524428) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178765) (lf 6051252716781923729434) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 136348502523980) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 981883680853540916) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 630578721601978376) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 101166210678822) (lf 3424565) (lf 3424565))) (node (node (lf 87045020344130017658339344) (lf 819738700165857304) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11732417495893667069982) (lf 963870382258569270) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 62129454243913) (lf 738667307118788620) (lf 62129454243913) (lf 62129454243913)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 83571943604235) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 963853888912982040) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 981890277923356730) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906726117) (lf 828747003226963980) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293049477) (lf 1053936877918584843) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768164659336) (lf 8043645193033766928412) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490512009) (lf 1053947873035288640) (lf 13490512009) (lf 13490512009)) (node (lf 25233924200) (lf 114361557975060) (lf 25233924200) (lf 25233924200))) (node (node (lf 29139004465171) (lf 131948912001035) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446929) (lf 7896107278036934131756) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 981902372954128470) (lf 1761367) (lf 1761367)) (node (lf 3293463) (lf 936849887898239002) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 126450683084811) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925142) (lf 1053941275965358132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 7305604282303086018568) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 891809490222497840) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 83572212318232) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275619) (lf 1026904284635856920) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 126450682921018) (lf 5033746499) (lf 5033746499)) (node (lf 1925327) (lf 6494019602851450667020) (lf 1925327) (lf 1925327))) (node (node (lf 1187979) (lf 981883684142137396) (lf 1187979) (lf 1187979)) (node (lf 1053936882281627786) (lf 85768350040092) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1053962173196812426) (lf 8412679177889687191624) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753998954686) (lf 8191075027137100775446) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 84023517546408279848181766) (lf 1080969472745799744) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16174817457) (lf 8412679162496524402732) (lf 16174817457) (lf 16174817457)) (node (lf 122609976533143) (lf 9150612001129799385178) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326241) (lf 7453376406470775062560) (lf 3326241) (lf 3326241))) (node (node (lf 6375612447) (lf 1080992562758418538) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184565) (lf 900819985864540214) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876069) (lf 7674593206973476683784) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 7674755370644922777670) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 819740903416971292) (lf 1237127) (lf 1237127)) (node (lf 15369281669) (lf 774704902915325980) (lf 15369281669) (lf 15369281669)) (node (lf 125357748928644) (lf 131948912312378) (lf 125357748928644) (lf 125357748928644)) (node (lf 1153054011597390000) (lf 909804097522712588) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1140957193) (lf 100064886734902) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125901) (lf 1080949679992864796) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 8855473093253559795784) (lf 13893198023) (lf 13893198023)) (node (lf 3350935) (lf 855785094336987158) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 6443073547) (lf 18143619751945) (lf 18143619751945)) (node (lf 169328347856932) (lf 9150611975841031946284) (lf 169328347856932) (lf 169328347856932)) (node (lf 14899962058) (lf 9150639028225121796196) (lf 14899962058) (lf 14899962058)) (node (lf 3309867) (lf 936849888569327652) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 774702703892070424) (lf 14966579351) (lf 14966579351)) (node (lf 12685058205) (lf 8633977046484216512566) (lf 12685058205) (lf 12685058205)) (node (lf 15504007367) (lf 7453376393276635529224) (lf 15504007367) (lf 15504007367)) (lf 3391845))) (node (node (node (lf 1138699) (lf 1116978478555529244) (lf 1138699) (lf 1138699)) (node (lf 12282355879) (lf 7896026204447548293148) (lf 12282355879) (lf 12282355879)) (node (lf 8486430125394151096454) (lf 105559559340096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798647) (lf 738678302235164692) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940553) (lf 1053942377691824182) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 9150404810258172526636) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192721) (lf 1117012562409111628) (lf 62128917192721) (lf 62128917192721)) (node (lf 3293453) (lf 7305631313796454940698) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 117654187327499) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091763) (lf 864790089602433076) (lf 105015777091763) (lf 105015777091763)) (node (lf 105784551419033653416149022) (lf 101164196724744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408183) (lf 828759099868315690) (lf 3408183) (lf 3408183))) (node (node (lf 88521357631641) (lf 83567984459800) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575607) (lf 981884780768084022) (lf 12953575607) (lf 12953575607)) (node (lf 66527500738633) (lf 101164465160204) (lf 66527500738633) (lf 66527500738633)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 7896071238244798824472) (lf 106113677893777) (lf 106113677893777)) (node (lf 864796144030826654) (lf 9150566945342316298294) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 199018786078762) (lf 999876089398591500) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 1155211) (lf 864785695783780396) (lf 1155211) (lf 1155211)) (node (lf 12416508069) (lf 8855256896282189807644) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874311) (lf 1116998268757835840) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712130743) (lf 936836688792256532) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 105557411708939) (lf 1204243) (lf 1204243)) (node (lf 1450159) (lf 1026915279751823404) (lf 1450159) (lf 1450159)) (node (lf 132505178595529) (lf 136347495694412) (lf 132505178595529) (lf 132505178595529)) (node (lf 3260687) (lf 6493992588950267789338) (lf 3260687) (lf 3260687))) (node (node (lf 120407060603027) (lf 119853210615819) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 7896107282434980642868) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245099679) (lf 5903633718300100444168) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440955) (lf 891813892698193962) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 117656804573195) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 1053925882802569240) (lf 11476967587) (lf 11476967587)) (node (lf 106115288670369) (lf 981894675969933370) (lf 106115288670369) (lf 106115288670369)) (node (lf 1080994218402152620) (lf 6272613637970259607564) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 774704907278172292) (lf 819754091852234763) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 58827831877675) (lf 8855301932278463594524) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 8855464081656258527296) (lf 1663051) (lf 1663051)) (node (lf 2105533) (lf 6051225692985136201750) (lf 2105533) (lf 2105533))) (node (node (lf 10182728842672787832836) (lf 105562176585792) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702701) (lf 9150485875051465343020) (lf 11879702701) (lf 11879702701)) (node (lf 65427317907479) (lf 1080981565830070358) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162395) (lf 738678306798600224) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186381) (lf 131948912312331) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416639157) (lf 8412697181293080428596) (lf 12416639157) (lf 12416639157)) (node (lf 7181459523) (lf 828750301493461000) (lf 7181459523) (lf 7181459523)) (node (lf 3260743) (lf 936857586492899398) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 981868290979348504) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 8486529178191163850776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1859779) (lf 1026938369496236090) (lf 1859779) (lf 1859779)) (node (lf 1974385) (lf 8191120057635816423436) (lf 1974385) (lf 1974385))) (node (node (lf 1302667) (lf 1026919677798285323) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 1116978477548535836) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 8634058121173113978952) (lf 1695823) (lf 1695823)) (node (lf 17249018049) (lf 738672809240461334) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782145171) (lf 981894678989979720) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 8486484153190006341676) (lf 3691421747) (lf 3691421747)) (node (lf 1761433) (lf 1080989262411497568) (lf 1761433) (lf 1761433)) (node (lf 3309861) (lf 6272640672762163413028) (lf 3309861) (lf 3309861))) (node (node (lf 6375596055) (lf 7379400274593406222360) (lf 6375596055) (lf 6375596055)) (node (lf 16711622809) (lf 7379562420672666271798) (lf 16711622809) (lf 16711622809)) (node (lf 195720049893412) (lf 7305703361494888349704) (lf 195720049893412) (lf 195720049893412)) (node (lf 3408215) (lf 999913473465630800) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9739988966106397196292) (lf 85770967285788) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 8633850931400998748188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 1053968763756265530) (lf 56630687948871) (lf 56630687948871)) (node (lf 679987) (lf 891795194289242132) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 100064618446902) (lf 3288473609) (lf 3288473609)) (node (lf 6936768500368374268044) (lf 7379508371979579588652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1827023) (lf 117654187327564) (lf 1827023) (lf 1827023)) (node (lf 3383707) (lf 855766399552307222) (lf 3383707) (lf 3383707))) (node (node (lf 10805780631) (lf 125353654517836) (lf 10805780631) (lf 10805780631)) (node (lf 103915996995749) (lf 7896026217641687826484) (lf 103915996995749) (lf 103915996995749)) (node (lf 745549) (lf 5682227753418909384712) (lf 745549) (lf 745549)) (node (lf 3178801) (lf 7453250308979743342630) (lf 3178801) (lf 3178801))) (node (node (lf 35736342732825) (lf 8855211858086892765208) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356244527) (lf 100062001201206) (lf 35738356244527) (lf 35738356244527)) (node (lf 15503777959) (lf 909801898499457032) (lf 15503777959) (lf 15503777959)) (lf 3408231)))) (node (node (node (node (lf 548875) (lf 3473785) (lf 548875) (lf 548875)) (node (lf 864779649745649816) (lf 8855301930079440338968) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 175926223028256) (lf 1080963973644025910) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906726059) (lf 6272568601973985820684) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 94563100622859) (lf 1155085) (lf 1155085)) (node (lf 12416508041) (lf 85768349892636) (lf 12416508041) (lf 12416508041)) (node (lf 1477237857751474246) (lf 8634040102376557953088) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16577781975) (lf 792723697592205332) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 5100748811) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 7379562415175108132908) (lf 12819226791) (lf 12819226791)) (node (lf 1080978823360086160) (lf 1117018059967332428) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3195157) (lf 6494019610548032061466) (lf 3195157) (lf 3195157))) (node (node (lf 981870491076804746) (lf 1080983766665396314) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 100617327796375) (lf 8855337974269622157364) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038111) (lf 828744803935240200) (lf 14967038111) (lf 14967038111)) (node (lf 3309887) (lf 7674755355251759988778) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 702645114081869848) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 8412679151501408124952) (lf 12013854883) (lf 12013854883)) (node (lf 7121298999747529801888) (lf 1053952271081603130) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1974503) (lf 720652913172807692) (lf 1974503) (lf 1974503))) (node (node (lf 647185) (lf 98965375107124) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 8043681221830785957916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 109957605851208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105567) (lf 6125039690877872898070) (lf 2105567) (lf 2105567))) (node (node (lf 30238650343447) (lf 105562176749632) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 1026915279751970860) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248573974) (lf 1035947767908532314) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293467) (lf 7453250305681208459296) (lf 3293467) (lf 3293467))) (node (node (lf 846764701413228684) (lf 136348770959456) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115288719513) (lf 1035926877187604532) (lf 106115288719513) (lf 106115288719513)) (node (lf 15369789603) (lf 8191075019440519381000) (lf 15369789603) (lf 15369789603)) (node (lf 3424585) (lf 111063023288394) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1351813) (lf 1026904287253135384) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 8855473066865280729112) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646787) (lf 1035947767908483130) (lf 1646787) (lf 1646787)) (node (lf 202317723467824) (lf 792710507210866700) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433735) (lf 1053941278180196404) (lf 1433735) (lf 1433735)) (node (lf 1351104630041640972) (lf 8486484144393913319452) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1053952271081799752) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 747680008495218710) (lf 3195139) (lf 3195139))) (node (node (lf 7896026202252887867526) (lf 1035937874518523976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170915) (lf 1026915279752134700) (lf 12148170915) (lf 12148170915)) (node (lf 2039961) (lf 1117019159478976608) (lf 2039961) (lf 2039961)) (node (lf 3260711) (lf 7010528450110397169700) (lf 3260711) (lf 3260711))) (node (node (lf 10805829783) (lf 8412417942723020161048) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371814629418) (lf 8412580088802280210486) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 129757741858980) (lf 891813890416492552) (lf 129757741858980) (lf 129757741858980)) (lf 3244383))) (node (node (node (lf 9740205143287027277830) (lf 963856091493089308) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10846928735012479320070) (lf 7379508363183486566428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 8412616123096857378880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859763) (lf 738675003700232212) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 100064618610742) (lf 5436219409) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 8486313016404165951532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192783) (lf 1080981565829988428) (lf 62128917192783) (lf 62128917192783)) (node (lf 3260681) (lf 891795196571336726) (lf 3260681) (lf 3260681))) (node (node (lf 12416458905) (lf 131950455947340) (lf 12416458905) (lf 12416458905)) (node (lf 103366241173668) (lf 9150404814656219037748) (lf 103366241173668) (lf 103366241173668)) (node (lf 630813) (lf 6493884492663606050824) (lf 630813) (lf 630813)) (node (lf 3309873) (lf 909828290939273254) (lf 3309873) (lf 3309873))) (node (node (lf 53328528744465) (lf 810731502253277208) (lf 53328528744465) (lf 53328528744465)) (node (lf 34638576148527) (lf 1080963973643862070) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500755045) (lf 675616911396077580) (lf 66527500755045) (lf 66527500755045)) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8412616101106624823320) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 8855464076158700388406) (lf 106115691389105) (lf 106115691389105)) (node (lf 129207851638955) (lf 6051225687487578062860) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017446539126980612) (lf 94567060471852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 7379562406379015110684) (lf 12416589961) (lf 12416589961)) (node (lf 1646791) (lf 9150566950839874437184) (lf 1646791) (lf 1646791)) (node (lf 206716307161192) (lf 891809487940616212) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013756563) (lf 125353654517818) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446959) (lf 8412580083304722071596) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107619411) (lf 1080992560946430028) (lf 6107619411) (lf 6107619411)) (node (lf 3211543) (lf 7674611231267590848538) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 125351037239307) (lf 18143888236557) (lf 18143888236557)) (node (lf 135801968320663) (lf 98962489573428) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332689952801) (lf 675614717875765256) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440961) (lf 936849889374634032) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 810731505138958360) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 981868288093667352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933327044768) (lf 119852807847994) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1925351) (lf 6272640659568023879692) (lf 1925351) (lf 1925351))) (node (node (lf 647199) (lf 98965106819124) (lf 647199) (lf 647199)) (node (lf 783720904639398026) (lf 8633977032190565351452) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129207314768067) (lf 1080973869248512072) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023615) (lf 7010483406417541988374) (lf 2023615) (lf 2023615))) (node (node (lf 47832447049751) (lf 1026926274868150283) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766673) (lf 1116987273641558060) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430036119) (lf 8486529214475047567450) (lf 14430036119) (lf 14430036119)) (node (lf 3211553) (lf 936849888300892192) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 1117018061242564708) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297241) (lf 8486529193584326639668) (lf 136901614297241) (lf 136901614297241)) (node (lf 15772442819) (lf 738665112659066888) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 7674737351848366751806) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 1116976279532273688) (lf 319495) (lf 319495)) (node (lf 15369347237) (lf 774704901707366428) (lf 15369347237) (lf 15369347237)) (node (lf 1646725) (lf 125351037239354) (lf 1646725) (lf 1646725)) (node (lf 16174948529) (lf 7453376395475658784780) (lf 16174948529) (lf 16174948529))) (node (node (lf 1695919) (lf 1116991672695062580) (lf 1695919) (lf 1695919)) (node (lf 103915460059301) (lf 1026906483659112476) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448519) (lf 8634103157169387765832) (lf 14027448519) (lf 14027448519)) (node (lf 3293443) (lf 8191120063133374562326) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768341) (lf 119855827861580) (lf 18143619768341) (lf 18143619768341)) (node (lf 819754100241744018) (lf 1116987273641721900) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6107521051) (lf 8855473108646722584676) (lf 6107521051) (lf 6107521051)) (node (lf 3195179) (lf 7010555471708161441828) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 9150287705672744402968) (lf 12819095707) (lf 12819095707)) (node (lf 12953559213) (lf 900819987475267638) (lf 12953559213) (lf 12953559213)) (node (lf 13208400238713586335814) (lf 7305766411889671651336) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3490145))) (node (node (node (lf 13490069641) (lf 1026906486276390940) (lf 13490069641) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 8486313007608072929308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 9150485886046581620800) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121147479) (lf 891797393312530452) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 1026920777309929483) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 8043600165833586163756) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 1035947767908483148) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195149) (lf 6272613645666841002010) (lf 3195149) (lf 3195149))) (node (node (lf 32437673631771) (lf 136347495530507) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437512784544503578662) (lf 98962489425972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690001999) (lf 693629111150739464) (lf 53332690001999) (lf 53332690001999)) (node (lf 3473717) (lf 7674737338654227218470) (lf 3473717) (lf 3473717))) (node (node (lf 87046200935750735069642768) (lf 819738701508034584) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11732412989545260630046) (lf 8412679167994082541622) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66527500755017) (lf 747674506507747340) (lf 66527500755017) (lf 66527500755017)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 98965106622475) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 981868287690899480) (lf 3422871587) (lf 3422871587)) (node (lf 141300197744801) (lf 105559559241786) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906726061) (lf 7305604284502109274124) (lf 15906726061) (lf 15906726061))) (node (node (lf 6346382602072256233604) (lf 1080958477897957420) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101166211170440) (lf 864776896805077020) (lf 101166211170440) (lf 101166211170440)) (node (lf 1712329) (lf 1080969471202164800) (lf 1712329) (lf 1712329)) (node (lf 16712130745) (lf 12348882964) (lf 16712130745) (lf 16712130745))) (node (node (lf 29139004497941) (lf 131950724382778) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 8043681230626878980140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 8634058128869695373398) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326231) (lf 101165405372442) (lf 3326231) (lf 3326231))) (node (node (lf 2214830101) (lf 128651921014880) (lf 2214830101) (lf 2214830101)) (node (lf 9076626847213796245654) (lf 1080962874132234292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 7674539163777948139528) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 936845486496284720) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 864774700399067160) (lf 1409392645) (lf 1409392645)) (node (lf 29140078338053) (lf 1035911484024815640) (lf 29140078338053) (lf 29140078338053)) (node (lf 5570617411) (lf 128649974612026) (lf 5570617411) (lf 5570617411)) (node (lf 1925295) (lf 828755799320117260) (lf 1925295) (lf 1925295))) (node (node (lf 1187975) (lf 98965106982964) (lf 1187975) (lf 1187975)) (node (lf 1053937981793255562) (lf 1026906483658948636) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478159274122) (lf 8486466154184659615816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105593) (lf 720658410730946582) (lf 2105593) (lf 2105593))) (node (node (lf 84023517546408279781031942) (lf 1116998269764829248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686353) (lf 8634040091381441675308) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 8634112174264247173210) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178789) (lf 7674737335355692335136) (lf 3178789) (lf 3178789))) (node (node (lf 2080595991) (lf 1117021359777448042) (lf 2080595991) (lf 2080595991)) (node (lf 12416622745) (lf 100060658876470) (lf 12416622745) (lf 12416622745)) (node (lf 195720049893474) (lf 747672311913824264) (lf 195720049893474) (lf 195720049893474)) (node (lf 3211601) (lf 8191291226307494019142) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 85770967138332) (lf 1368199) (lf 1368199)) (node (lf 99517413499013) (lf 7895981168451274506268) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 136347495694394) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 936825695286984716) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 864791193073483830) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 1116978477548699676) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 9150620998433449492552) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 891813891356016662) (lf 3449251) (lf 3449251))) (node (node (lf 1261025489527685140) (lf 9328918604) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 169328347856916) (lf 8634112148975479734316) (lf 169328347856916) (lf 169328347856916)) (node (lf 14899962010) (lf 9150666049822886068324) (lf 14899962010) (lf 14899962010)) (node (lf 3391789) (lf 101166076461092) (lf 3391789) (lf 3391789))) (node (node (lf 14966841503) (lf 8043555118842196099096) (lf 14966841503) (lf 14966841503)) (node (lf 12684992669) (lf 8855337975369133785142) (lf 12684992669) (lf 12684992669)) (node (lf 15504007335) (lf 7674737322161552801800) (lf 15504007335) (lf 15504007335)) (lf 3424613))) (node (node (node (lf 106507) (lf 1116978478823964700) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 8043600157037493141532) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 1026926274868248640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986667575) (lf 747685501624123412) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 1080963975187660854) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 900814488306401324) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 125351037239372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326221) (lf 7453205266386399789082) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 1026938371845161046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107957927) (lf 8043645206227906461748) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913153249393756454942) (lf 891787497707831304) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424567) (lf 7010555475006696325162) (lf 3424567) (lf 3424567))) (node (node (lf 106113677910173) (lf 83569326637080) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 8412697182392592056374) (lf 12953575599) (lf 12953575599)) (node (lf 66528037642313) (lf 855760899175251980) (lf 66528037642313) (lf 66528037642313)) (lf 3539313))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 106113677861009) (lf 864774697781821464) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581121) (lf 1026920777310273590) (lf 1581121) (lf 1581121)) (node (lf 199018785882154) (lf 76972793430028) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 1269899) (lf 900814492534374444) (lf 1269899) (lf 1269899)) (node (lf 11208532105) (lf 900805692213379100) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 8043744292016778559552) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023655) (lf 999887084514967572) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 105562444922938) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 1035922479140782124) (lf 11745452199) (lf 11745452199)) (node (lf 132505178546321) (lf 1035953265466703948) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293455) (lf 7453223280784909303834) (lf 3293455) (lf 3293455))) (node (node (lf 120407194820755) (lf 119856096346202) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802102669479) (lf 900818887963639860) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070927) (lf 6124994647185017716744) (lf 14967070927) (lf 14967070927)) (node (lf 3473723) (lf 936849888971980842) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 9060483083) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 1080947480969445400) (lf 12013838499) (lf 12013838499)) (node (lf 141300197695665) (lf 109957605818426) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175161575) (lf 828750301761896460) (lf 16175161575) (lf 16175161575))) (node (node (lf 139275) (lf 819754097556504628) (lf 139275) (lf 139275)) (node (lf 58827831894059) (lf 9150449837458353291292) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829174317131) (lf 8634112159970596012096) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941693) (lf 6272586621870053474326) (lf 1941693) (lf 1941693))) (node (node (lf 10182836929063844724740) (lf 105562445021248) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 132503030849709) (lf 963864884029259820) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248672326) (lf 1117010363385905238) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195163) (lf 828753601639006240) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638221) (lf 136347495694343) (lf 103914654638221) (lf 103914654638221)) (node (lf 101717107974297) (lf 8486484157588052852788) (lf 101717107974297) (lf 101717107974297)) (node (lf 15504023779) (lf 7010483398720960593928) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 999907981276201030) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122437) (lf 83571944194072) (lf 1122437) (lf 1122437)) (node (lf 11611185315) (lf 8634103130781108699160) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 1053959967663112250) (lf 13624729795) (lf 13624729795)) (node (lf 62129454063665) (lf 765688909446594572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433739) (lf 1026919680415924276) (lf 1433739) (lf 1433739)) (node (lf 26941055082509) (lf 963856088607408156) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 9150566955237920948296) (lf 5436465227) (lf 5436465227)) (node (lf 17248952513) (lf 6494001593950499291158) (lf 17248952513) (lf 17248952513))) (node (node (lf 118209782210711) (lf 109960223260744) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 8634058105779951190060) (lf 3959857203) (lf 3959857203)) (node (lf 16711868617) (lf 1117018059967332448) (lf 16711868617) (lf 16711868617)) (node (lf 3162407) (lf 828753601907441700) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 702645109854011416) (lf 6375858207) (lf 6375858207)) (node (lf 9150449853405433594008) (lf 864791189114060854) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15906676963) (lf 7674638242969750470664) (lf 15906676963) (lf 15906676963)) (lf 3178845))) (node (node (node (lf 79791760533807327459983364) (lf 85767007469579) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 8855211860285916020764) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 900825483691229248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1666396739890462770) (lf 936831191234035732) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957257) (lf 963870384875814966) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488486564) (lf 810742496027377708) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1026938369496236108) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 7453376400973216923670) (lf 3178761) (lf 3178761))) (node (node (lf 10268893321) (lf 126450682920971) (lf 10268893321) (lf 10268893321)) (node (lf 846777897163571364) (lf 8043600170231632674868) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 745501) (lf 5903588682303826657288) (lf 745501) (lf 745501)) (node (lf 3211569) (lf 828759099599880230) (lf 3211569) (lf 3211569))) (node (node (lf 53328528777241) (lf 9150359763266782461976) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356244511) (lf 1026920777310109750) (lf 35738356244511) (lf 35738356244511)) (node (lf 135805189808295) (lf 8191291192222633558024) (lf 135805189808295) (lf 135805189808295)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 864779649745649808) (lf 9150449835259330035736) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 175926222913568) (lf 1116992771199860790) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442827) (lf 6493929530858903093260) (lf 15772442827) (lf 15772442827))) (node (node (lf 42334217805837) (lf 94567328743468) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589989) (lf 1026906483658801180) (lf 12416589989) (lf 12416589989)) (node (lf 1477237857281687560) (lf 981890278326222912) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16577781943) (lf 101166210138132) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 9060483130) (lf 5570224147) (lf 5570224147)) (node (lf 1433767) (lf 864785691555921964) (lf 1433767) (lf 1433767)) (node (lf 131955422773392) (lf 1053968763756265548) (lf 131955422773392) (lf 131955422773392)) (node (lf 3227925) (lf 828755800259641370) (lf 3227925) (lf 3227925))) (node (node (lf 981871590588432522) (lf 1117012563684425818) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015642742935) (lf 9150485879449511854132) (lf 105015642742935) (lf 105015642742935)) (node (lf 1004422578034032798) (lf 7305586267904576503816) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3350935) (lf 909820590197129258) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 774702707851493400) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 8486466127796380549144) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545776) (lf 1080973869248479290) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175128751) (lf 7010501415318493364236) (lf 16175128751) (lf 16175128751))) (node (node (lf 253963) (lf 864790093561856052) (lf 253963) (lf 253963)) (node (lf 90068884532267569981440010) (lf 900805693824106524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 1026930672914759752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105535) (lf 6272613643467817746454) (lf 2105535) (lf 2105535))) (node (node (lf 47830836387863) (lf 105559559241739) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460909) (lf 1035922479140929580) (lf 12953460909) (lf 12953460909)) (node (lf 14967038151) (lf 1053962166686449754) (lf 14967038151) (lf 14967038151)) (node (lf 3326235) (lf 765699904562872352) (lf 3326235) (lf 3326235))) (node (node (lf 103364630364300) (lf 1035953267681312868) (lf 103364630364300) (lf 103364630364300)) (node (lf 136902151184567) (lf 1053941275965521972) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772475619) (lf 720650714149552136) (lf 15772475619) (lf 15772475619)) (node (lf 3457353) (lf 999913478834339920) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 1035911486239457304) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 8855491081263790243864) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369576643) (lf 1053962166686400570) (lf 15369576643) (lf 15369576643)) (node (lf 1657386792259289136) (lf 891813890684928012) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1695879) (lf 1080962875676033076) (lf 1695879) (lf 1695879)) (node (lf 1351106279510409228) (lf 8634058096983858167836) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 1080973869248675912) (lf 6375989323) (lf 6375989323)) (node (lf 3227907) (lf 6494019608349008805910) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551489900678) (lf 1080973870792310856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12148170899) (lf 1035922479141093420) (lf 12148170899) (lf 12148170899)) (node (lf 16711753881) (lf 1080992560946430048) (lf 16711753881) (lf 16711753881)) (node (lf 3309863) (lf 7305676355290286866468) (lf 3309863) (lf 3309863))) (node (node (lf 12819112095) (lf 8486204919017992585240) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371814629402) (lf 900819986133090358) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 936849886690279432) (lf 1892455) (lf 1892455)) (lf 3277151))) (node (node (node (lf 10268778629) (lf 981870490002604060) (lf 10268778629) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 810733699934355484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497987) (lf 8486403099391829803072) (lf 118210990497987) (lf 118210990497987)) (node (lf 16510632114) (lf 765696601867108372) (lf 16510632114) (lf 16510632114))) (node (node (lf 9731940489) (lf 100062001020939) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488437388) (lf 9150395803058917769260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 1117010363385823308) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293449) (lf 7674755344256643710998) (lf 3293449) (lf 3293449))) (node (node (lf 12416393353) (lf 131950724382796) (lf 12416393353) (lf 12416393353)) (node (lf 103366442524836) (lf 900818886352912436) (lf 103366442524836) (lf 103366442524836)) (node (lf 1567305452923486236) (lf 7305541231908302716936) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3375413) (lf 936849888703545382) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293657) (lf 8412526029114077249560) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638576148511) (lf 1116992771199696950) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731273498697) (lf 693631310173995020) (lf 57731273498697) (lf 57731273498697)) (lf 3457387)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 8486403077401597247512) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 9150611981338590085174) (lf 106115691389089) (lf 106115691389089)) (node (lf 1062978719843958954) (lf 6272586616372495335436) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 86321394720901) (lf 94564442800139) (lf 86321394720901) (lf 86321394720901)) (node (lf 828759099600830600) (lf 864776895462899740) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490512009) (lf 1026926274868412480) (lf 13490512009) (lf 13490512009)) (node (lf 206716307161192) (lf 104465953177620) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 97866870866067) (lf 128649974464523) (lf 97866870866067) (lf 97866870866067)) (node (lf 62126769446957) (lf 8633941012189639344172) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151171) (lf 1117021358502264908) (lf 5839151171) (lf 5839151171)) (node (lf 3227927) (lf 8191120065332397817882) (lf 3227927) (lf 3227927))) (node (node (lf 2214830107) (lf 125353654517856) (lf 2214830107) (lf 2214830107)) (node (lf 7010591510958326464662) (lf 1026919677798481972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510223393) (lf 5903651732698609958920) (lf 6510223393) (lf 6510223393)) (node (lf 3473729) (lf 101166881767472) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 819738704125280280) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 8855419023669752184856) (lf 1351717) (lf 1351717)) (node (lf 9445602263833815416992) (lf 6443073594) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15772475599) (lf 828753600296828940) (lf 15772475599) (lf 15772475599))) (node (node (lf 647215) (lf 98961147199499) (lf 647215) (lf 647215)) (node (lf 8633859947400709554314) (lf 9150485866255372320796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981897982089117834) (lf 1117002666804346952) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577716415) (lf 7305631311597431685142) (lf 16577716415) (lf 16577716415))) (node (node (lf 84022336846697872777953286) (lf 1035933476472012864) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607917) (lf 8043744281021662281772) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577650839) (lf 8634103167064992415834) (lf 16577650839) (lf 16577650839)) (node (lf 3244321) (lf 999900283084193824) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 1080990363466727526) (lf 2214846487) (lf 2214846487)) (node (lf 12953526453) (lf 8634112153373526245428) (lf 12953526453) (lf 12953526453)) (node (lf 15772442787) (lf 828753600028393480) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 891817186803892286) (lf 3244363) (lf 3244363)))) (node (node (node (lf 581639) (lf 810733704162213916) (lf 581639) (lf 581639)) (node (lf 12148056197) (lf 7084324429206577840156) (lf 12148056197) (lf 12148056197)) (node (lf 15369576581) (lf 126450683084858) (lf 15369576581) (lf 15369576581)) (node (lf 132507057660081) (lf 7674737324360576057356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7600842271574581133446) (lf 1116991672963498036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 1035913683048071196) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 8855464086054305038408) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 7674638250666331865110) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 119856096297036) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 8634103141776224976940) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 9150621013826612281444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 7305703376888051138596) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 7084324427007554584600) (lf 14966579355) (lf 14966579355)) (node (lf 12953559197) (lf 8412616117599299239990) (lf 12953559197) (lf 12953559197)) (node (lf 13208400238713586335782) (lf 7674701293364533772296) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3514795))) (node (node (node (lf 13490135177) (lf 1053928084040663068) (lf 13490135177) (lf 13490135177)) (node (lf 12282290339) (lf 7379517370382741323804) (lf 12282290339) (lf 12282290339)) (node (lf 127008023109831) (lf 963875879145537600) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121147447) (lf 936833390257324052) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 1026920779927552054) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 819749696624312364) (lf 4228259887) (lf 4228259887)) (node (lf 53331750363153) (lf 1053962166686400588) (lf 53331750363153) (lf 53331750363153)) (node (lf 3244301) (lf 6493974574551758274586) (lf 3244301) (lf 3244301))) (node (node (lf 32437539397651) (lf 136348770959436) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437512784544503578646) (lf 1035926877187293236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690001951) (lf 720650709317615624) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522869) (lf 891803992664358950) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919820304) (lf 8412535036313332006936) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691372719) (lf 8486466144289054965814) (lf 106115691372719) (lf 106115691372719)) (node (lf 66528037642341) (lf 765688905285664780) (lf 66528037642341) (lf 66528037642341)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 105562176487435) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 83569326784536) (lf 6644097059) (lf 6644097059)) (node (lf 106115557171377) (lf 1026926274868150330) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175177957) (lf 7453178237092054122508) (lf 16175177957) (lf 16175177957))) (node (node (lf 702640716170477700) (lf 1116987274648551468) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101166882275464) (lf 8412580074508629049372) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027399305) (lf 1116998268757999680) (lf 14027399305) (lf 14027399305)) (node (lf 17249018041) (lf 936857579513495572) (lf 17249018041) (lf 17249018041))) (node (node (lf 29138736029701) (lf 136348770959418) (lf 29138736029701) (lf 29138736029701)) (node (lf 11216124826914795126800) (lf 900814489917128748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 47834326425623) (lf 1026938369496318038) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408153) (lf 7453340374375221149722) (lf 3408153) (lf 3408153))) (node (node (lf 2214830093) (lf 128649974775819) (lf 2214830093) (lf 2214830093)) (node (lf 9076653869361651826838) (lf 1116991671688069172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 693629116385280008) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 891817192172601406) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 900803497418096664) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 1053925882802733080) (lf 55528894341157) (lf 55528894341157)) (node (lf 6644359235) (lf 131948912148538) (lf 6644359235) (lf 6644359235)) (node (lf 1892559) (lf 7010528436916257636364) (lf 1892559) (lf 1892559))) (node (node (lf 1302673) (lf 98962489376779) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 1035913683047907356) (lf 1417261) (lf 1417261)) (node (lf 5436448843) (lf 981894676372734024) (lf 5436448843) (lf 5436448843)) (node (lf 2105585) (lf 6272631657866327261206) (lf 2105585) (lf 2105585))) (node (node (lf 100615582834835) (lf 109960223096904) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607889) (lf 9150548925446248644652) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568553853078) (lf 9150639022727563657306) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195173) (lf 891800694129475616) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 1117024658043895920) (lf 4228112411) (lf 4228112411)) (node (lf 16711622837) (lf 100062001053750) (lf 16711622837) (lf 16711622837)) (node (lf 1603338648727339044) (lf 6494019600652427411464) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244369) (lf 936857581124190278) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 85771235573788) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 8043555121041219354652) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 1053967664244621370) (lf 56630151028807) (lf 56630151028807)) (node (lf 974899) (lf 747680004065902612) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 864791188308672523) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 8634103132980131954716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695947) (lf 8855491107652069310536) (lf 1695947) (lf 1695947)) (node (lf 3482023) (lf 936849887629803542) (lf 3482023) (lf 3482023))) (node (node (lf 1261025489527685128) (lf 125351037075463) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1387137825643986964) (lf 9150666019036560490540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489179290) (lf 9150666050922397696102) (lf 122060489179290) (lf 122060489179290)) (node (lf 3440941) (lf 936838889426518052) (lf 3440941) (lf 3440941))) (node (node (lf 1318945) (lf 774702705234247704) (lf 1318945) (lf 1318945)) (node (lf 864795044384964764) (lf 9150485880549023481910) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 127008828350631) (lf 8191246156226359771144) (lf 127008828350631) (lf 127008828350631)) (lf 3457381))) (node (node (node (lf 221195) (lf 819749699509993516) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 819740900531290140) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489772093574) (lf 1035933474257207360) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2040055) (lf 765699900402040852) (lf 2040055) (lf 2040055))) (node (node (lf 14027071633) (lf 1080963975456096310) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 94563100737580) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 126450683084876) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162383) (lf 7674566195271317061658) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 1035945571099918422) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957911) (lf 864790090944610356) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913148743045081579550) (lf 936823494652624904) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522871) (lf 7305703380186586021930) (lf 3522871) (lf 3522871))) (node (node (lf 106113677910169) (lf 1026904284635545624) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575583) (lf 8486484158687564480566) (lf 12953575583) (lf 12953575583)) (node (lf 1925227) (lf 891789696731086860) (lf 1925227) (lf 1925227)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p34932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bee17a80df20aa0b0c37d513380fa037c163803f012144c60838155026d44be0e680d6a25b04fc08b50b1a1620aba7f1c0891fc5127e023849e84df015413747058e0a02e2895c04301de41e2894c05506e641fa893c4d501ad4496080912389ae035a3a3c7470129448619480d686570cac06b47118fe21c4288fc40903e544763cf86e6a2371ff43ce879b081d44661d883988fcb20043f250d5a1aa07e283fd07f0171445e17c9054a227040484047b5902a1ed2840c08905fe035a37fc05101721bfc40986e700d2001482c47a38172420409c470381721bfc381881310061b9c3d1911308cd12f604584bca22b017418080d6a21f06fc03f910ea227001c034511186e641a2887c10d06e6429a886c0370129442e07284cd21f5441e26380510876441a884c051220f121c234510581ca13442e890fa8e131c2405c510381721bfc40986e700d144060288159027143fe1f181f2a1fb16547f750fb89121b4602886d0a1f31bfc05c5059a0b209ba400c8171002199a37dc0910df61d3a879c05121e543de3758768a1eb038c036c05100d943ce01d8064a1e3056407182f520d143be028904ea1db102419050eb8b2a140a834c05121121f443a7826d001e0014834508980a21bbc38d9088a0ff41fc13950e9a1061ca2835c015017241ac366475b8fa21d6a873c05b03b614c40a550e5837e01fc87247a98f1e1ea2872c3f102f61e34871c7d10e591d1e3a380b8a1c31c0405c506d879602e4836817a9fdf02e42818fef0dfd437e81b840ea1bb42ac0f950db80a2036c048806721b31bac37b42ab87960aaa86bc08105551e0e40b8782a1ab420c39b50d38fe21d62868c7c10f1e1bf2867c75b0df71f4437d509d810a03cc16e909ca06f20243ca46d78dae1f023c0d0370f01202640588088e0f1c1c05c50cd82aa0d72804c34706b91d4e3a990090639432e1d5842ea077102c81d8780a1930a0c1cc50c78f860d6a862c34706b5430e3bb879d218320447eb50bf86b61ddc3ce88110d3142f62f68fdea1771c3440a86e8a173136406b46db81de1b6a85bc05b03b20e0c0a450b581ee0822852c347214942ce15690b1817241ac3aa50af90261d4a856c8030e9542ae39b86eb90061baa84fc055213d42a60ac81f2a14f014c05c9081027942961ad902d079d428e40c8780a1431f0c34b509f80720192821d0430d2d1bd640a86f4a0a3414418f40a1810a028282ec66720ba1f6284ec0490139423e04080550436423c156909b8e92426640a8754a0ff41fc3a540a181ea028284bc055211d41ee0da81950172024c3a3c6ff10261bca36dc0850086027236bc0b90db61c22365c7470e9e1b2c36b86e70f4e41ea84ac70301711b4605c86ff0e061b2c36886e70f4641ee83d8068a127200c3d150918e9e1f443d3508f843609ba846c2bf0141422e07f8210a11301940018136a10f022c26980d6a10b420405c507da0fa02e2841c8030e2d420638b907f90061c0a83ec705200204da3b6c6d70ed941ee0038468a0f30214050471390261c4a83bc0530076038c0ac904f80ca02e482786e6a0eb1fc4395409f810a027a832d0650e8d41ce0de8136a0e3204c3a34727902a1c9a3cfc8130f3d41be05c906d8e4e41ae40a87008317021c0c547198e321fc43a65069826e0194833c71320cb204c373506383e6048c830c73520bf2054386505d90321ffa82bc08920ad3fee0458ffaa0b71b5c3a747eb902e1faa82cc74f01721b5c383505786120ae20c7c087031d415610d826c831f04440c75053863a414605c8765209f204c37f47f987661a8236fc6df0ff11dfe043818e8dc71b8c3bf502da05a1e02826c22d045e19ba825c1430739412633985f50d29408e8118780a08f0d1c822c69920870d743e1c8070ee3205c3b846dd90121b743ca840a8dcb1f0c37288050d314106189840aa07f0d2c1b4503d845200ca81dc6e50f2140e60f7840ca06f1b943c8840ca06b1034819c37720631e443bcc8190ef140be10081aa8ee71dcc20686dd0f2940b640c876ea0570d141ae502982620dda813cb4d0ad22cb2812c56b14c51c8e08a866e8dc31b84391502390322012810c8190f85407e80d866ea03b202c3b9432d867e0cb406b501b805a00bc2dc501984660c2c15b50178cfa04c4294501586120ad20f5c31b03d6103a289c307056d142628480c30a25404e35e86a085ab089416a82b49fdb111c7f650118116136c22384bca01f0f4c1b3500da01a403c2f585f71a25403e68c85ed1a2140366868d0b0be2341a805c31f0e8e40264098764a00f1b041ea86a8a00b030c069820aa0071e94800c7f10e313ffe06480cf006508a611382290cdd3ff602f84db08f13fee26e84bc9ff303dc0e6816104113fde27280d69feb07442c747cb81ee01640b584a100f1084e40987ca841b084c05f820c9fe7108c7f8c0fd06813fbe40987ba9fdb022c26d84b69fd3022c2218fe89fd7135402f8493088211ea24fc05901f6127c03c4fe989a612da127c263049e00ca7f3c3dd0d513f961eb86a88c1b18347f1c30b05713f8611582b49fbf1a5c2df8fdd900e1f6e40b87da9fb717947e74fd98cea1a627ebc6770d313f5634c865f06b53f4e18b864e9fa30d241f183cc9f9f08ac18382809f9b13bc7e34fcb862e0b227e4c4f109ea34127e3c4610919) (ReplayFast.packedGroup 6 0xda2900c6190d5147fe07a850ea3fb111c23d51fb8b7a1f5c3f651f98d861aa28fbc61f0cb547d63bb835aa3e7097c1b651f187720dba8f7c6910a7d47b6348839aa3d70f4c8f4c25906dd479e1a5836aa3cb0f4c1b451e38f0a407480451e18d8e0cec21b51df900e1a628eec6c70d51476e2d685ab0065476631980d6933740dc206496792ce266a8ebc5a90b9947561a383d0a39b020c04091cc92cf15a44b351d3876e0dba8e8c8090fd9473e197842ea39b167c30451cb80aa1e9c849905b212a002c13751c9810a03c406b51c78882125423c47e58fca175a8e2c0f52387012c04f47a18dea1e828e0c43b091246fe23491bda23a01a28ddc1d101fe448a8dcc7130de50fc617b84090e0e1d3c1f851b7a23a019a8dac1110f1116062c0855aa367074c0888188a36304540c451af881206e484f51ad83860dcc09b51ab8a6205428b8c61b22e146a62ad818aa34f1b9c03451a5809641e28d1c1cd083608428d0c1cf042142262db9088a33f176c2f0866ea33b16e43374449889219ba8cdc7a908cd41b604082fb20d942c604082fb079642c28ccd06504dd465e838870aa32b0dcc08390e30e3204da8c9c16d0421108e21584230d51464635f86a8a31f126423c518d8ae607d28c5d06504d9462633486a0a1234244138518786960d9a8c2c4cb0f65460e02d81d901ad107e20f86a8a3034364049517f83b605228bec415080945ee00b809ea25f0cbc36d465980b644ba32bc6590cae1aa28bcc0f300920b7483c51778e1604928bac3cb037e05ea7fbc1dd1fed1d0610c82ad0e82091239ac1f501261bd439a517384de004c234439387260e2c3374ff786223fda8b8c5a90c2d4246848846aa2df0244091916d8e1e1bda8b5c71904e545a685581f4a2cf024c2b481f4a2cb0d1c1e64e559caa174472d5163833204928b0c4d508f1457e1ad87710f26102a8aec4d50a15106620c86a8a2b714bc23c51598062116a8abc00708cd4556291813ca2a71ac435450e9827243a40be5151888212028a7c371080945362b1817ca29708a413251498dd601a28a3c4e3228b110423d51438322049286ec03921b945063d484689e77132479d513f81aa101289ec61d05cd44ee2ce8fde85d3138c06b42e585d21a9c17242e1809203c41709139834e027289bc0f120f144d61888404a2631c4c839510f880e1012886c6eb00d9442e3758064a21306d40c98039213d441601c90dd00c9440630e82eaa1f3020416082190ea543c6222866ea1db07043d950eb80920b8c83c50db80ca419c83947418e821d5a847c0ff0a1541ee83d814aa0ff0564839507b8d220e621cfd0ad04d90e5e1cb866b073d1c06380831ea0ef09cc84884688173071405c475385e61d4a37dc07d0df51d1e03e8746a0b3015482c481980aa41fa40bc0dd20f52056041910a90270bd488246cb80ae1b2a405c1b720ed10d602a8434855702041554803899643aa3ffc2f721d91fee17e910e8fe301f486d47ef836e44c23f4c1b722011f9e0db90f08fc7132488447df80fa44323eec2f9211d01a6028806880cb0144032406b80a201aa033c05100cd05ee03f817a84db0154136409580fa0252156c081055905f603f817c82ff01fc0bf446980ae11a2048c07d0121119e02b846688db015c236446b80ae11aa138c05504e109d602a827484e70154139413d80a604f209cc053027104ee029813a826f014c09b44ad810612b2049c07d01250abe04082ae895f020c25747ad90161eb23bec80b0ef91c8640587208faf202c3ee475d902e1d72367c8030d9d1d0640187408e1f200c38747b3902643e2364c8130d911e7640987b28f371e743cd47778f3a1dda3b1c79d0ec507263eb81c88fab1f5c3ea47b18fae1ec23e9c7fb0fdd1f463fd87e68f5f1fec3d747cf8ff61f7a333c8190ccd1f2640c87e88f1f20643f146d98f1e1b623e3c78f0fa51f063c787c08e8b1f443a2473f8fe21f3a39cc7f10e711b3640a86cc8e63205439f46678ffe199a2b7c7c70add1b663e4856e83931cc40e440158db2005236ac6d500291b4e36980148d9f1b3c00a46cd8d9a0052364c6c90029427e0718051213d445e1e581bf05f60fc2871c055222d41ce086805320e542360da908ca033022480c45138112144a80ac08920290b5604482d4896f022c25b40a5810a02927edc05d1fb512e604584b88977022c25d428180ba0a0215ec08905790ad604482b4856f022415b42b981120ae27f0c0891fc10aee04482ba8c1b0224306447b80be11ea0a4c05b0291053e02d814e82a3016c0a8407980b201e204ec0850139028e04280a2829b016c0a6414b80b6052a0c4c08703110636043818c88fb017c23e447f80be11fa23cc05f08f13ff62238ffc8f97011c3e54fcf80ba3f3a3a9c75305594376374870d902a1c3409250d380b607340b18148a13f4374032508d80fe04240c9817aa11316d401947618ff61d8282ac0e5213d1e2602d81cd02c205223aac2f701d2102418e43f580fe06fc1e582fd04360dcc1fa82ae8e2f010c077809e8e03021484640b98eae1d5440188150e2e1c0405c813887eb1d5440a878907e9120602f8480817315e405c472ba1a61caa3c6d0890e9f1f443c6474ba1c61d3a21ac2fd037e0f2c82a83f50e96200c3c5442d886a1a9421647b98f1e1ee2392c8130e49)) (q (ReplayFast.packedGroup 6 0x3d1627e91490f7d010e02180ef00f13c16271847a9e07110c25b4ef381fa106c107472d87960b0c396817b0006003c779472d8e5a41d43ad86f9055600140484ef78aae05fa779c2f3219d3b5602981c50e0d3abe225866e9d4b15647f64e7385f209d2738c1c3027939be0de810d032605548744e6d83de266c34d4e498cde38fe26f8e3b8c1e112c25c4e2f900e38663ed85bc9c2b19cc34a4e138d2219ba704c59f0b79368e1d392109b131a2c1fd928c9343156c8fe853e931717ec2de4915839e489a47fc3c30d8923ee2cf91fb0c0523de1a7836c88af168c301444f889e115c01940a580960292478c3130c9523ae3eb87f691b71a04362c6c50d41234e8fa87e084bf0214044862304be0bb2466c25106dd231e8cc8068914f3e2472982c31f2d224e1638e3c910313c4324455f8116021c2af486f8d021a82416c82d10de49d443a486fa4ea21a6437856510d121367408e73032a37ea41dc8070ee24022064c3c3251e032441d884d24ea224c2b18898909b0cbc42648758ada159c4ab484d90da0f54042808905d60b9430e8623046e21d447f83b7109a234a43ac237076e21d434c88070fb61dc486288cd2502231a43ac65d0cee229c47b90c50bee217e2df88518f9e1dd241dc0c907864a3c042808911b6220433b886d123a20ec40386970bee0cbc48a825505c920ee064888111b6214442f8771107521b61ea808501120cdc943483b87820edc41d88ad10af0d1408e835c90a30f54422c085010e06ba064c3c3251e032446d83c1076e20ec4568345105a217c08e90c306b920b6042808707ae06ba064c3c3251e49f40428089010e0edc06483d724e2109420b882d10ae2144422485791e249d42b188ea90a30edc1eb9271084a105c41680c701160214044802910a221b442b8875058e38341b98e3490eb3b3c1b98f6090af0a04146885690db02140448f7d058e38fa42bc5cf037e0fb442b8e431c76391c6b588150bca390242bc5cf058e00fc6df8f831f02036c8e085e51efd21461db83d724e2109420b882d018e022c044802910a23d347a28f511e9206fc1f68281051a3d4c2e78db1102a17947a7485190a243043bb90c50ad222e2428c08b01120afc00c802904ca45c414283d724e2105c4ae9275134120b615f808b010a00640448029054a21441e58e49105a38ba428c2a5057e022c00c808900523864782882d84ca45c447d884d119903261e0882d0191211670b8ea71e1a3c441b982c71e120a147814835a03a4312416c0c50176082a064c3c1076e0f0c947927d0116022441a885b10ae20b442280c9054a21dc8b88875047e213686190c48193215c06490c32011032641680c9018a02ec0458019011249d4437884d1d5e04c40ab886d1b46150403c484d82aa056c7698d890aae01e476a85410b1d21160458089010e21148b88877054a3a9c73781551de9211642b82bf003200a4043826510ea08fc7368ef302aa3a9241ac3c100320edc15f927d011602140448029010e39fc15288451ce23bdc7048e1302aa214441a917104ca213411f8e14908b0f041db817924ea22ec0bc80191cfe0a9415f808b010a0224014898b108a45c408e8265131208fc73d81951be53bde16182c503363bdc1478ef29ce302140438def05860b14738828f1cd9392616282c11c913d564038771218938660428087058a0b0470c4e2f9c5e0b0c7aa50298b3e16fa7b2c2a51cff02249418f65032a066473f4f65a50602140448df7032638924c5c98b10ed2686045808911e2261c7b289a09e8b3d3475f83731e893e2e33e90289ecb0a942558f8b1da60dcc7b2528f8116021c4d68563251d4a462cf82a509561822782c0850112021c70a8f0305863c12947c561131d4a3636086baa4ff0f6493f528b8dbe1922944c61d200d4a1e31082eaa50b0a941e886050f0f1f4c3c35283810a02240438e171dea066c73751c1899a47024c5c17913154a062cf85f70b7d49fe12882eca4fb031401381510a8a052293cc67724f149ee3c1877aa4f30ddc371c6990dc6204293bc21b0d9149d604580870ac1436601b806721b21f7a939c67706920f8c81a5271810a021c0d64e218336064c710526f846208cc337526d81020bcc38340a181420f7404f526b8202143a934c055042e1b22933c10d0f4549962ae84bca4c7020c26787b2a4c303cc1699078a4bf07540c4525d81fa496e0e780d6a4b303f40e880d6a4af138c23f42d185fe0b4492ac2250569494e0e7922aa4a3106c202524f9ca600f474e524d881a3f563c987950ee220247ea524b808a01e266dc5fb0bee336a924c5f10bea17b466b52478b3e3f7a922c5f7248717147eecfdd0d2d49062cf85c2a47f3f3c14d523d8cee1a5291dc64b24731b7c406523793363f5a8dbd1b708cd48d607f80f11c0546f62648487237a11aa919c0370982024a918c5570959433e1618091219e435a917c5e5050148b60de810d02f548ae1818404a453442c37b522781120c2406b522581ca0192911c107021a37ba910c1150efd487e36686e88f47014c3d1521d809a00ca90dc0f702d601e290cc5b1242f1a3c337521585e6086416082aca427074c0888150a3fb136c8fe5085836e421409d52118696483e1ed8368a41b07541848404a4170b7c904c0f320f1481e80e8794a40b16742df52038772) (q (ReplayFast.packedGroup 6 0x425400481389de74a046ee4eeb90aa1a64824869b0ce2213c2fd92269d534a046f44e998b4e17323d8c7b1101d205e03f88169ccb0bf4888487b8ad621ea727c865251e4772714c4890a163a8a6efc77106c1219606580bd232521060b6928e9053120c94047b7801a11b232bc657053d1c0602f88290f6e3a643db805f105201646e6805b1dba01747b584ef09ee13d406581570072041c43286e70dd21bbc38986f520be1db48d68f9f1bbe393c380884102e2450c77948419052016402f87b71b9a016c76e815710811c0602f805d1ed602f400b8f9305ea1c026efc05900be373401c80cb0046024c3ef819103360afc79990151de63e141618f9290cb016402f8dcd0072016c76e815700c91ede41484e909de13dc06780cb00be016c6ef92a1256a054c7148e651dd600e42c788650aa600440848ea90ab21edc7734e299052377c245805f1c523a823dbc4ad22161eda77dc0bd22f538a608388649217066c80948659bbe00e49508483026613d42778829256a054c2458865004a005c4b6845b0d7e4aca432c04f12e6254c411869b0cea201c40287712042149c28b886503220f741ed81251116242c45a870b218a08e43644e1d9c3a3bec0cc8e289c3b066c0c98e1ca56f1c4c09b52b5a542120c0998550a5671aa430f896ca5434a846ef848b1052017c02d92b302ae3bb2959c8291bbe122c02f8ea0a563055c74152af8b3e4aae717869aa54315144204ddf89de20a402c805f1bbe208c02e8db900b6363c27484f7009e4a840a9816d1afa36a408381b7255e41f41b992aaa55f017402f80591b720bf4955c6b91ba94a8602f882900b201746dc805b1b1e13a427b84830266032c05e85510a36165c6d4820b0422105c6ea81c306e60bf43fd8d9b034235bc6be807d020e429a6ecc2171f0120a627a882909de25b2414c487090a13a427b80591ba61afc09992a11052016424284870a8a120c94392ad1b06041c28d805d1b7a1aa4947928d036e055440d82fd1bb14a1e01280170c3e116a414c059090a01742438dbd255a120c2a8815302da360c9468107036e18b44148dd98d723762414c04f06e60bf483e881b08c220a2941c0cf004a2092933c43b0959365e0de92669aeb0f941e6489f913e235411f89b290cb15ac4324d678b3a16f241dc83b0d3535966b28d771ac606546ba4d659aca359c0cc8d969acb066c0c98d64a3eb08fc2e2516d819602f40a982111d01404e049916d0249209630c84b890371e8c4128545103504ce2a181329d6b017c02c8dcd090a374a46ec05f00b2360c2428d7c826747d446e901302651b2e1d991fa82674a1c46e80cb253a02f48fa8153042204cc94180e700be017402d8ebb1d7a3adc75684c90ba21b2c8df8eb504dd46fe0098005237d3ad617e86b91d694a1e46e80cb253a02f48fa81530422016c02c928725063612943c8dd23ea404e80981310a92250a809c8dd0cfe404c1d9854911c14a0e2a4928691bb032c94e80bd23ea054c10881330cfe404c955928d25064ab409883b311b94ab602f805b00b236542428d8ea557017c02d848b090e3bb40ac8f3ea51b017c02c8daf090a36a28fad1fb078a47ec09992ab09064a7406580bd108e084494d862d0a8647d4950805f0766165c946848b1e7d4aae8fd83c52553152441f52a787aa0cdc21b52a5908e210627788409d03016c02c8e808f431e8404952a38c46401a362c685075e1b12950c05f00b237ac7e0848b1bbd37ae24384851bd54a7e31186a8a53b19fc47f529b908e13d4429426ba1e61b9c13587b2a2bf0d148af529991a64812740ce631d0235ec02d8059252f05546c64e8180b6398c02c8da49cc73a040ac815b1cc53a0674081571d651c6613a871902794a566c881551afd4a4e30d84b8a51f032c05e821107ae082a940c0cf017a142a6c0c05b00b2364c6c08dac9b4f0f0c1084d8182aa3602099c54d026624ee42389298ad22102099cda7026647ec1d9867f11fe237449481ef019e02f402f805b00b2150c2a48979128e04c46c88d8f0a22118449bc62d133124a633f91fb11fe0ecc6d388dd026624ec49b805f00b601642a18549125224840989280927747ec33f88ff0766369c46e90cf0c5a24cc49d80cf017a016c2a185491252248428881310bf23bc246ec8ed03de23726d3c1330196153405e867f23f623fc10883b3019e017c02e80591b4236bc6d58da90ba2369c47c862d0a9214426d3c67f0a9a032c05e88ff042204cc02c8dad00ba368402d8da71b094a3602c805d1b42016c6c288371b4f0dcc35c8da6a1d349a487487b2a50f251c41f81ef1241399e0ac815b1ccd04ce2a680bd0cfe47ec47f83b3019e150c2a4850b02654a0e4bc81ef125104ce06580bd0422016c9418133128e20fc49088e1128607bc0988eb8a507017402d8fc51ef23bc47a18159106e0dcc35c8fb88267032c05e821100be016c2448ee91e7a038c0ac8847107a20dc4218e9f03d204cc88250bba1760192940c4611b1d489e867884aa3f719fc80951f5909e20fc2308842a333017402d834b0739452602d80591dbe373c0ac8f34a1d30fa41ba50cf80be0174861c5a70bd1430602e805b07f60e5a81ac6ed0f4a121c233800700cd3e0617a90589efb1b2c1374f61837a06fc81a4f51a06210327a6c11503553d2629a81670295) (ReplayFast.packedGroup 6 0xe7c24182691d6a0c7c46e80cf017a0164494842702ae366c6b8871b1b6a142c6d54db58906017402c92811b7617444dc85fd136e4a1c727471b8906009400b871b08b535c634e84830a8604cc2918d7112fa366c2fc85ef130218b44bf4d9b80b23aa26b8c0cf017a017402c90cf0a1625fc6f485d11b75109e134831f084e150c7cc8132884f09a4494839f0906017c02d88470aa23bac40787d50b3215c421349299ae223740aa8269125135c646e815504d2211a38dc687219d0e7e13488dd073e055438d88468e6b00f439a439f863e1214243848304d23ad41cf928d017a01640128017251e35bc22d86a90c4641e46b947018e9209b222fc74904dd0e7e18f826911ba3ad401e845f0906009400b870110ca4a3c6b784250d524a9422d80e1090a121c02e8059009e172c6de8de51b9236d4260839e8e03121c946445f8906117c18f8eb504d2121c38086a9251a35be21488648e03121c947928c88bf033c01280172526116a1cfc21705ea025422f86f7025a0e7a134c54504d1123e36e869a84d30c7c46e8eb51ade1c04134816d251a237418f8eb51ade1c04134871b12f211844cc848f09e2256631689a2891f0c7c46e8eb51ade1c04134871b12b109a62418025002e116c0b68153020e017402c804f091e01f401e88291bc636ec6d584cd087606dc0cd80dd024a366c38587130d9209a43f7448f89064a04247481b8aa6163a247c16d02a6041c02e80591bc636ec6d58d71099a10ec0db881b1b8e123c09c871d0f5211b42e88de8891f05b402c8dab036e01746dd8153002e146c2918de7091e375c93091951b85206e0db80591bc61334041805d1b76054c083804f01d20bd481b907d0a36148c1b98de71bae123e06780cb017a005c2c786b10ac241e4247929e8e0335bc75a816d02a62374083831f0906033c05e805d00b2009400b9281096e12e42a287011b7636ac0db90dd1b8e435c17a80e91ae241e404f83dd035615646f384d10a46206a86ec0170906009422d80cf097216a430d90131d691c0618f90dd12b2254c2918700a1bb13bc2788979134611843138998a1af00f42a981071b5606dc0cd81250e161c4c3928f7702fa379c2ac8d9ca06f06dc07487a29f6f435c3ad926c9f370dc49064d9b820e1ecc8bb4d6f90520c7c46e80391d6a05b40a98f9b01c6366c0328039020e35ba6cdc48709123974071803900ca066c6cd4f9b890e12247a14eb59f3601644148eb51b9d3e6e18f8489090e120c06780bd0a163ec27ccc52310853dde0e287b18a4604e218fc31f00be1ec424180cf017a3ea4245850b1f491c36083870d0e293dd681b869a9adf1ba482f80bd002e450c04f47b18906237418f87b1250235ba779c417080935be7798d6f02ae3dd420b88649eeb35bc02f805d1eea3ddc7df8f9b1f6e0bd407391109eeb017c02e848b1eea3e647da82f501ca44426b7c05f00b635ba84fc317081d404e14785cc9df7069c3544ef3884a21923d8c31f00be1ec479f805f0906033c05e848b0a163cf26e0c1c31cc935be774848b1dd91ec66e0871b063e122c6b788dd01c600e43d88e5980be016c7764ddb836e427a6e0cd6f10520c7c46e805b00be3ba4083815b01c644126cdc10702b643726b7c82911ba032c02f80210322064c6b781891e4135be46e8191063e122c0cd805f1df639623d8c1b725851b9633a86e50a4d123e0658021034a062218fc05900be016c6c788dd1b9a123c6cd8da9036e041c0aa813921061cdc24192811bba03ac38d81f50322066c18f8d6e8e371654380431f81d6016402f805b1b1e06dc083815502721c6c3b6900100ba36e405e804f002e02743d88dc1063e0b4c27a84eb1b8a209c17a87048f6303ac02c805f00b6363c0db810702aa04e4841873700ba36e4065802101020be43d184e90f6207d218fc0bd002e027415f805d00be01646dc82d31b8a0bd4074831e9b4f066c6d34dd58102086c3664da781ba024a6cdc05f00b2016c6c7810709063bcc432805900be016c6c784171baa070c02e8db9084a371417a83731b4e03b46ed90a70ff601f46cd81a11add376e0b6805900be13a426384eb1bb6268c9418e4e9b4f05b406580bd0415242e01e91628f63064c950473583361cd2292c03d01ba242a247c82900b2017c46e8dcd1b4e0f1402c805f1bba23746e68da700b6363c0b68da90f621654292848f13511ec60998701135219d4247c7b11346404c24747b18bfa123e34a87b1091d369e28d805900be016c6c78483019602f42a88133250237749648da71b514b260aa8595108d4b1e2e882f501d2472c236800d00263e02962c3730fcd4b0e0ac916900c902561638094a217203434d4e298af61f1c38e48dd8906033c05e910b1c52016424188dc884f1a2429f441f884e107a36bc6d70a01442e02f88291d3e017c02c910b1af94b0610b826ca57f068404f52bd854a3f4295dc66b0a7d4ae607282f50f661e8c373800300c94ad610d9058a56721442e2509785f2425a888c1c322214a860c48d9a8e8f1cc43b3445f85ea085c1638747012a117c37b90ad04dd489e33b90a12055477630982bca3274024487517b900e1dc4815510b89163a82809c5f5126d38a62438e28843f1564781421d843e08743334f9f8ba63e4e34a86671009237694088dd1afd3cce3d290932002)))) (q (q (ReplayFast.packedGroup 6 0x4f262fb937ca2171f3c88553c785824ed296fd2df27693ede1798fb6a3bf19dc8ef53c58c660cb49a980d687530ea41b453c38e0a1cfc2bd53c18a922e1a9dfc6bd24ba4ec42c753bd82e606aa46dc3c311b54eee2b48b28a7730c5c9c053b78f26427a9dac59f0c094ece3b187e090a34c044289028a237446c3275207862e3f4c9cc840a86bb40e4903835c8e3f1dc438f53b18d7a139492e53af89ba163a174c05f05d14eb62b48d08a75715a465753a9878a47ea9d3c1ef13c14e96878845aa7470efc8fd53a1889212029cfc6250d514e76672813117c94e6e27a8eb4a7331b7c3cb539781a6142a9cac4e50b1d4e4e1de920ea72344dc9c7c04b035d4e361e286a0a7170c5c325538982da06aa3f9c78f0fe54e1e26e84b8a68b05cc9a2538584f217a29c1c61f1d314e060f7840ea26f06ac89b81aea6ff011c14d52178b4e485a9bec3170db94dee1a2867706e94de60a58396a6ef09a49bac93f0ad2251a9b9c4dd22854dc627984f5170540be81791a5035d4dbe2d1860496cb19dc33a8b64973715a45cd536b8ad22e72539d36b14e54db60e781aa971717f45c5536b8ad2158c5c9536988a615429b3c4e51fe949c605d80c5042249c29b2c0c30b1d4d8e2b48a1aa6c306ac0d780f104214d7e2b4856317c54d7633a867717e54186092906103e9464630f9190a6b715a468c53598ad2345a9abc2850d414d562b48cf8a6a70814219535186860d6a9a7c61f23f14a2e40684f10bfa4a2a9a6c5e92697138c23c534996821594595534797f615945f2534583be06aa9a1c5fd1d69337e22184ba99ab337c2fb85fd19a9337e6ac85fb19bd1f0e3e18360a3eb08fc2fb924523ea197c4695341829214fa99ed33d267f15a42b18cf6a67b34bc2b28d00959f4cf42b58acea67b34bc2b38ad8a66f4cdc56c5335a6724cd299dc56919654ce62b593378ad22b0299acd010ada2b62541c56b150534ce2b4856319e533ee67d85650ac6341267dcd330ad233ea999c68f0b6619ba569cad31a66159c56e4ad38ac615ac5694a73972a15945d14a7194e229cc2b38ba294e3158c2b58a70a663301c2b18bfc98f331e463d8565191d31e62b1856918f12a7667e85651a552a6e54d856315394cbe3eb85c2a65b16b412585cca6571a3433753298cbe4b0a993d323264b2b142b48adca64715b42b58d04957b4c8c2b4856b15792a5e54b8c7b0ada2a7254bc5690ad62a5a991ccfd0ada2b52990d321172a15b453953218ad215ac53746dd8dba1a5a98fcfdd1c114c7610181b0959f158c56751df868a20048ef531b8a46381298cc4610bea1a6440687d10ba942f62ce867321794c5e1a2867b0ccd4c5619e865aa6270cec2175311860a196a987c68f07394c360688208a61708fc863d0c71fad42fe1a290bea6131b0c983432b867a0caa983c6850ff14c1646985c2a60708fc980c34506b54bfe024809ea5f30d1497c52fd86260b9a97dc33325dd4be611b835aa5ef0a8438b82eea5eb137c25c52f38666196a978c44709b612e2977c25505cd4bb61348946a18f0d1486352eba39611a2974c6890cdd4b9e0f481e514754a4e1ea92929bbf377c34c47c38f861a6a972c7d724814a069408a9e93a307a44e852e38bee17e467052e187560e5a96fc7ed0fae382296ec3e3246d4b6e35e925c92a309a44a8492184d2248296cc17303594b5e189840ea5ab437c34c52d38f921fca968c1fb01ad40b68169164a59f137c18592ce846708cc11285cca59f0af401884bc9fdf19cc7f78456a59b17c470a52cb8bfa1a52964c0ff0a214b0e863869aa55b17dc32552a790121a6a7bacf75081d377e6ef8806a54b034410852a1a3aa40b4862529988c21752949c32f05dd45ee8bd8fd6a51f072c06b528d8bea3502842c053210922ce13488b2a50f09542e6528183ce2822431c26910c549b611583070579497633f86baa4930f8421951bd8bd64a627a2c0e71e891cb617b872ca357076c8d5506d837e41b2858c1bf21611bee02a86fa8ea702043a9439f8bda0e7a39ac0dd0e6940d60739034a347039c8de519583864652485c0fd23450256084890a807f00fc04a4dd580aa375277bc1c11ded336e2f68cdaa45f0c0c92e510982b64422155c2fb0555200e07588028fff03a43ff47f1806e1fc26d3c03d1b4d489636392a6a4070f4c90152058bd648128f5c30f245d028607a80a0a3af187c8eb51bf876e47aa3f7c0530fdd1f7e06d87dea3430c2416a425f87b2097a80cc61120313f861838fe0a2ef21c48b1c56d12b545860248264a287110c25c51399226444603f808123a9441627290dd8616035a86bc23f059922fe270852f238d22de45b8569117d40de07891389fdf474434c4f998d1e0e747c9c66d0bd13df62d4861b0b993bae0ac8e649d6b193c754d2390d3539ce0728dc29c9f419c0334e2f882e46826e4c0f50145371e16087549b8746fc7be4dbd843639ca6ddc5830ab9355e2fc85f30bfa355a66ec5eb0bf217dc66e4cd399b249246694db58b8a23ac3254d9b842e0bf41364d718b6600ca494c44122c1144e115851291bb044485b48298072489238dc2230501109e17b80ed0c8e3fba1cfc6730b3a38bc34b431f8b3a17b47c9426980b60164134831f0906033c05e839f084e142c6c8442784d24ab21cfc05b090e12244148ef084d3) (ReplayFast.packedGroup 6 0x5249bc5d323bd23f647e84f311c921662b58858925b033c066860b0c8507ce07181f32156019a487c9bf09e625ca476c32f052d22f606580210d520f5c0c448b58ad225ca432c2690a824dd2423c56911691f0e344805f00b61b8a2e0c269128e17042a089788dc7160c29f45c1a94a26a402e80590cea17043e189990dc622f443288ed0262211c1de829f053a0c4c12c8993121e268c2fb92ad24721a5a487c7c3126d219634783a523311b8e3e1899910ca23b42e094a5135219d402f805d28be52843718e5907c2211c1d5892d0d3235bc40890450f36055420648959ed6209e2918f708f8717043e1882711d91f0ea5289a904d2251c4878f991cbe52944d483b1108e0eac1d288bd04d2251c05e80cb0422170402e80591d8e1f0c11b829b06662254229823f13253e6672f94a513520ec44238fd9100e1dc41d583a5117a02f406582110b8201644d185f123263b1e0ab81551b5d397e02e8059053a08dca5289a91cbe42f44c94e5f88a64bb272cc05d00b619b4334839c9b0f0d1c333495986961a2c1ce48658b82209e0988865108d17062e0882713311706a5289a90b8209a44a3890f8bda469a413c687104e1702432c2690a96251a413d4a51352433c4c985f712b11b8e02f805d00b60ec47cc45c184d2251c2a588650b820d2448745c19b0e266472c84630dc6174ca528847135219d434a880f0dc2201c3ed8269128e016c40085191d8e170424e8ef08b8309a44a388271cbe3b2c2e091a788a6264a765c03b24d2469a763c05b00b2365272fc0e701d6057a6c3d4a5135219d434a88070fb61a1c02e805f219e17a44c9899d8b3616f2432d4a5135219d402f805d11da21944cc868f28be433c2d78993263e26726b7c347121d2196a5289a904d2251c229839f13252106a4988068dc7017402d8ec9108252944d4867507620ef447686e31179210602d805900ba361ca52851b002e008c42385511d92397c0ad8ead1ade219442083b7084a1aa4763849d08a63b3414d8ecb04ca191c31089a29cbf017402d8e5ea43f487c03446e3868a1b8c1bc54a584d215244a354a386920f8c1ba54a180be017402d949f8d1e517c33683a0a93b0c2ca4dd26f057940d62649034a92f0554a4b549987b60dba967c613259d00fe06f803ea4bb1af492e54598c465162135c05504d541f6029907c9ec306d47b043f183720fc205cc05301713cce0298f32a92f06dca1e54958e9a1bb4032800504dd46de0ac9035090e40043f48011000646da6cbc07f1b2d40f6022903ca4bb0c4492e54938fb61712a48d32d089d523e1ec86a8a91b0d3c1b4548b81fe42e2a44c2370b89521e30f85cc9337266c34b5485823a41128ecc63123b1520e1829258a9030ffc1fe80d6a8ff1a9432d547d828a0e72a3dc39b050a0e82a3cccc70ac633429f9c087010a02ec06293f2a8ef04fc1ce547587c6102aa39c68f04fe4d3290dd21b036151c6a1f85608e5b037c3964d8b82b605546c5546f8352484c0b8546d85120e82a35c39705061734a34c66d0cd20e6aa33c2770469519639386e8a8c7178c33754618ab615842c081d701ad517e34785e8a8bb22cc4a88269218e2382a2dc0fb053d507622c941ca8b316b412685cca8af08cc15e52a581824a92a2ac1cb0efd514e93a8fff006550e60e781a8864f0bb417783270579098e1319438a52f0f6c0d84e6386964862164c2a5059136967ae8e53058a3e226bdce631b4a4a5c6bd4f7b8582102a61acc351892159461b4c358ac615a461a4f4b8d4a06c2449cf7b11263d2aa1fc08b287d5146a0b8e12a89f06142ae544d85fe0ae2a25c2ff0569512615283cca72f02fc9cb544783a6052aa22c2250575510e0e98111029151060ea877ea87f110c019543d820e04e2a1dc30905791dce3b9835aa1cb0bec872543987b650a2872c3cb21c950de270847aa86b06040d581cd022d50ce2918d96a86316a430f8617044a18aa83dd07b072d3ffe0c28fff285f4e1c2b04fff8ab6157425c81851ffd50b60c1855ca857506432d5429a83e0da2a13c68f282e19baa12c03900cd508e220941e9f8346ac0b84deb9f8237ac7e25421890a122c6e6462b8c2e18ac15a541f869a0d3c019541d87b61144a08541786a2505aa0dc37f0cdd506626c850aa82f0d4c019541589ae142a95cc05525714fde9fb9360a82706142b0541191ee0db41a68032a81f06840888170a81b06040fd81a8a8171a44a04c3530cdd501e0d881af03f61dfa9a8c77126a1412e348904aa80b050c1cb4fc789e23f1aa01c3550cdd50060c18560a7ff051c8f753fd8d0a4fe29fdc0c301a608429fcc35307314b4610092d0a7ef07440d553f5868e0d145df53f3842206a2858c21b21612e765ce84ef17194fc63ed8e08a5674acc1ad53ef9632159458e4cc59966159466253ed8b3e262a9f5d21303554fa607a91a4a7cf15945a553e5853e492c14c4d5f8bde357a9f1c677263d4f8611f93dfa586198c88553b3a7660b3a9eec23f11a54eee2b48b96a70b158c9dd50e5821243926b8c5b11ae116ce2d99384a7b712ac5ca53d9a66600ca885d10b0b7d4c4e363931291a7234c92053d7862e3f4c2cb840e8faf1f5c80e835b0cc6170a9eac1ef02623aca9e9c6890aa14f46124825700654f3e347827f0b6211c42f453cd878247829e5d0d109f9)) (q (ReplayFast.packedGroup 6 0x2c642fe8b330bea18b459748e9846e431a45ac8b51651233e0268264915f22bc59591fb119e0ecc57948cf8a9a276c8fd836715ce19f409883c3161e233c1f18afe919f0d148199038915f150c5934367915e2cd41b38b2d11d21b0c59985f9119d23a64578b3506ce2cb41df86a10d022cbc2f788cf8a922c621b3c3bf04b2233c1b386a70d4a46242e648cf8cd619b435086a30b9922be45788ce91cb0ef446148af915e09649c18b33119317f446448cf919e2cba46ac2590b4e0d9c35385cc8b6316c423a85e8919f17b42fa8b2d1193114c58c48c384b20daa45ac563165522be59685f70c5a2cca454c55d0ac2112c9c348a389e2192447585bc87530d2c1d4489f83fe211e1fc842c90430f4c410483d896a156a411c3a3207d20861d19186903f03b42659052903b0134a1f48138b06156a3f9c2f51ce51fbe21182088f23072c0c4472180a2440a330c0390212064c071817d28ca019a093d05f024d174e07d805903ba448a2b9c4cd0876119a20ec109036a05f2209c41d08261aa2231c1c522a910fe25180fb28290fae0ad81591cc10f9630e85a9250d08761d690c08393264c3c9413380b601644aa404f8fe6175200ac5d3002a013c0998549116504ce3f781310d7a072409985710d760f842e085730cfa09a41a283770ef61e0c2a489450aba05cc4a38908809f00541b8804f106621547ec88070ee208741e39301046e017402c829c843b013c42a8fd9100e1f6c4198551002a072402f805d08a60874425859b0b3a17a4427421d88a6212c2de930b0bee20bc42981e18c42401a027c551002a19f40e48131009e078446a8fd9100e20143ed877920420f942b890170cc2114c461821d0b790f9636086bb07c222a41a4837686b30394034421d8bee17b4467862d1191078600a804f0aa207241a281e108a626cc1ac821d26090d6602f805d0b3616742f489b8843b017402c8237113e07b6197829a83c300541a2804f0d8204c42a8867d04d207242e08fd924f2201440783e10ef2408437087d50d760de42b882fd202e14b428c8517093a07840af859901ce15a486388231d950786134805b00b207840f6904502b636446ca84c90ba24baa027c37111c9005606580bd002a15c4099804f042224ec4d4893b002a15c409985c1009e0724293884700ba016c02c88b503de3f6433a880710224b543b8879b062640e41f083a1068620841ad404f809e0eac860404f925a170200ac1c90b82008401183eb0ae600546c488e906aa39242ad401587d617042c985c103920fac49d80bd019608441f2821d1242240c02785490029013e02f805b00b236142918da8802b248440f85c1017a032c10889790aea09a402f805b009e24f47ec8675107a201c0ab84530ee23adc49990c50a3a08ec00a421d87d602f406582111276017c02c8d8107d602f4065821100be016c75b851d0a4201646c28eb30b82072449d83e512f215d4134804f102640e43ca87910e4208740ae811f02320d6403486e720e209b413880b108c6487a1acc05b043a01646c2805f1d6e013c05580a701ca09b47588749051e1b34755843f06b2199a409c05900b602f406582111b0a017c75b82690392033c1f082fd0d761afc2bb8dc301ce143c75c45778ba23af21f2c5750aee09a402f805d00b6016440e88a3115e07bc45489791b263adc6c289250a421474206840f07c20f9440980e525b60e846e188d506863e7a6c9c1ef00be01646c0c5231adf4ac46d4497980be017402d8ead0a463ca2492c8b30f2a20247ec854911a920f633a90468fdf09a495443eb84d2170406580bd00b60164099892510aa20cc41b86751fb236244038805042220f441c877120420fac82390c50ad636e402081250e161c4438986ed00ce36b43f78d92929b0f9420549258b8224b406580bd1b120844492493787ae268a2e9c5d30b81249602d8d81124a3a1c0ac8e68924b055c0ad8eba917b158c2e045918ad617020e4c1c90b2219fc4c1854112a1164645e81c90b22170406580bd00b619fc3458901124a215410883c727a9249633f81c90a9625422c8c67f1279072645e81c90b2220f4349868b11cb0f1c8b64591917a35bc0e4c5c10392164c2e085690b221a2c4724591839217042c886710d3220443cd840d04d20dc41f189090d2622f406580bd0a9608441e3849d1e69208611b829a83931a2c0e445278ad224920e4c6870b8219c434c880f1ba215ac4bc880520421de4403877104d224dc0a98e59116623844a68821068a4c048228db90392149c1f5c8110f36203c3ea81f10b3203b420741c983c604d41f58f61039136e608385190a51149e020826900be017402c804f024a1c2c38886ed00ce397c2938db90a2e49a272fc46508c643a272cc54b126d374649b88bd1adf152c4904979926e1a244bc49378d2622f449b868b078e45b43448842926f1a2c34988bd078e02f406582110d0e35bc41986b3126d35be34989a9878e3a0249bc05f00ba016c02c8ee11f4e3dc46e88f370a3e05644278937106d268e36392009333184c25c49938f06251a4aac20302e122f635988bc925b15a447248bd8b821a1c36089550ab6157445e9283125925562b1856912a925e6134854b1285254e1a29484928f0d1c1e745d38ad2254a00ac771068e43148048801007604642e9843f2282) (q (ReplayFast.packedGroup 6 0x14ce299866e8a7314e482650a98aba3fb2760c71b0541383e07190a89c17382c16282c11c1d382e70582c31d814a5e29e866ea4ff505c8f6518d8bca138c8a890ff8d7e2eda86cc2f70e4143460ac813a9d2f020474b47438e221d0a811c0db21b139fe0de900120ea1ce409c918d02f9385e86884fe94f71e8c79989898022119a4c3cbe10ada29ea49cca110ad2284a495c10d0dee1bcc37c90830e4a1ce483990ff02f5249e1258f7c910b4e0c140829a90c321844424919874e479a44ec2a5062e40ea43cc085010e06a443c889d1cfd241e7eb90231fa1218643089391256249c4838179854a05e245dc085011249fa0bcc08b010a0224043808f1c86385c2558179123121a6042927510ea22ec94b886892bb25942b2898892af49d44c3895d0ac6255a4c3c5650ad2261a45dc8bb0aca22e2a64c3db10894406042808922013a5e17d907c9d1b0b141618e8c9c4f0a9481d4e1d82ae3a5a0bbc5430b1d05d60ba817720d536ce152891e9adb05bc03c4d6b9c3a389a6b4cd6b1b6635a41608d6c9b670b0c1628db2a98f169c34385e8a98b031c062882d08093e4e3358f92a98706540fa51cf8056006422d4dbf8a92116a6d8c68f123926ee1ea91ce923b09fc2f4866d073103261d580c8913b22744dd82a5123935ae6b58db1058e36faa60c031005e0d52a5fc251293152f631091f8a9770f5c8c854b987a623daa5bc5fb0cea4c7aa5ac5611b16156a545d4b5189215ac54554b58ace158c5464a9b953615ac2b38c8ea96715a42b68a8ca96302240459170a95f0bb4079809ea95b0f6412882e6914717e445154ab851605c2a54c0f72495529e13385d6a94b17dc2f88a44a927041c0e28138a90b15647fa4271842e09c2850c67721424c02a41c66306b551d609a8a3ca8e701ac88ed11d0ae5143607a84d30a19417682e85bca8cb085ca2fc2f504dd1e86070857309821e82a23c0fd05dd4f56112881ca6eb13047a2499b8cee266a982c149005a0a0297ec5070cb54bb634783a0a5d714fc2a08f04a5630d1c15283d0a55741846c4528389be450a8efcf731dc60dcc7d14135826a477a91cc3e31fa2102c15192fc9e0317dc95541359e0228ec3168a41026a48e452141358c5a29047808a3b026a17e42a48a12826b477c4fe9283077e27b446d8a070d7a4c1c4fa862d14823c0409a8a3aa553126c23c4135868a214411d859f07c6173c42485490a86284c5158e190cfa1dec3c987f506ee528c2058649026a0c5418d84eb20b14a0e94191fb14854a662978ffca5074a0c8ef52878d820f541fd91cea5073c0451d862d148248e62fb92aea3bf18d451f5159803a45628c4c0e521e53f7e11b8fde9e03114c780862d1482287c50984f123be17f452186bd11b64c1c50389f50c9a1ff43cd9188a3bf3c0450f862d1482284c27885091f3a169c90f89df0c6a27f4a268a3f054a3e42780cf010c5a29042d39239140e1a1c47f8a430bfa477a780cf0123bf114c5094f018b4e18b45209239140e1b0434391df0fee202450f88ff14863c042b689cb24d30f5c91ec5cb0d513c061898f01247a27d291cc31713be487e12a86230b99477e3168a1f110229028d3c4f10c9d4626a3a89fca0c31394a414bb78d12163435d407785320a6c03b83c696ef17cc94c474781ca1d1a576caed16ee0a945db474781d203b46d5424381ca0bcc10c803b05820c743a3824292f30394323897883ef16540fb4ebb9d7643ca77cc107036e418270dd1891df2386a8c9c56d007d461e1d29186814306a405081aaa313066c70d515585fa09ca8a0c2f52247174449050778ba20bf483b51038d1a16cc2d88032a1ef184c15b50e981b601a286ac643217f139435d50ab86160af2829c4d508fd40ee7e883e320753c061d58e8384fe0a6273ac6c129021aea295c6650a55389e6ff8e83032a39d270dce270326386a77cc1991df139e67448e07032a39e24dac19b03323c0246bc9b5114208fc46b50458076019a819c0370121297e2b28a5ea02f043409c4fa7821a05f27cfd26f0569087e26e821e9f333a8c2438ea09e6f137478141f3836e05640f94f2982b239aa770c2c305e60c72765d26f20293aee87b831c9d6717446e14e87892624a2739c03700cd2f4633b867517a139a626991429cc306246c0c01b1b01397e017801b0c36116a72cc349079d362e0eb81889af3076c0a743eb87d6362c6bc4dd59d0220aa6e8c04d006611444674dad810201fc70b445f85f2117a6c9c34527b93606017845a95432a6422d43f59bfa37b46f78df507ea37da54cc031005e0d548784a7d94fa159453c4a05836e435409b49a982aa37ea4c9c08105e60b04829497985e60c824aacad7139e07bc550493da6c207340d5493b8222511a499c0f7042124b60a7814d017e006c03c492589b6111c2404921a39611a4484c00d00264162475c8eb03de07a44e448eb940a079c54c48c98ac24dcc2ae48b580a601541bc445f9baa117a457d0830d9e145ca1e488b83b2053a1b3c8af166a0d9c59985f711922cb21b3c8af166a23ac593867506ce2b9c4458b190bf617d45968b2f0b4e4e0c11b90bf15e61144a39488f861e1c6a445c8af166a222c59785ed08a62cb2445c687116a222c447844d08aa2cac2b5849514b616cc01986271ffd240e10183d7279923ae2a088af166a) (ReplayFast.packedGroup 6 0x37ec1c282851be600ec0e98def00fe0a246fc81d91bfa0bdc0ed8e0501c606cc06980bf0b2a380c2bc8dc70ffe37dc3228fcf1fb614442e78dff0906134436845798ed21bac0348483272d008ea97802307d303a4072831da9c637c2011d53b036603446fd828d050a358c7038df300a21c6ca9a86ef1c0a1db40118dfd05ee498c700831d1bda07346f88dc70eaa37dc15f822b21ed0c766fd828d004637f417b8d630e361bbc3b68e072a6a3814375805129b60a146f9953b0e4a1c4c3c68df103960fa4911831d1eee0b046ff8fdb1bed008ea9d871329b606cc0ec81d50f6237b49118dff0272008c8f543e9836607340e581cf2a5a37b46f792231bfa0fa41f1813900fe05fc2bc90948f6306cc0ec81d503ba37b491187b11c0954ee37395310e37381ca9794db01a2039403690f3091237cc6ff85e50e35536ea678df329b654baa96c1cd039637b48398deea9b7545c6b1803b06e2039403286e70e2654b46fd83851c0e37b486d878d29b637baa96c1cf03b207546f8952d1bd954e6a6b8dfcaa6f132c390553583b607740e88ded0f1a37c2a99c52308d554c6a8b8d62aa5f54a46fc478daa521e32a96d07f1bdd1e366b18dfd036603446fc82f71d760dc43c64ebb9ac637f420482f701c6533c6f9803b1d760afc1608df704563f6c7e782b71bfe173c30991c11c0154ae8798df2aa530a246fd478d81c610243c683f2aa4f146c8e38dfeaa4b146c8e3531b81ce1c82011c22b1bee088c6f98029004654942f29045263637faa92c51b0062547c9d08dfeaa3f138c240422d85e637e4822822c8157122405b80ab05e201744ab843b2a3e173c7e782810e3637dc0168df305e600ec6fc80690dce1e7c233851b2a4237b4291822d2a473fdc702552183b20542a8fc0ab238200eca84511585ee37e408084d922295476279856d03e9546e07e8658aa330c3c2718642aa2f0a346fd516ba2d604eaa8ac3cb02fd09d60e1805306e61c6484a90a7215a003c13a47198012002c38c4f818102086c7c055138a5e3812a7ccded23470e3c6fe5045810217946ff80571c0e036406180bf018202ec8228d6301f603dca818e031be237e4264864705e60b0482881bb29f23812822c5e51bfe381c2e780d9018600ec244806923821b9c70090af208a37e490a85ff228541160808e03208a1324868c5e51bfd411607e8df10202380c06c80bf0076173c04085e51bfe468c28d904505f637f42ee85e321a237b49d0c5232a2143461c7815120cb044c337504580a2202c3d98ded036a06e46f78dfd071e484a29cd06500d108b607c8d63007603f46f881011c06036406081b702b2544c6fa822d098e132429c8e011bfe0a0449283710a36019483390d0845b036407c8d630202380c07e8df12a2637d40ac81b70076020406180c1208a37fc116828106e2019440586e705f61c4c6fe813b07120e4428d93a0a08b03f46f880f91ac605640db80510202380c06c8487236e148c8228e050dd653f4117c6b91bf908b606c80f91ac6040470180fd1be2544c6fa822d045e00c40618533090114e626384c9099638046ff8e050a722492a89c08102b206dc17c880b1cca132c6fe95118d723812a87c15302b253c60a48deca21f0bcc160910f1d7546d628d852329e103b60e281c1037637b46f78df1236a03b46b1550d8f3e535c7ed8fcf1bfe173c23584891c0d43f626590fcaa17126470155099bf60a146f955078bfe0af2a82c00f04dd540e02c80f901ad54060c88188a9ff06e417b87b2a9fb020417d909487eb02b405a84c9098e132c6ff8e011c0a022c492906107ea37e2889c2f505f237e48898df6a43b43c490e54fb9bf60e146f654f9836606dc0da8ded1bde059c29881110295439e0b390e6a9ef076c0a55305890a381a86cc5d11c0d03b6a7280571bf203b401d80690dce1e7c83890d91bea0bd410b826d06e2139426f8e051c02498c2b981c50382146c6f692131bdd4366a728df901da00ec03486e70f3e1314a7b85cf09ca137c7028e01010615cc28d85231bda0594982893b071e37bc6fe81bf21b153de88384df1c0153d607b92351ac65394a79c03b29d953c60a88deca6373fdc98d45d389a2174c70254ef884a37eaa76c0e700d153ae6fc94e9852a37ea281c0ed0c8e140aa73c5d104dd539624394e38f96358aa70c30b09be184c25c80310579537e1c28dfaa9bb059c24f54db839637c2a6cc1410735535e1c08dfaa9ab015438490590f72004c25752b581024ad2a69cdf7241a37ba8aac16f1bf5174e26684c91c02380c04585d29d4b156480848c7852637ea238c0010016231a1fac5cf03a2138402f85e51bea381c17a89570c8246ec06b8e0301ee358c24584711c020fd494c44718106131c37f43f59c0e380c07b8d63091617946fa81d10d7237f41fa847108e6255c2ed85cf00be534c1b8915520e21b9c0348035284d0fd622085e5270e3a942ff86130d720fd2a69c1510226467aa67c2851bf538be0b48dfa82c706cca678df121a6058c0888def037e37f420b8e2f29a3030420254cf836a37bc0b49442a3c7478c4a354cd87ba02640d854cb867a196c07d82a0a31b179418784e3231a532ca668480a997532c8c685e5061e138c23d94cd8062100c14054cb88de46340ee81d90bca1a249754e1ba0f206a2426ce1b1099))))) (q (q (q (ReplayFast.packedGroup 6 0xaf430885ff0cde12bc21d8dff0a7a547a842cdef24ca414e02a85ff0c2641468588df68c1f183c70284d1099e37fc7008a05aa3e281494b460f8ed637fc30784cd1c01183e30789258c524e1a3b5c53b2a3d1d3682281111bde06fc7758df500aa01fc08982fb005e1c148298e050e9a13242638dff1c0214ec8cf89248e9b00bc08981111bde06fc03f82fb1dd637d402a90450e0a009c0108013098a035c8298e050ed61d340168e03246a44946f88df908120c8432290511bfe1334700860f0b9e425c8ee8df68c1f190c30790778d6619ba829c4cb09a237fc828d19f2a163c12822c021004e004c06c831d01ae136470150038bfe0af46fb4eeba9be3baa2efc5df0bce19ba775c113005a17741404335aa0e12ba17dc2f105f600b419a8eeb0c6a0a02799ce03246a03ec6f88d6302b212240364eeb866a54a46fc82f72a7139fe017802d23d6179430783531c26547a727c021004e03ec8934395872a04f217dc33505e204140168e4f09b2138c27284df1c0637fc7028e011cfe0a041b8930505f637b42918463072b400c2b942fb805a0cd41788e7f05020e541c78dfd293a0bea73fc63f1c9f0cd41788021004e00b400980d7057a37dc1798df91c9e4114a844e4f867a190a2eec5dd28c50cd66fa82f51bf2004c01382f11c9e0bf46fe802101ae0be46fb802d057a405419a840506a6365a727cdf505f237dc178802d0c760af26cdc01309b2444a6cbc6b50c2219ba6b6c4cb0ae2004c46e8383216e37bc0a781130a3614d429b8dff0cde121c6b68e010aae15cc3d2873f0afd35b685b802f11ba281626f89218c1e49920b1c1c702c60e0c6fe478b837643f21f9cdf1036e0dc406c80bb1bf2004c0308159020637ec1c08dfd222a10241f9878b0dd60a14a9542fb85f637da463c1c300a60c7437380090f660bf417b952f1be91ec62e785e50fc637fa3c6c03b0eab0a0c6f944e98f9637c4271849b09d2173c8a244e985ea03a40db821704de1d3482d873f117e38142658ed50b2a4ad40418df71c02184c7fe90110a36154c2bd4427860a42e21c2c08105824142058cf3308cd008e22084e122b5004e0d980231bea004c701831d070a1ec46b187cb1be202c470281db03ba075c6f68dfd1bde488c17e837300fe109c83e84e90f19109e0588e050f62358c1c28483084e37fc06980bf02a601e400f915a81631ec46b18385090602fc05881530af102c60098e030f62358c3e58df10b2a132c18e80231bea01540d980b11bda07640e98dfd1bde0bf403f87050e721d540fc40b18026380c26587b11ac61f2c6f8838509060c742138dff004637d406988c703aa37f417e83730162173c23f91fd0a3638040419084918f1ec46b180231bea231c17a94ea918f37bc0098e0309961ec46b1838509060c742138dff01a602fc6cb851b08f237ec00f8d6c8f630e140098e030e37122c70343858026380c18e871b099638143d883851ac51ec60098e030e36131c70084cb1c0a109c6ff849b25311e363aa8a048e371c6c6b191550e36358c2138dff093602fc2bc4755881253aa058c0231bea004c701831d016206cc17e91288163004c701831d084e37fc0118df501a6020c03f80b11c0237bc22381d303aa37b46fe82750a364aa238dc78d1be2004c701831d004637d438d807f000200246f781d303aa37b46fe81591c9e46b238dc78d1be2004c701831d0eaa008c6fa81b3070a1bfc70282fd1bfa07640ea871b1bda37bc911806d0dda065c73f478d8026380c18e8755004637d40d987cb0396073c6b18def1bfa01fc17e86fe863b039c075831c8eab173c2138dff01a645142138655892a37fa213c0131c06109c6f681cd1be203ac26481d31bde01fc0d980231bea01540ec8dfd05fa076c70285950e0a1cfc069857d0aa6155c7818e008af3011c03c44278026380c26480231bea01540d985791be203ac32a85231c0a07740eb8dfd1bde488c17e837300fe425483e90ad02a605646b184a1004637d405f924b084d19560098e030af237c407584c9004637d402a81b30eaa37f40ea8def00fe1e3432a909521264c142354655804637d417a8df90026380c2bc8df1099203ac8db86548f1b008c86c8df48eab004c70185791be2132407580231bea0bf486c82748af3004c70184c9004637d43e581cb03a2073c6b18def1c0a37f407385230ff5004e2bc8df900261956a748d628af3004c6b1849f0046004c6b188c7062605bc14c44279b3637ca009ce07004637d42bc842701c637c40e68ded03a238140e78dfd002637fc0728df901a602fc24c865480270dcc2e884890a4641dc0099090884f15e40118df50366109c6ff85d10912248417e8dfd0e361ec4833806c8e37073c0ec8df102b237b2368c2d11bed195632a85108af302b41c28e0509a237fc213c499272d0e160118df50366076c0ee81d11bda37f47758df0804706cc0118df10f96072c0e881cf1ac637bc7028dfd00fe37ec14482851c0e37e46f980e505ee00ec1c28e03084e1c8426884cf1bfe38042f2849923f9109e2448dff0bca3faa1c2c48b2a6d008ea988023036605640718ded1bf607640e981db050a0a246fe8def1c0a381c6f98df905ee01fc01d8385084e380c2bc8dff0912134439045798bca126429a9052884f014424584cb084d0e1601181591bda) (ReplayFast.packedGroup 6 0x37f41b8817f0d7238140118dff055e37b429181bd005e004c357857f0aa6155c70084bd0c16101420886a8866b0abc6f6813d1bea0c241b98dfd0046176c6ff43099bf205fc09e8df5004637fc1578ded0042009c00983091bfa0cd426284c90ba6035c91a8d630fce37c219acdf9061237f41f482af1bda06f403f80231bfe0bec08293a1214d0c260bf83e9027a37d41578ded037a01fc0118dff00a60bec01680130a7a43843fd83090f6a146c2918df71c0a0cd415e85ff0c26380421d881b095d14f60118dff055e37b401080270026131426480d71c0603ec91a8d63258a37c20bfc3e9027a37d41578ded037a008c6ff82fb020a00bc06a8311061637f46fb8373079614f4184817f099a154c700863d0979109e06c831d07d2380c2138df888e3135c2c7413d855e05cc09e802d061e0a041a98116827b11c4701813d061a41141578ded037a01fc0118dff00a60bec01080270026136470380d71e661b9c3d985db89a25442238c13d061a41142e782af1bda06f403f80231bfe014c17d84c90e121ea4703848507e354cca88413d827a381a184c2af1bda01fc0de810505f641f40a980530e0e1d3c870872722ea0f2c88b819107e2101c1068df0827b008c6ff82af1bda00840138013061e411409e84c50992035c70192351e66040407d8df10dce37e46b1871320fe05641b88eba827b0c3c82285cf055e37b40de807f004637fc17d8dfb051a43ec6b140239d4a24842ed8d631d4a173c09e8371055e37b40178373004637f46fd80a9038a06dc0de812d1c0a37c46f784e1082e48346fb909720e21b9c036848322b5008e1578ded027a0dcc6fe82fb1d4a173c011830906e2004c6fd847122fa37e2238c2af1bda04f46fd83731bfa176c6b180231d4a173c17d8105005e0fa427185e1082e37c40ac9495200204e428d8479090611c437f45e19d4a0bec01185cf055e37b409e83731bfa0c241b8801308090c2618183091bf237dc1f492b48bb704f41578ded1dd628140098ea500460abc6f687cb1be206dc3a58e4f1c060c742e78dfb052a0a4c6fc8df31bb201fc6f785e10bb61c8a3a5c5cf060609f41848df91bea37dc1f48f8080471d2c6b1813d055e37b40118eeb9bfa0dcc502d5171be9008e3a58d63098a0084013801300460c4406b402380ea03ec0118e03099638123a5c13d06e20abc6f6802d00261d2c0ac8dfb1be247ac6fa83730ed71dac6fe474b8e9602b405a84c51d4a173c1578ded05f60414017806d090611e428d8139200228123a5c13d055e37b47758e03098e132c7008e050e9637d477bc373045d3bae01784c5020a02d41578ded0dce1c4c09c851b231d3a960178e7f89c6125423d476b882e44d238cc2fb1f9e37dc0408720827b138c1578ded05f600bc00d8013092a11e423d851b0b9e1c64701813d1ac61f2c72780fb1be201e40db827d02a645ac6fa413d8ed637e438c8e03005e125423c851b08f60abc6f681050a5e38140e2813d200239fc0ac8df1246a142a73fc3e90b9e0bec502d495124317946fa476b8e32380c010802700261d9608084268e3300bc24a84792a260c74017849508f6173c23c851b055e37b417d8105038a132c853807f0e3237bc6fa81150bbd1d2e157802d099638148f58e7f06a63a9408b473f86b200141364611aa5237d2307c0fd1be20564834453d8e5242b410d832186e609b2157c2fb020a00bc08881131bde01fc190853d060a0c44185830f1bf237f46fb8df507d20f2c02a8611055e37fc3b58e05140a380477b84cf20dd0abe190830f1bea0abc1858df704360bec86c826e855f0c841878df500aa04446f783111bfa0c2c6fb83cb04360c146fc83e90a7a035403f82fb020a00bc3a490ad21321c9c84a82af02fe13342ff860e8c230c841878df5061637dc10d83051bf20fa41888dfd01aa04446f7811305f6173c8cf8dff0c221d2c137460f8aa612f4700453d864203040888def0042009c0e081bf1c0a3fdc6fe4321804e0084009860f01ae036429e8dfd1dd637d402a81111bde01fc08982fb005e00b435a86b90cde38140e089211c02133c93185570e0a1c1c38487650e7e416c3dc857f0a363fec15e8df7256a438c2e783710c8610143228407065a0c846fc4ffb8bfe16bc257951f087637fa307c60f0e9b138c6ff460f9dd637d482284c500aa04446f7807f05f6041427284df1c0a38040e0855708761c1438490750f7205f42b684ac866b131401684e309ca137c6ff8e051c02155c21d83348a7b3bac6fa8055022237bc03f82fb020a00b40df90450e9a41d429e84c509c6139426f87091bfe381470087b90aae3bdc21d83cb200612ba29ec74d20ea41140888def037e3bac6fa807f02260bec016853d0b9e467c6ff86111bee0af430785ff0c26381470084d10aae5352308c1bf05f60414017821b07964ad484b817f099a1d242a98e01213212f42ff82ae8c1f0af430890768a7b1d3483a9045022237bc0df8eeb1bea044c082802f005a183c29e90511c02414c15e8ffb1bee154ca8a5051805e14f482281111bde06fc7758df50226183c3a69075020a00b482882bd1bee0f2c2aa817ea0a301542ff86b30cde1844828453da08a04446f7807f05f606fc7758df500aa00bc089860f0e121ee43a69075020a00b470290851c02155c77b83cb1bee)) (q (ReplayFast.packedGroup 6 0x3340768df505ea0f246b183e9090e132486c8dc2864701443d990950e421c0c37390ad000a01b4098826c863b052c6f640ed861e03b2183c8bf1c0903b60768e0300ba004c4ab90b882c7058c6fd40ed80ba03341e48d630026381c4ab848b01ae0c1c2718dff01da139426f82811c0a38041b884af29f6148c1ca857300061ea437882e8860f381c86885cf0792358c24580cd0c8e0fa400984e509be18dc7028e01220e1e9c84987a90eda1efc378880300da37c40a98211080e25e41918df7057e144a0b1c163038a37b2066c0cd1bf10ba624394ec819b03347034271842e00eca7682450e8a1bba066c611019a255c00985d11bfe0c1417440cd8792358c18e805b00ba017c6f683071bea37fc24480cd04e223e41b98dfd1bf60a3c6f98217007601a4373879f20e209bc05b83f084e30c741e48d6300be37fc244805d1bea0c1c1b882711be60a3c6fd40cd8792358c18e805f1bfe122402e8df500b60c1c7c980cd06e21a3c1ce828f1be609c6138803b0a7103366fd831d08d20334009917c88d30f246b1805d1bea017c6ff805b060e37b401080131bfa528417e81c308d2399426481532a1e37ec7018df1084a422a234c4891b850c764ab83c91ac6004c3b283051c06035c18e84e309be37fc70091070f4e416c8e0803b1be60a0c6fa90970da10f26a7583c91c06455424f43c9940a381c010801308d237b41e484bd1e9237fa25ec2f5099212142e885030f7e424c856917288d30bd41f48e070f9637c40db84691bfe1324242912288d337ec14984e91be50f263e58df1004216548738e04870b06ec6f840ed8626137c70084e51c0a4c1421d8083042a015c18e84c50042004c1338223045637cc6fb82f3058203b41c28707212a3edc323875b2126485423384690c0246d4290851d0a461f946f683c9234503b606a801301da12be0e281c729f1109e0418e0087e705a40a58149073714dca0d4391a4be37ba184c16502950c1e0718df1060e05b46fd4307863a380c00980e31be2422c1f48df901c653bc6f842fb893a142a157c61d05dd08be0dd9262804737c46b18159004608bc05680b500ba04f67328df48047255c0098023060a4492011cdf11ac637e401184c50026035c09e8df50d720fcc6b1802302b23aec703413da58a08ba011c30f062237d49628dfc804300bc0118dff027a37bc01084c509a213341578e0482ff43640bf42af895e3802010c3071c0a00841f48309060a37e2010c2af1bda0c1c70285db004237f418395108043008c6ff82af1bda00846fa8373072212f486c82fb004220646fa4391872202041858df6872300846fa82af1bda014c17d9095215a0c2c8718df680430c3c1838e05027a37bc08a82af1bda0bec082802d061200842ee84bd05020dc42ed90a680430abc6f68427025e0e4427383071c0a0c2409e8def022a008c6ff805305f60084013802d0026177425e84e505021ecc06b86e70d721a2ca3d839b1be60a2414694f50205109e1838e05061204f46f78115055e37b417d8105005a109c6b187cb1be206dc2ee84bd05020dc483e4427804637fc1578ded07220c1c702830905f60414016857f084e176e0e1822e8ba71374a42457f860e381409e8def005e020c700853d89ba12be2ac84b6884f014c83e870921de0dc43d480070502173c3f14391860e3814184813d1bde008c6ff82af1bda014c17d8021004e004c70191bb09ae37c406b81b701f6358c0ac83910a36163c2ac8e0101061ecc3738f331c0d0e461838e05027a37bc1578ded05f604143d180831c0215647f443098042009c00980d9063a035c26b8e02860f04f46f7830707220dc401683091bea0c3414081150bb90e461848df5060e0c341578ded038a008c6ff8523027a37bc08a82fb020a00b4231871d0f5241148538081010600346fb8e0108da173c93682810c2a0e4433743078042009c00984271bfa12bc0118dff020a0abc6f6853d08c61c743d49083061237d40e28523027a37bc08a805305f600b485394fd001a37dc23683070b9e0a04345839a895f14f40118dff020a0abc6f684630e3a1ea41848df5038a148c17d8289095e37e423383e9001a429a29ec3091bea0abc6f681c5004637fc29182fb06e254a46fc8dfb07d20a3414284af1ac637cc01d80690de21c6439087a90b9e1eda257c28d1c0e12246b14309861237e41578ded038a008c6ff852305f604140098305208a12f485384af06e20dcc6f892511bf912f60168081010637dc8ee8e00895f0c246fc8305208a0abc6f681c5004637fc29182fb020a1e8c0ac89a9052a358a184c2af1bda07140118dff0a460c246b187cb1be24b1c703430987d200b41848081010637dc700833586164772184c2af1bda0bec0e28dfb004637fc291810500261e8c853815906e20dcc3b58df082ff472c484846c827b05fc09e8df5055e37b40de807f004637fc17d81050042009c0098305208a0c2406b950301fa04046b18df11c060564264943320fa3bdc7024309855e37b40de807f004637fc02982fb098a137c27284d90e1238047028e030f520c220bfc2af1bda06f403f80231bfe014c17d8df907d20cd438487a902fe137c27284d91c02381470183098876148c982846682ff37e41f482af1bda06f417d807f00a60cd438487c7027a37d41848dfb06e6) (q (ReplayFast.packedGroup 6 0x13242688e03246a00260118e04800b00146fa806301da37b406680c10792358c009800902b237ec6f883811de5002600480ed1bda071470286b900c5002603180051bea002409e8df901da37b406680d90792358c028904f006a000c01d907d1be60dc41c2400981da37b406680d901820f246b180210026020403f80af000200246fb8def00ca08ac92f86e7202a49b4389861d026e5334209914e800b018c0768ded0792358c01080051be605fc37687391bf6002c20384171be206dc707880b032201fc1c8400b8792358c00980051be6085c06680d90182018c0bf86e720e209b41b8800b02c637e48878df704de03b46f68275241a09ac0de8dee801703b46f680051be6085c0bf86e720e209b46fd8063019a03641e48d6300a205640968df10f66105c005417f800a37cc1e48d63007603b46f680cd01b2019403481591be21c6c91a4005819a02f4010832105b21b9c0028751215a416c3d4817f0102020c6fb93d51c0105fe1e48d63019a03b46f681591be248d406c8051212a3b5418e8e05117e37fc243915705d1001606680ed1bda0f246b1832102b237c491a82d90dce0134002826f04da173c096813102fe37fc2208e7e800b0f246b180cd017a02ec0108215000a00cc17484411bfd0b6603183c91ac603b46f683211bf605646f88417019a0364028907100161ecc09681c504da438c70282151bee40548d082d922a5002e040807f001637dc6f78f9b04d90c8603180ed1bda033406c83c91ac60d6420383210dda0e1c39c8df1036e383c2b581f88643033406c83c91ac60194191800106410e1e20b8dfa86b3018c0768ded04ea0c840e29510864703340768ded036e37c491a81c51c0a03641e48d6300da5394234432182c637e40768ded019a036406183c91ac601443d99095209e4ae437390ad000a146c036826f090611842e7847f1bfd09d60768ded019a03641e48d63010201fc0578df71bde3e6c834416380c603b46f680cd01b20f246b180fd1be206dc8348dfb06e2105409e808100fe534a09ec0ed1bda033407e8df1036e040470180d901860f246b180510f66413c373800300da1e8c243952680c703b46f680cd01b20f246b18dfd0386018c6fc80fd1be2056409e952f00c7033406c83c91ac601440768ded1bfa070c13a9095215a420c3d987330dce030c0b18df506e6399440c873f06420c8c2e78063001e0ba47388dff0a3645420b1c16301da37b46fe81c30792358c1ac8035007637cc1c2c223019a030405e80bb0792358c01082810b9e00cca1f84411c0237fc40a8e0686b3058c0768ded1bfa070c1e48d6300a2033406c82750f661b9c0108013209e543c6f88385246909d606680bd004202040418df71c0209d49ea8df284eb0c4c1e48237053603346fe816304ea37c491a83c91ac602046fb800d000203647e78e07091601a4373879f0f6109d61e48d6300fe37bc00080ed1bda008400981592a0246ba0b1c0ed1bda37f40e180cd01b202f41e48d6300420dc40b18df504ea020404180091bee3804115881d1be60e1c91a8df102b20d621c3c0831c02033403f8def001200041b880ed1bda030c1e484e72a52040c1c286e70e2639c428d91c71bfe118c2e98e04870b0f246b180cd01b21c6c0344359826e419c879427586e203b46f681c3019a03641e48d6300a21ecc84a8733210609d4191c0ed1bda070c06683c91ac600840098e03246a04046f88df920fe10246f795011c1d09d60768ded03860f246b180cd01b202f405d80211bf60df41c382751be600ec38d872084eb088c90e416381da37b46fe81c3019a03641e48d631cca0dc40768ded1bfa070c06680d901860f246b181591be248d407e8df902c6471c6ff848706460004005918b06b1058e1e48d63019a03b46f681591be237f40e180d90042004c28d86910ff609d46f785cf0efe058c29784951341058e1e48d63019a48d40768ded01b237fc8f784870646156421340ed82c6184407684bd070a1e7c06681630202380c076851b0792358c24384c921b211aa1c2c1630c221b9c066816301fa37c40808e0301da146c06c83c91ac614d42988dff1c0a121c26481bb00da05fc0a982fd1bf635b46fe416381da12f41ca86e71bf20e146fa82f501da146c86c853102c638121cac02100260e547178148872b37e41c28df501da146c1b883950a6238121cac2f50792358c06684d102fe06ec6f8923529ca0ba439f800723361d420bfc0cd01b205fa1c2c021002638bca6f814882c713443cf80cd01b20f246b1805108d611b4243800d246a0e143d940ed8042004c1f840cd872a37fc25780cd09c2058c70240cd872a37fc25780cd1bda070c6fe81bd1bde021c02f81c52a45033627483951bfe03340768df505ea0084009815102960dc40a983e90dce41c413985cf22a10fa627483951bfe0f246b180cd07d201b4241844108f113a625783951bfe13a46f681c52a2513a61ca84bd8a6a37fa257c4af1bee02241ca8dff00be004c86e83950e9912be25783951bfe03340768df505ea0fa495a85cf08823c141ca8654895f13141ca8dff00be004c2578e050996133c7018e010932421c8fe862f0a2112be1ca8469917e37fa1f8ce2f029504b61b880210026054c09694f0863b054c01080130a3604bc18e4395872a380c26c82fa872b) (ReplayFast.packedGroup 6 0xc823c6c1b512f103fe07f878c8bc306d42f04d9b81be3b826b6c3d726a52a8e0168aa28e5b06fc39644d5899a499a24cc49909a912be24594f2871f0e3c2574d638bca5462184c1cd0611357e1de94be9abb0eac9434d5781b639ca6aac03721d116c634685b099bb134c8ff441d8326107244fc3ad113d336e03e8dac831f074c0c74cd38d8e4f125d7c059207918ae30c862a864f18841934b9b8cea4c6218fc673063d2a8e00d8ffe9417188c97d4a0586a24cca26ac4d5211d2746714943c93533b0414f499b81e2470a249c49322b9156607892be84571564115497981ba530a494c1bd202d248617a94e692130b0c81948f1844a4052463c04b0886116a43dc87b03ce07bc551487b93a2282a2bac5750e4119863ea8660904718847f3482187c61f8a40cc3ab0df31b0437c48158d8e0cfc405c61f25f91fee3408e99050a430a3f7c1730ac11fa61ee94bc8fcb2e6c5d747e386923e2a3dcc27b04fe190a3dbd23b0d2d1ec613f92e08f4f1a042d38e9926ae4d323c6c4d900c51e1ea51876b8fba3f422eac59d0bde17523b2c44310491d5631183d5065e4bba0b1c3d50d8e058a3a8c351031251c23a7c23f23791d363a486f5232644ca3a5d07b02911d16a3084b301ae1cfe2c2942c8e5f044c1aa471fa1560b9238ec081216502360468e0b1c191c6e2d3932a8e3303f410847078262112a381cb1f0ad22c620accf271d9205646db430d861a0a0222fc21b08bd0ea61ed83a88dff44ac0b846f988621aea368d03106e9194e10386528ce308fc3ed8771290616fa330c5710b311956298893a8bc709fc2f185dd209a0d52329c339086d18be26491b68c2306dc0fa460f82b2376a300c6530ca21aa22f0c15b0cc1176e2988d788aff0d1c959453981fa1fba218c6c108624184217452180be508a28ec189031a075c2ad408d811a382c75f82c71d9d1126224847889d3030498644cf8d0e1aea25ed1350d7512be0ec830d080911fe267923088e701240d7446d839e5344107446b817603141074469876209ec1fb9404879b18143c383cc88c70d2c73193d8889704740ae871f2055105626f8f02801300246ab84150bf617d46aa44159aae10546ae442789e23ad220ac5bb1aae357a1fac0b50bf63f721f8c3bd29310fa69d985be879313cc32443a7889612ea1cac3e303ca266a19bc6c70c420cdc32d439187b250421c3c3d323e10e16198829a86bf0f740d5435986960e9c82543239f463e241e58f1c85b30f648f9427587b209448c3426d84ea09b43168d3105b232fc7548649064313c4678431d87a60d2c41083a3219210ba183cacb0ada33c216cc6750a82346a13ac6731a5909b6339826d1a6218b4696426d8cea19cc33b86710bee17f46968cbf1a362fec695847304fe430a011c0231c9a38cc1608e4684d73b7c74d81571b9d08b65218569145108ae0eb93ae82ff075c3bf4163866e10ba09ec347047e4ac415290d703320d7a09dc3db06d904b67be88c881db187447882e6819b4fac0b840b58bf61712057c87b0b8102ae31182551d3101b626581c70f65018e188925a806b0f5c219400789960384260855702fa1cbc83a87b90df212b400380928047008c7c182c51eb1008e16382c31ea500860ea9438802703ac8c2400b87a6208a004ccd319b633746714005809650fa001c003001637d40028dfd05ee54ba002c00b1bea54a40098371001637d41e48d630012000c0668df902060bcc0028df71bfe381c0558e010c2639a2009c00b1bea03b46f683c91ac600246f881590006033406c8021004637e417982f7000a37dc6fe8dff1c0e08ac244806d00261b9c8988dee8047002c6fa800301da37b406680231bee08b43aa4023804637f40058df501da37b41e48d63001237c40ac80cd01b2008411580131bde1e3486d4023819a0404701800b1bea03b46f683c91ac600246f88159000602dc05980d90f1a019437388c7256d004e92f94cd2029002e6fd800305fa37f406680bd1b36380c0768ded0792358c0048df102b202dc05980d9001637cc01d90f30dda1bc439c87c11c0e122c35c8e050b2a200ca8e8f448017000c17a828f1bf1002600180cd01fa37e417b8dfd05e637dc17a8df5016e03b46f683c91ac600146ff80090dce4e84a864009819a03f46fc80051bfe000c17a8df529ea5422002c00305ee37f41798df705ea37d4a6b8fda8007033405e8005001637fc001923507ea132ca894003800a0f2401180cd020600247008df1001637fc0768ded1ac6004c6fa80030dce1c4c83884991ffa47f428d85cf2a0a1fa2004c0ed1bda0f242678008800737c40098df501da37b41e48d6302b2008c0668103000a002c6ff80d900ca12640018feb1252173c28d949520021fa2009d50901da37b41e48d6302b2008c6fc8035019a0364060801321e61bbc3b680631bee371c8878dfc80c700d4002800b1fb637fa011c005019a04040118e02806b001405a80ed1bda033406c83c91ac60dc401a8df50c1e00141b880351bea018c2658e0509ce002c6ff80cd017a0f24081852f07e9018e0768ded019a0f246b18e03246a04046f887e71bf100d61b8800b1bfe02d40768ded019a03641e48d63299e37cc0118e03246a37c40ac90f30dce1c4c09d851b0bca126492b4023801637fc2658306801703b46f680cd0792)))) (q (q (ReplayFast.packedGroup 6 0xd3c03282ab1f4207640a481530cd60dbc74d806b23663c6c084835700923b2c7288f87007a066406f82c322dd0aae1b78e9b00d601948d98f1b119a01247288199024f1cb4051c1271f0d0196051806506de0944024406585aa3e5405180651dbe01ac1ec83d305c240dc36d8f5b23ce006c6e7826b0f223c6c155846d1f410aae8c486e7215e03946e08f6f1fc23e1c10c82c105550b56051808500ca01ac84e836f06d6479c35283d907a640dc335801724a6090e83086ba814701940358e9b1ca2028c7ad836f06d6479c1ec83d3069e0d343c88f1b0332090c7ca944b1f0e0b145298a5514ae0f8c9298fa084873a6c728806500d6028c1b5834f0f223c6c0cc866b06de0f4c1ec91e71eb63b7c1ab82c71d82294c52a8a5704860f8c0e78fa08147094474d80651dbe028c7ca82d105063e1c7b782d5060646547d04303839e106c181895908090b56148826a8147028c093c30b24a9028e7288e9b00ca01ac1ab8f870146066478d8791039604541b483d3048620a416a806b00ca3a6c1ab8f870146066478d81cb0f2204541b483d30486037c01e8edf020e373c0938f871d36037c1ab80650146066478d806b0f2204540e5802f003614cc7d289210b92116a490c36907a63b7c337868b1f0e014c89a8fa1038653f426886b31f5d14ce08a802f0a6646a48cf94368a673ff48fe92f10b5e14ca414c6eb124220a46e7492183960b5607b816b0411090e0a990b504d5028e16180df1d3600f476f810701221bdc38790ad0246054c13594a9050e126c7b78fb11f4a086c49040659d363b7c08383571e6a05540db806505aa394204ecf5b06d644cc162834d1f2a512c7c3406594020f4c1ec8f3500d60d5c36d8dcf00923d6c1b591e7069a019406080bf01e60ad42028f951f0e3e84204824280cb28041ec806b01450126035804900ca0272500ce9b1dbe3cd4035835706de2804728804900ca094404e4a01836e055408382d5807a066c06e81230e1e1bdc39b916680cb01ac0788f351d3603bc6e7815b007203cc7ca80d906ae019476f91b31e3604240c981b50246418c388840708121bb47d09055071e3dba032c0f11e6a3a6c0778dcf02b600e406c8357020e0194093c48300ce049c3744065818202fc06c80f31f2a03c479a8e9b01de373c01c815b05aa0f4c095817100ca271450081e914250b560db8e9b020e0d5c81f836923623c6c0c99063080e10242028fa080cb03c40778f351d36041c6e7815b007203cc7ca80d9018602fc060835705aa3e1c04082f300ca3c6c0c981230e221bb4414406580a206240178ebf0dce019275fc1b70e261ecca4b851b08ba11e47d240658072038c0ad806480d70f6c1b4834f06de089c90881911d360d5c0358f351d7e373c01c80e302b60194374905f0246041c0848edf1e36016c0c791ab103a156a75fc3db06de094475f406b87b60dbc128806b1d7f44ac767406b87b60da41a7836f03223a6c1ab8dcf00a200e475f8edf04d6041c091870b0e221bb4032806b1052029c06d82691f2a39441688283010a3e1c7b78eeb27a13afe9088ebf02ca510a75fc3db06d20d3c9088e9b1dc2054c75f4ee1a42249f402d8e9b1e36042403f803900a20f6c1b4834f06de089c0c8835702461c2c77080db01ca39447ca804905060b440198f6f1f0e3bae21c92769dc33a6c1ab803903223c6c08490bb02453b3e1ed8369069e0dbc90883571d9e3a6c728866b03221f2c79a81551d820a447ca4ecf9dbe1e240d84ec1820e037c01e81230e161c3c38986f701220b0c7c38fe11d963dbc8d68fa09d7f056c0a481cd1e693aee04082f32129144608085109d53020403e8e40886336241fd83a3086139c61d292109ccb08dc8624e038bde359a700c2b30b6e519a566c5b704691b46368840c8e3f0ccc12a8f7d07ba1a9412a91f728b21c7a538c9cb1c051e061f187811be5272e70089cb14e23994566856b208e159c1364acd94e2272c73290090eee204475483dd159a39c434d4acd94e2272c73290090eee20447548e0107ba1a6c82485fd0ac62b343168ad09d5338041ee8ea91cff15ac73f4ea99c020f742a08aaf0ace32fa538ce0107ba0f645384ea7839e2eda4e5ce0107b20f744e58a709c4726d471681931c453a967aa869a9ce317ec2fa8ad501562b5a4e5c545139507260e4840c9397272c7388e0107ba39fe2b18569157139ce2b48abe9ce315ac4e5ce0107ba39c451a8567139539c61ee8e01023a2b2c2b28aba9ccb38041ee8a8a9cc7137c25b4e4f84aa0ccca2c8f7d23ee1c7e8e2871e9c9b1c5c1724e338cda38be0a281169c53091c12980328bbf41342ef827f06a92a26a598a889c1f0e7c62a4e0b98b617c462b4e07a96630dc702c56b1511380e2a183dd264d38061ee8df09bff15a42b68ada9bfb038c6e04df387c639626ccce891d8e3af2227c353089d1f9e7868ef51e123a9c3f38d989be31a942c18df31be137ee2c18dbb0d121aec0ea84bc9bf349b41724df79b0252d243dc87b19362b640f28a3e941b290450681e913a537d618782808e830bcc3a04df39c7e156a6f8c5831b761a2435d92e91bdf07548d84ded9342376e29891b30ab937662c18dbb0d12156c8d9853f134218d49784dc78cd6526a6e1c1132a4136b6335949c831b04540c649798a8a152c9a5432189ea) (ReplayFast.packedGroup 6 0x2422097c0ad070e09641dc412982e637ca056c8330aee149c2f48baf015a213c3398699100e1e0c2c880cb02520f6c1d2883710724d82094cbaf124102b6056849d26ed02b629385c103de032c5d780bd042202b42bb8865002a09cc7ec880f0faa04bc29181290b3104be02f80591add04a62bb85c10a4e07bc4328baf002a09cc7ec88110f3602b409780cb017a0844094826900b21324207874722823b1c7444273825202b42bb88330a4e0e9443188e682bb13242334129815a2ebc29380cb017a017402c85c1042207bc6d081571cf902de2a984b6815b017402d80ad175e032c05e886b04223ab2056c52710b21fcc05680b710ba20ac2c8819104d223b4403880f0ee21b840ae803900d21b9c374907120be09cc137800f042e4c0409448ed8bd215dc9bb8fd90a8225fa3f9c85d105615dc5d7883304d2032c05e805f00b621ac1088eb70fe63ac41478eab042e23b47ec8fd7212123b686f852690d72164293485d8a4e21645d780cb017a016c02c82111b0920ae293882b10b307bc2e0482b975e032c05e805f00b620ac1088eb6905717445d780cb017a016c1088ebc8aef4ddc2f48baf1066149c06580bd00be017402d882b10b221542a089090b8208444c183a503de24040988ead0aee3ada42cd377128620ca415c943137116469bb854126ee15240578baf26ee242441983a50b8221642c885270b822ebc435882b026207bc939885c917b188c7f345e9975e20cc2f488bd12a20efc4764943877e151a45ec5c10a8217a45d78833002a15a41df89728f87094409d45e992c218b402e805f04d21a1c2f4859b219e1f0c4a5854112f91f0e3e18f010a8226023e1c26912861f0c45e894492c3017402f86870bd2166c867862d0b823f6440387db0ad225b44b085f70b7923ee25f88fa99ab0f8c7bd8fd0935f17c44d748438bee17ac4dc40a98152019a419d3770a82032c5d780bd042245b48fd88550a4e210c00a8fd906ae201c4198783106e33541ed81ab107305cc6f9883899ab45b45d785c10ad620aa5d7c54b26ed20ce419868b233125e60dd81f492434ddc484c5410029218e1b992368a9f15ac43145478a9e151c00a48ed8a860052443c621291d21ce1f0876380ba016c8ef470f8b3a17ac2de45278a4e170209ec7d90fc2428c3b1877702790ee601283c100b201742a5854d218209a4459895111c2252c863930b046e23b4443402587820f4c9018387105a40fc335866d069e08dc2a5854d0a8a00949e88baf12f204cc2e080af00ba0ee43ef869510821c3a3efc6750cee239a387c56b10e50ee614f85e906760022012c54d0a960e1c1e082ab07a640fc12b870f0772248448480250fbe29ee09385f715791f7e1e0854d070e095c15587de940333442fc8d52804b00941e083d3105a1b1c19d91e10ca607fc0b5829f04fa18fc06b492187820aac1c382570772153449093269333161c2ae4921870e095c1e082ab077215141e9903f124219d433b898692430e1c12b83c105560ee411b892092b3520437c46538782194a490d243157924260048df506764f340b5829e919b185c1858f9e905320a461084f3185d20a627784f5187d1f7e1dc93268f1315a461043b987a60ee481f8545226e080c0d886ffa4261bfa396c3b905551c3e1a692028df70d241a38b688d9f176c44592da89d713ac3244533880643fa274c4c10fbd11b66a182a518a906562368199032a3a12236c003032638aa21cccd51ab64b8c6b043cb810e4a3a058ce5303363ce2006ca7b001a02c21c7c07d0106387a1b2c08100fa020c72143039d7a3b942048ed885f3070c74b42e184360be415642d59c3a372a155c3d9119905ee7f090570731049e6ff8ac30ad6340a091c4df133103760449104814701fc876409d9eaa1a52035d2cd23a24dba032c0df21f10156746800280933a6c1ab806b00ca46cc78d810900aa0f641e9809d06e2479c0248e51007a066409381230e161c9483880a323420e3c06e8f868147066408480a2824f46cc78d8199007a054c0bd8f3502b6373c1488f950556049c7d042aba3420e3c7c386fb1edd05ee8d98f1b039a3fe427482091b9e495406c80fd1f0e3e5439689091f421bdc1c790ad01bb438c7b7409d80aa0f4c1ec806b00ca0d5c74d809d02260dac0248e5101ba076489a40dda3663c6c0cc803d02120374394870f025103768d98f1b01473e848ba80a2813b01541e9806b00ca46cc78d8e9b013a064c0cc8f351ca20734078820e813b0154352806501ba054c04e40dd829205340ec8bb6813b01541e983d91d3601ac03291b31e3604241ab809d06d60124728803d01ba048c16a870b0e4a0aac06881b303b249540bd8fa107963e1a155c2ab1f2a0b0c05142ab85a23e1c8ba922b1f41027602a83d307b23a6c035806523663c6c084835706ca0d347ad804102461c2c38887250dda027472886db1b9e46247ca944b1f0e45d47d081d92455027674d835700d601948d98f1b02123d6c02081230e1e1bdc02a83d901ba027416a40559d3601ac03291b31e36016c1ab903f06de0da493e834f05563e5484e82d1050639447c38f6f007a066410d805505c210e49e842e1821201fc36786d30e521c448ba81231f42054c0ec814881bb037406d8f350f12373a155c36f04a20aaa16ac109033245ba155d03f06d2)) (q (ReplayFast.packedGroup 6 0xea607683a90a860f6c2a6841f27ee23f448ecc670ad231aa47ec1730a9e1e242f2c569179e28440f787808a9f309c5098bd519720f8c6f9927b0fc5107e33f86bd25b6251425e4387985231b46648bd7197628541b9c3e303de3d443f140ed92ae03b41b98387083e1794004868719b2335c6368b8911fa151465d8fd91362201c40883b10f061e6c2a788bf07c2247247ec8fd19910e1e4da89bf0d36201c3ed8e09073e0e1c2b48cb30c6a32c21c3cccb0c6a33321b9c0ed12a2002420f8e71117e18d421c8a01135e0e1c1b9898127260ef41f8834f1f2609f4143863f10ba3f024c0c3db27ee26040b9813b1be608dc536d2e50f0928061ed82511abe26041b6495181da26d44a889bf0d36260e40387db081f103c2e2495187b615444c0858325d204ec2cd823712a123f62a8858311f926069fb855103ae160c91040ed81da26d42f2c5e5140215a465b45e58bee0f2665a8569199d07260b983e1039103b62f283c9130645641ee89810ab61574a27881d02e626fc34d8807101a26e43ed87830dbe38245368569196a32cc0768c2094db309c6678ccd01db475415180ec817b02f466543c999b2335c664869b101a1b7c1e48cae9307260c4dc93e10e0526fe65b856919a126e65c38569170526de1ee9159103a231c0d893fb0422450c07e82ae930333ec4db8635130126de1cf8ccb0ac6330a4dad3ab199126ce31a8fe29363336466b8c6d19762f5c5c48fd907c6201c40887830f36153a4d7ccd718da2f5c44e8b20930730c45c7894b0afd260634d88070fb63824662494b92962e3a4bfd04d1be900867a584bd00421aea4bec29d12b20a624b6c29d0532011c4acc0f900f1179673885e4927b24ec49e45e58bca4e4c1a6834f12da25624b9c0bf234925661ed83f104ae20744ac855b017e41e4a03496d9abe17961ed85510d12258429f84411e0a467c2f2852100960134023938f03620a6c27180fd0c820f2a4b0d4431279107e20f8c3092b30f6c42a902f0ab61dfa4a8d10b28f11126a608448929f0a64a81829c929708fc592494583aa4db212ec25d2749153e4a3840d0a9e102a47ec56319811ede19c88fc81bb1edc6564015802a03721e5c0150795250e00a895884870054121493f802a38a2227c015089d1d4600a87508e8b00543a240ff802a03fa37cc0150df10cae00a832a872300541c84921802a35c2231c01508c5001600a8004922b005490e481d802a2072031c01500c5243e00a927e92130054a134901802a476a47ec015224123e600a92aa91e7005473a48ed802a3742474c0152205239e00a948091c30054a4548b3802a50a2439c01523b121ae00a906090cb0054a484863802a514a42ec01525a1216600a946090ab0054a1f4853802a5142131c01504c5213e00a941e90970054a0e4843802a504241fc015282d20f600a8cd2907300549e84837802a2452419c015210120be00a9258905700549174819802a47223f9c01523751f7e00a8ff6865b0054196424f802a093a06bc01501ad00ce00a80328fab16d497447b78aca32fa3b1cfd919711d1e35f92008bd31a246f645c187b648022ccc1731b7516462cf83cd854a0f322bbd2f10a7d13b634584ec8adf0d246f983e324f23d84206810d032e05f4392856e8a9f05cc18b81df06be2c822a3c62d1995149e35f88868a230f8c8af44ed802a0fec40c4431876e0aaa20fcc290bee30ba207c23707e10fa61528fca870f2f742fb8bde86e731cc2fb8c7485ab0f4c00a843084e715a465f42698b3a417210ec56d0ace32aa0cfc30501e60d02099c015107a00ca097c9e9047e2852067ca6d047e2ac2065c0af0cdd02f62b48cb0815f005484440ad8c3a1aa202fc67f0d7a50b425e405da8aa06c202dd28b25950166832814a802b00549bb93a30a8d005e2d18b76802b032c0568015076e09ca00ac0cb04e60e1c056832f002e02f483c801507ae0cec067805f00ba016c02c800b06de47940d88f930836170493580af04d623f4487838700ba016c10e91de815f02bc42a812f0ec620da065c015015a0f5c1c380170196109420f920b0361032e4a88387015a0cec05783130196214c41f929b0bfa193c3fb88090d2a19dc8608836819709a41c380cf015a0cec28885c1129e04cc20d80cb229104ce02d805902660b5476d413392a2016c02e839711c219dc1c380ad0676253c06785110b820c4c02f805902663b747648d8d1dbe0bf407384ed1d661eda099c5c100b601741cb88e1070e02b419d894f019e14441b98f6f019713cc49f4015802a17042a0854e802b02bc00a8387015a0cec057805f00ba016c1db800b237e47947c980cb10aa26fc4c1890113663a040988843083621cc77240cb870e02b41db83d306de017402f91e51f26032c8d88237237e002c3ef821d0266106c7d1887311e644ec47c4133870e02b419780af06263a046ea882f1096213c2ce83e9136a067c744412f815e0e1c056833b10a60edc02e80590bee0a7412c884a815f02b41e08133025e02ba10ec259015a0cec10e840f135e08762f685f7136d04be097821c881f02b419d8259136108762a5840f015a017402c82691166087447088e905390e1e293838704e5149e1c380ad00ba016414d829f046e0eaca2e440f878202b21dcc6c723ed0e1e056805d00b20edc14f42738a96) (q (ReplayFast.packedGroup 6 0x320a038ce7100be17dc0388765a6d62ec2038c05f0bee255c0388d251a9e316c33a8fd90b3e0d1c40388010cca1454698407180be17dc4ab876500e2203e2b48cec8b23164414e407192ae3f6440388110ee21e6c2b1903907c201c411b90c50cca31423b2c5630cca28da2a3c3ab067210b2231c68f04fe0ec4383854708c51c1e1a9947680bf017c55e8d450be2350422589570cca2a72370c185022d19965028455089a00cc48485af1545017e02f86018ad2342a2bac6410c7e035a02fcabd1ce2017c55e83d712ae13b20e3c04d2295017e02f815f8d26047e2b4900c80bf18042df8abd0bfa017c31f827f12ae047c1f084030802035c9dd807502be08dc14d831301e603f420587930f0615a40d48173128e30e20afd24d0e0e077c0f7831713fe278485283dd01324b6208fd3bb0bfa017c2a0811f038e14a4038cfd9101e1b8433a93cf04fe255c0f792d506260a6c030807102be20fc09592ec8a5315a4510411f84fe17f411b811f038f15a4673411f8cea3f646ef8807100a203c408877120421b843cd835b218a19941a1891313fe4bb40f781eb2072047c09592d50a52057c18a81c70ae91c1e7ea840a8c0317f42a5805e8b7f15a463e438580ea0e122c8c63f279e09fc347807100ea20fc1cc839d0802460a2a3c2571231112e66485fd1a890f3699d8ccc870f055477c428ba15a425a09ec28b05cd033e067867f11fe04f2171d26f057507860f2844a827b04f402f80cf26124e8c9d486290a860e1c0f083cd0c5a0b8a1e6cb7918e22c3418ec34727b90b8e314854303c20b8c4a288fd068e15a45e78cb307c61642171cb1f19962f5437d8ccd0b3a08761f183cc83c32dbc5dd8c2d1b262bf209ec05f019e4c2409e41c98b124b6c0ea855c827b017c067813d0d7e221c31088230cfe0ccc32d939713d212f209ed30927461afc4118543027a4ea410e8a95140229da09eca8716de309c5dd8c230e0e4ea44fc412f8b1e12f2067c0cf025e2aac55b412f819e04f45928c3119b204bc02f86bf07ae3f949008cb719c207244a581e10c022f7a0f0c2a514da0d241e8817303c2331c4cc87650ac107862cf9291265e1fb209ec12f03c2017a067c9b5025e017c35f82e30d1618a41fd8d5d063a1804067856b184e2c7c2a38b87199a16742f6823f027a16fa067c05f0d7e04bc3458d5d07f60c743168629156a296455980cf0bda19cc92342e380be04bc4da82e303c225443c489af0d7e0f5c90089f1137215a49858b1893e30d245568b8685c704bc02f802505c626ba300c05f07f61afc1eb86012195072601282e2825f26fc4da812f13e2017c0e4878913720e7c2a2862d142d2ab658f93dd1999285e5918cbd13b308fc7aa8fd8938b087455641c980be1afc41189ae825f27c40e4805f025e276435f8823138a15b4508412f942a017c09790bd0c5a285a4f8c9f1123a26d40e48b2116ee26bc2a2805f1b460f6c5e88699100e1e0c817839f02e618b46158df317b12dde293805e9643017c17189c4839307244d745c38d12160c35d41c982a6017c17189b5039226fa2e0c2a5276907262e086bf1046072459089b9047e43143ba87770f9e204434c865d0b852c865b7823f217a18b461541c98d122c345728b1f15fa07bc2b181c9163917060a985508393160c6dd81c90d750b8e35f83db0b82221c17185511b020b7c9c8405f80be26ba383c1e70e0d2c6e1e089ba956304c47714aaf90320b92556caad0aca2aa2490c687124219ba555c56b19a1280655789c506e62aaa4d7c9af13e315b42b58cac93d319fc2c391591b020d54a5a8e3b0cdd26c62fb8126935f2abc2b48aa88bd3160c2f4498186c6092408b891492870c9419880d6915301e414d47d78d5a1aa2396c1cd029d09762c580d681db0bcc7b1405f81da017c33f83d70d821aa412e81b10096116c90590f1006a10dc1fd83bb298109766c0915907ae21142a182050e5a06bc12e867f28aa161c1e589430c820ebc1dd863d15320d548ce425d8cfe1b0447984df0c7618fc12e901b0e451cb60fe82050cfe0f5c36086a9118e012c87581a10ac2116c9df90f107f6105c1b794c084bb097435d45e587f65314473405d80ba06ba076c05f07ae1b0435480ed0bca189235bc3d709d917961eb86c10bca15441eb820303621b0432991a48bcb1aa472f939105be153e305881288674d9c35d42dfa8822edc3bf40ed80be0f5c36086a901da1a242a8820306be06c404d82df118e116c219802f0d6e09762ad944081db03b402f83d70d821aa430e854f04ba154410181b101360b7c22d843307f62a622a7c05f07ae21142a781af03623604a2a454f81da017c1eb809b08b613b454c40ed80be0f5c36086a90c3a1cb417193d301d90b8e2a8825da506204a076c05f07ae03b40d781b103965154910825d297103b602f83d70d821aa417191d280bf03b42a6805f1239107e2b48c6680bf017c1e443a9854a4dbc969938a80bf03b436589b5075203b43c488fd0a86017c4a28317047e14443eb8bd513e21e549dc405f883e19fc35e85430a9e017a20fc67f07ba260420f454f9fce18742a781731152158433794c1270d153e2f2854e928b251458f4981a7ee2a6422d81d700361dfa4a8cbd50ad22f3a4a2caf116360dcc4ec48fd970e2d844f483730a862e123c4c789184d) (ReplayFast.packedGroup 6 0x18b402f80dd0d32201c40287830ef227645ac8bb9155a347c51d8821192d27663168a37017a114c02f89d90ad22a041b38be718fa4af46844a6d946e1afc4ab8fe507ae239c328883c946f02f4229862d14da28dc55e4a6d957a17b45364a2d8bda28b25fbc5a325092f7e2c4855a8ca31afc1ff81fd0ca200d25eec6bf176e21ca5dccc550bda315a06ec67301b92e0e1db8aaa96b3017c60485ed180d2c865c188e095fb0cec150888f053d2aae1ed8369152b1154226884e94ff2efc2b48bbc942f526412b8a1694f31cfca279340942f0f6c45948e195fa29e42b48a7e85bf4e5c47040dd8cea19dc5fb40bd81ba0b7c50b80bd0be20f2216fca17152a2aac1ee82de95572a54555861f2976285c22884591642255c3c483cd265a00cc5518c7900de4fba590c05f12ae2f3c996856500662a8c5e94aab942e033a54ac9af142f285c2fe85f501ba2c8250bc0dd142e2aac2fa85fb07ba464454a4aab942e0374555861f2976116422885f500be255c996803315462d6499e8bb917af15942b48d2c97732cbc63f806f18752d669af8c08955717d42fd80dd152b2a545554ac38d7e393a50bc0dd142d0b7e8c880ce81bb0b7c0678ac301ba2b4612c884b92ae212a06ecac305be017c31680cf0b4e1a1c06e866f29822a8c1aa904d1f264d34978881281bb2ee406e41ab878206aa561c2df135d1bfe37f8ac30aca2b4237fc56d0ace33e211ac2791fc608d2225cd59182a2d64630806f19490b7e22580ab0c5a0b7c2fe805f0e3e17f431682df00be1bfa55bc25907e11bfe5e88bd70ad23454599806f19050b7e37f844b0d262adc1eb86c10aa2169c31f92e92286204c9c8811505bd2f5e2b48c3e97a315a45f64ab78c5a2ada37fc62d0bfa017c1e0812703570f5c2a2820303621bfc0d5444b8c5a17f42fd860108952e3e7eb88110f3620143bc867707c6241c96e94a308160a9c84b81f120152e36a108dcf09123e925c4c56d0ace2f8a57ec56b15f92e0e86393208b0b156c2b0866f0b0a46c257ec56d17c92b7e58a8ca3054a307a543d3ad1a852a065438c549397301c2b48be69233350c2b58ade8ec72a042b68be68e3f353c64e8c0d16a6316c037c2a5120d017e4ab805f0d1601bc372c5a908a211641d0c83f0cdd01be02f845300dd0cde1438293073909ee5bf856916f5083e28a86e480df01bc1d0813f8d261542037c54b00be255c037845104b61a2c5c7406f8d16017c4ab845908a220fc03785c70cdd01be4ab805f08a2116441f83b10d16173419b806f027e09eca34811707f6100ca2b8763041e062c35788bc841f0ec45c4813f0dc21c7c10794aa8ec7017c34585cd00de09ec1d88337027e51a4a2b845912ae114441f811702e60f841d089cb0a12106448c8b8324ae2bf499e8c351772251c5c68785054a20247c38f85090a1d8a57ec05f13960cdc09f845112ae116441f86e115f9272e345895708b2272c2288b8f907e282e2e4866e8fe71fcc216471f9c9a1ac2383c71f141501be1d889570e0e0a74037890097130cc403982a09397187c31886330d7e0ec43458957290e532c33680d7121f100ca6c480b8b4e430c220934c87431504405805f08320e844618b829017017c34584190742255c30f86bf0a6618c431984590656114499680d70066202c0a288c3171629ca1d0c54107411ac6150838105350e86345805f12ae2c8c22c8451107e384c2e485c7120205145c789cb253e2e2435883a1121e0a341448baf95660b9a5c4cb8900be255c22c8451107e384c4808145175d2e365c68366977315a42b18cab0bfa33e25d7c68b25d52e3e5c4805f1646255c22c8451107e384c4808145022e05cc3458b8b0b364cf461a8347250a0d9c2b48b8d8aca2d025c5c58313412e2620c805e956b114455a4b85975a15a45cc4b83970617c45c54b83971a17d45dc4b7799d215a46904ad78ad215b456b4b6f957e15ac67f491984b22462596c259230d2c8e34885a90c363df41d6921f265a20744664b219a9615a46884b1984b6092c01944198b4e255c22c845112111046208841895fb26bc55bc5fd024d2ad62d3845912112ace936829a875b16a4a054141875a0fe40a0839691870e941a588c294b325540f281e91479285e2fa894b942e29b219bc9570b9a058e22c890081ff0cdc07f81628fdf0cec1dc446d8ada31fa02fc94b00be1afc3148a590fde2aac0678e71104615045568d411a862d3468f85a308da3f6440386058fd61812556c5ed1a922eb45a7831d18ad2aae2fd928c8fdf296402f862912962aac738854113b24eb435f88230ad234cc6738b9718722cb43188fd9100e1e0c8a187ef256127662f686bf104615a46748b2f187627645cc4aab9296033c2fd85f5152b15a46834a59957a17b44a58a5914d92a1e2b48c3894db29b456b4a778ad2288a536c56d19fd29664a58a378bda285e2b58e72940b0f5c98e4a0183fa0f5c0c181aa93f339842ae49f18d4e51fa282c5050a0e035a200c40101ad0e361c6853e93d329c417649b586960e0c1b44999809a4dfa4a5c62d00bd25162df8c9691fb4eec5d5415f83ba035a038c44d0065017e038805f0bf6033a038c54100be17b42fb807102be352a443c4e51b1101c602f85fb00e2033a1d1c3a3242101c62a5805f1362255c35b805f0bee18d40388c9d0ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94447b8097046a154434d88070fb60c0c1cec73f136e204a181c0cf057e173c04b933d1c124cc46998677150a016c67e4235818a02ac13a8394818f031405583d904a209d406392752992216a063c455089a210a062c39d04b23a6435380c5077a0dba062c39d237e0e7412c8e990d4e2cb49c185a7012e23dc2288459060608d401480890176031c1a080c4846b213c11a803286070e742d3845908a24cac4ab884e818b23dc2288459029a00cc04280bb018a531493a94c900460824430887f10620c0c448440f817603141088868873b18b41ce43f1a89a0a621cec39d004a103c1ce83f11b46118c2358878881f0e74012839d07e221d4556809708961a5440388110fb61e0c3cd8987081e299a4c3c56b0ace15b453d48758a8a0e7643a834b0d1e0e9413f8399073a0fc44da83db024d21d651f887493035324555855090eb2604349855107e2025c5568695100a1de440387830fb6112ca4488750ad6299ca648a95027521d65208d25193a2fd460647d786961a3c1d2827f073a051490c883887e321d41f887d7027e255c23147d787e20d2c90c83a504fe1a1c1ce814512ae20e41b543f1947e0fc21fac25706dd0fc66178b8f10ea298c06783f5130e0f6c9c983f1069a0d3c40e855b0c4a1f5a4c3c763150652dc4c343f5a66223841f8823707ea4d7c9ae4a63819e173c33b8c4b14c62a5c1f8823707ea2512633c569192d298e04b86770d2a201c3c18a6327260fc41a6834f046e20749228561025304a45404a63812e19dc34a8a63185a2d442b58a6494c719dc34a88070f064c7c1bc8c2925ba37cc0cb8a62989731e404b86770d2a201c3c18c4b07b64e440948c349897025c33b869510221e6c4028779101a1b7c403878315162b3c48392dd07c637cca5184eb01020a9c154840b036a0c6c82c4c2f971e21d409f4c2d901a1b7c9c54c298cee1a5440686df00de3f4c27a8c54971f15144c08687076e20b41e986f90d8218fc2f28339086e03dc5c74c2390720dba5c7c82d171e0d3c1db83d30d0e0a8441c84751001304629f881315bf16343bf49818d0e0e541ed94c912c2304450b83db12c2532404b869b100e1f6c3c189811c12171411b884300964cf40d8881327f6450a4c0c98115be272a608c68708ea18943eb853e95bf0d0ca6483db109e4e3c6088a809303532409d90f1107226043708173266230841a48ade984331542b18c4a95072a0c6054c1582e6045a608c17315bf0f446f98ade82570d240958ddb24f20f8c54d452b826214ac7c54b83812e4c7a43ac09710ea39c41ed94c90a822e0c2a5844d08aa1a6c4218807100a08dc41c87db0ef2171455193311a66199c68f4b8f876e479243ac875147f0f4c312895d8d821aa243bc09711c22af433b931f266921d62a58a3e860704c4181485b812e257443a887727c6216a51fc097072a09fc1d291e7046e128414f83131b6a2af21cac0970d36201c3ed88e1157a2a5c7049339266e28fc1ca8c58950b35646a28ca5171e3182038c7c311ee0d3422a80708ccf28ec64b882118a9025e5428096817b15a45b14097812e02f42fb805f139502f605e854b0ccd29b66998a9c8ccf2a1404b85f10bee199c5368bb993222a3e2948a3a932319dc34c8805132215a46738d09172e258c4af8a8e932319dc34c8805175626444ca8d431a3e2a3e1a290c722f6010417ec11905f929b62a080bc8e93047c6a04667950a19dc04b85f7017a255c53683db0d32201c3c18b8308aa113442788430f8620e49c88aa3150205cc2d2cdf318f10de6547856b18a903361eb83c10406033217ec77902623e2c1bc821705fa09bc3a486cd0b4a145c33348018df20ffc35c93408e3f1a1c3374097817a152c04b41ed8d461a941734097812e017c54980bd0a8207b404b86770e3e1d944008bb900be19dc38f8693078e431c11b83450d3220443cd88050ef2025c098837904ce30442b48c83053207bc96b4c118cee1a644028779012e32745fac82118b507b604b86770e3e1d9440081ed17732904570c569144d203e6a785691a2907b633b8699100a1de4863823703d920064078d2483db0d1433b8a85012e02f4098837904ce20042b48d0b26160d9c25081ec900319dc5428bb9012e02f44ab8d4517ea4c2c3438b53065e0d146a7859f08aa11344698237092a12842d9829b0066099c55183791a621dec28a88008e3f255c05e8bb9012e2a1434c88070fb60f6c02f8b8308aa11344218839046e0944551871f0896490499f4a9397a2303216ec2dd24112a1622980bc94cf2a145708a67154a4af45494a6d817a114c5364bf98e2e48fa5facd450bda352a5f3c56315752ee604b812696b319d433b8bf4955b19d433b8bf894f7303464e856f18b529b604b8a7a93b3115422682511085025e04b86210666276451bc6bf0cb5276624e80bc8a0f19b4334811703b6076435d41818cee19cc6084103a18a4c045e040978c6218b405e8a3708a6017c4ab8181017e141c19e89f10a96150406e809717064d8422a844d02e61a644218807046e20e43ed8783030a31e499e8c35248237cc9984097817a060403a85070c5a28dc229833d0a82152c35f805f13b208146b681030d6a025c4bf914b0535060651b80bd12ae152c536854113b20f6c8a18873234a4e445ef81b1030251524ecc0bd08a6) (ReplayFast.packedGroup 6 0x19dc34b88070ee240ac0208345100a1de43c1806f07c637cc4838377021a08641228743024929f604b90a1046e49d44a9845914cf2404a434877812e04a443b93e30cee1a5c40686df0a96033c5338d45110233f2533c6770d2e203436f85690b32342a43bc8770256025c51f93e314b32a0403790269263167c82e48e591ca0964336948684bf097c16c887b88a21164427412b82562a5a2dfcb191d31107e55b8128825704a42a585bf012e19dc34a841f18d631ec4988451101a1b7c4038783012e1594647895310fe11640b98033183a0d241e882a3054a2c4c1ee8623025609341738c9d0626469a20fc451083e31e493a895310f6292e127884a90f7114404b887f02e619dc34a88070f06203413d8569183221ec9588b0e90ff50bc2ae487b8dbe04ac2cc8c828b7f025c33b8695100e1f6c094854b0b7e31ac9f68c968b7f025c9f185be9087079c589481f83ca2552131d4c908a2098a095c3dd232104a609588e1025604a42258577a6be4d1a2aac2f7103d04ae09585550aee21ec96e819c8aef04a4095844b2679155609584bf9936103e2b48c80833b2a442b58c58827731642b48c3c825704ec04b867702561a5440686df033a03142aa81290aee15041cec127135e252c7f7938b0c9212fc27a8b2a827704ec311819d117604a4538825908b21144421412b827606740628555025215dc12c948708b2114c7eb88070f0619b41ab840f072a24045458df3025630520cec5550252025c34983c7073a19dc34a88070ee215042849321135e08340938fb120563ce427a84f1033a2aea2bbca970aab04ec5688577027604a443f85a70d260f1c04b86770d2a201c3c187710a364cac1a194c1089612ec5398c351f5a40ac1f18df325ba49e42aa8e6e93b32dd40378aea90ff15dc04b86770d2a20443cd88070f061dc40c881290a3615041ca8c3514e60d241f18df325ba4c048159279081603a40208e6f0ac60e1a2ccc4f50c9115de0948c7908971a244a9873f1026160c0a48576873b3f5c40387710d2604a409d83c70c5a187c9968633050211642a0839512fa30d47328a7282770e742258fd7100e1e0c3ed813b018a04a404b85411c12292c1ca8c2100de0f8c7368b4c872b1a245c594431b7504ee43f8abd04a20f64094813b0cd60e52225c677170625121cec39d025216644ec80970cee1a54408879b100e1e0c43f80cf0896292e4f092bd13fd112e04b8a4b160a3084614844b0d7e37ea525c06f07c640e45a64599812e19dc34a88070f0621fc5c08b15192e158c60f8c910b324ac243fc09727c50e7604b839d27c62af21cec09727c62a3c04b812910fe27649f1839d03de15a496e8c38873b2a744a9839c93c713d467e49d98a8204a212ec58d04b921fe09480970a8219dc34a80cf10fe4abc63e487f900e1f6c9f68c6686030c0414045058132035a192c5050cb504fe0a79213017e073470d4129827e114c0948325181615a45f54667971229f222bc457097e1922192c129064a037404b851f8d2a21fc4034129827e114c09442fd96ea15a45b8412982520bf404b92af12890bf6094832501ba025c34a88050ef2329c3338c8c8253296409f832501ba025c34a88070f061f6c34989e30a3e276409483c705fa05344a984308253025c1ed8e0902524e424ecc0971c12292a28fc9e314b204fc19280dd0d260f744b0884513b20f1c53382fd812e1a5440387db1c12201417e85a311fa4c5c24a8ee30a3e3ea253dc9ed0ad227aa533c0970d2a201c3ed8e0914c7339c2b48d1e94632e842b48b9093c70c9406e80970d2a20143bc89e30cce28c24c3c98716ad199e1cf8d090ad2199a4ecc3dd13b128c65188d2303de4b746234a59827e114c43b4a4b96764af462242fd92ce291417e8bb4947f1afc41149f9829a053c089943493c734a44f18a4a88fb114423e42fda18e0bf48bd49ef987e005c61949e3904231924dbcbe71571255655281ef15b511b64aa8a5908d926d62308fa890c321849739281192d0e36335838c83ef03ac0fb462f81c618ba012c3d300492646a648aaa92a700bc551438f80fe0e3a457c38b1b8505d603f8174821f043c457483d87ae20f23a8c3530ea124ae0df892a912319dc4a9486981d253fa009c1bb0025001e0e0800683ef06ec0fb40178cf2005a131c26329310c9609f845310d2025c34d8807064a21fe9f889ca90f32f842b48bf2864b0314192813f10d221fc34983c7012e304c43c93df046e224243fc0970fca2d94229931f16d521a609f845310fe031404b85cf10d24abc5dc4869a18e08dc09f80c50d260f1c04b869b10221e6c4038783064a22444348b571946261e66a8c5e90d3025c34d88050ef24f844348b1691230f74422933d089a11542508aa3006609e414e487f818a21fc06285cf132227ba43fc7e5012e4aba43cc09718264f8457c487595ce4af45b842fd80821de41a288b505f921a64f18af9167a208458445a18b4216f2430ca9f139a07bc56a4325818a025c09f8693078e083479c845310f6025c9578abc804b0edc8f48024818f09f41928296818b0314063885b877a0aaa418c2ef05da0c9415e4395812e1a6c40387db072a258421885830aee204a218d33d1c1229b2181c27d064a0a62063c0c50862031a11ac0d313f1031e06280ab0c5a09d434980c707b2)) (q (ReplayFast.packedGroup 6 0x307c6308c5527722c1252fcaff186e4ee44fd4a5983ca2982522c56918ed0f4e1e98a4503de2b72525cf991b05291650783d3154d290e30e94ac94330f6415749d592860a6a046c08d02ae35a21ddc3bb13a9260e023845a9103260c4408d82922b08d46fb436b922a0daa509c047093e4c5403c4a11a886176c2ae49ef84b23df221cc4390b8918e663182a516b508d666f9373046a450a1d1c6390aa2215402382a11fe60e8c0a8817092e725cc02e49d984a20d3c4e3c05d226e25ce83c80bf0efd23a66a685691a2522d6895921a91670c141a043b7876e05244b981b0913752bc1734439a48210e2180c2a106020a72427cdb3114120067e4889a89630b54a5a84b12285160693a82d5184511be237853e87a7079c0f28c9e8777290c0f48a0e876f07344e342d5805e0b521d1c0d1017e0d0216ec3b707a620b44008257004a113445942d5896a52d2141c4b30b0100961db802484c70b94177861d2935009616a802504c60a441e988b5109d098e13183a30505098e1318283076e52fa131c283076e098c1e983b706d20b7414183b707a60eec101884e87770d3c335882d05060edc1dd83d310ee274c9c8944318210c36409877e85bb20b41868283076e0eec1e9836907ea116c221832906720d3c16e885900b90c361db94990507002c416828307a60edc4008257088222ca16ac3d306dd0a0e1db830d06520a0c16a88e904b2142443648e9a01e0a741a68280850720b41db83bb07a60a0c2ccc4750b324cac1a78c22850720b418683b707760f4c2cc932b069e308c00f8801050623a2400c3d323a50c361db83bb07a600941b7824910020c32427c6c1086d20061e9836f04ae20b41b4884f08ea0d3c335802510010b5619d82d493a70fd429042d5804a0f4c36383b7085e10dc0e7820b01760b541db862d15f9271ea468148930f056c4c34427884e216c72e8f4303363a8a003cd831bd235cc6cf8d651bca042400349879e86121c79f49839b32056c79449198c32196a472c5af265522d6a54836e9137338c65b84f319a122067638d9490f3286450884f3142521de1fa808b088622ca186c29f13520c3443a485b90b629042788a1e81ff03fc912480f901e36da1ddc0250776154243ac7dd085921b636e80ce90b713bc27a8a2690971874949442793a6275421389c6901f3dac2438f6e86170c2c15a40ff90da03fa3eec0c101a2082a3a0c039006e000a38fc28526991b765c686dc842f085c3a6945e8dbb374c7d884871f510eee1dd91fa8b3319b41b445918be629122b3c4ef1a31147e1828642897f1a041df86a0883f2404429440f97ae33d42b18cfe873b1d0c145c9b704bf15ac2b38cf0802f166400b8ce4833b06742b68a5e833b296c2b38b2882770a9c6ba412b8d1604aa087c27f0b2101be087806f17d601bc0878569181504a611b82cc821f01bc0948097021e23842bb89570a9615144a9845110fe05cc52588790cea1a5440387830ee223840ce8be516d22f545df91d5256243141518af7046e28fc31183dd181a0b9c278813a833b15a45b18bcf177a475495890c505462bcc11b8a3f0c460f745e882e709ea04ee1898eb4821f01bc09480970a8a21e433a851e80df01bc99a813b083e043a09dc06f0fca025c08785bb097e04ec33b8697100e1dc498088110f361e0c66a840e821f0e7412f806f021e246433b80970d2e20443cd88050ef2201c3c18acf0aa606741a483e31be63f44a51840d06ee3d840cb810d14ca05f466a8729217a0a2a087c10f0cee0e7404b869710221e6c403878300de0f6c36e871f18bd1b7608786dd02511c7e1f18df3268a103236ec677012e260c34b410f8252054c037825f073a1f9404b90a10cee1a5c408879b100e1e0c4c38677012e1a5c4038783100a1de41a290432142010445a93e10476226c58483e31be63f44a5186dd06ee3d8417982ad0fba1d5c2ce810f1b0d103e33b869710221e6c403878321420d14821804107c63f443a0840a84bf097c037933484bf0e74037840f0c4619dc04b869710221e6c403878307ba097c3f290a1046e48e409d440f8252357c0948677012e1a5c40387db00de103c684933d12a6152c1cf85bd22b20d54687859b0e3d103e33b806f147e04a4407854b00b6033a1cec06f193601bc207424f81120214176421984025332095c6bf0d7501be0948545025604a433b80970d2e0864037824f12ae097c2a58451101a1b7c22c884f11ca0e741bcc5a70e3d093e33b80970d2e201c3c194c904c6212c1ed938908a2093c0b981851be630d2037c09702560864094887527c6216c1bc806f204a2d3243ac0970cee04ac98f8a590252357c10c47438ada15942b48aca8adf039c0334219843221dc09581290ade19dc04b8697101a1b7c40387830a96114453989b910fe05cc6f9888116e115be10c9321043219dc09580970d2e201c3c18a3f10ea15a44ec4219825621dc09481530e8619dc04b8697100e20443cd8783043215ac2b685670ade30da10cc0970b760864544474390ee1d0c0958677012e1a5c09481530b76064410c854b101a1b7c4f78789110230dc61f8aff10523f4a4f7c677012e1a5c0a985bb0322086440686df0fa2152c3c4888113de02ac61d4881812e15a44408c5a8e87025c0948153025621dc2dd8191043229f461a4219a142) (q (ReplayFast.packedGroup 6 0x15142254473819a1542237c6410d0e09e431f85b301ae125c19c829a88c715a45ba440187ae25721fac3f50aca22044ed43f5910227721edc11d244d0f6607c82ee86db29842b68b2a84bf0454019412d86da04b430f93830d8e0cec3198453265a0a041c883c1053104b6093836307b21a6c1b686c11efa0d8c40687d10dbe097c56089b7025a114c55f8dd9002e2aa212fc80d0dbe1f441b686c11efa0d8c12f812d08a6376499a856b135e005c67f43d986da1b047be83630e8604b42298dd901ba1a54403880d0dbe1fac99a83bd88ae2b5a096c5a70d0e04b43378def022a362c267436f8fca2b045f58857144907fe0ff836e874b1f2c14b436f840e0d3a1b6cf7d00dd0d8e7be809686b307144e84259a1e209621a7d4b104a10b762018400855702fc9b24283a1360b8213aca39095628a212cc2292339095e239913684a318f431d80d684932cfc0478cee82f30404285400782f2150c16e828302f209241a583a504fe4c3c0a3835904ea001c90891e70fae239405d887d1142247c4de82091ec90926124854502f109260bc824904a2095c6f8858324ea0a0c3468599142214fa12bc58324ea0a0c3468a1708ea29e2128c249069e0aac0bc800715a60f6c3e183f5138d09260bc82490b060a0c346855b142214fc23b86352285092614181790d1a0b74124825107b20db447b83632992258402e8099013614843208876849305e4141824904b2095c14285b1069b150422d4249800e2b4c1ed88f700ba29949c84179850605e435e84be82f30d341248179050649d4231434f8506096474c86a706dd0d360bc83bd050649d42d282490a960aac1a683db293206341fa88b522b2360440e81510ab605c42c3864110b90d360bc8249077a0aac93a85a5069a11ba124c3bd130209221a6c179077a0a0c316834c82f3175c1de82ab02f20f6c9c983f5069e25cc8174179877a175c2a588bb02f2033c00382830c5a1bfc2848fc90091175e1de898106c505e61418007015605e42d2c28310f623521dec2490db209242eb82dd077a0f6c1d289610b4922ee31a828290f3012c418487784ba14fa436c68b121d0ede2c481870ab90e46509829a85070e4414194bf27460eda42dd25d0c8520e605d8078876f0e44738885b1072095c12c839107b60a0c2a287c327220edc542897290b7216c2a5883904b20e44141885b241e0d3c12b83db29924e4443b89d3116a484c4b9855b02e2161c847886c90b70e44141898090730e4414194988c7313c44f145e98c72356a237c54b12290fce2da845a877f185c31e925487234e8c1244179937a21f448f88a112ee05e44c74363800e2b4a141c283074a0d8c34483bd0bd2160c1f9881325e229e2141c5e9077e187445d83d906c60e941de82dd08de258439f828312860e42237c36314fa17a21c8c2510c3a22ec3448a4314323f3c158809901360a6c12e839108de010a3e1c5411b010efe1f983db06c60e941de83bf05ba2b442a0939112c236045428a888e57176c25e436387e617a41de82dd07b60e944b0872b06c6169637085a48e570fcc1ed836d0db30d3c2d245e9877e175e0038cfa8b4b0ef41df872b0aa1160673392948a4f12ac77344278b0e250a1f9c007077e4c9a198c56514710c068ac90f10b710ba620290d48493001c99340c59af21aea038c18b03aa075c35d4007818a0b7413a806f0c6a03141558007077a01c20c6c589285901c6062827505ba01bc30e83d91176094434980710f8623dc335914712c2154429f8b8b15be4fda003c0c50a4e0b7406282510d26092413a83d906da01bc30e88bb152a033c3369147069e0ef400482e906260a5419891c30aa217a4284820d031a292c213888107e645fc0698deb1e06261c00342e9818a0b7413a806f0c3a0f6412882ef17f2290a124c2dd018a09d403782511ef9067642d8878818b067446180c4807700ec174419d818a0b744f7806e832f015474540c5832e067431380c4833b16040ce85a50696479c345824912ae0c022d2c629032d16060cb82dd088b18a403743a3888a16e21b5c1ef14b10da604986d90df90c06337901b06d5065e1808237032e1a2c0ce921100be0d2c337859b22162af2180c197033a479a16ac59d0bad065e0ce819705aa0f6ca4c836907ea276216ac39d032f49d416e806f0d2606740cb83db142e26441fa8031005e12d49c888b50266204c90985870aa205c431e885c832f49d416e806f0d26067416a83a3069a065c2a591591b02116c023883906010e8e31a8a7c832f0b740378693033a065c1a6c2d524ea0b7434385af0cde0d341a78581296a20e454a83a2832f0b740cb419d85ba0e940378629074a0b740378635033a0f6c9c8817305ba0ef41d289610d262a142d285411b022a2602e8a65809625ca2d2c0dd0d32201c40887830f362a2453285a50aed2a261cf840e950b0614395855114bf1a245c5472ba9920f6c2268a9510720db20cec3a505ba01bc1de819d0c6a065e0378a7d152e2af406e86990aa617fc408879b100a1de44038783024e238452f92dd1be6065c3954a5fa966297a53ec5410bd106760378635157a29f40ce8a9a94fb19cc207419d833a1bfc5458a7d0ccd2a0e1a483e324f129f61f193c88e5719dc96e8349120e0f8c6f994a324f24f240da810d02fa1cac1704a6593fe) (ReplayFast.packedGroup 6 0x9fc0a083fb040e15d2234c8011aa6159c6714247848e3802231c58701ad117e23483fb110e1b045db87b70df2035a103c2070a8d10de159812087b7022404282ea8357026c2cc41338f0610da06ec00701b90486a27813281bb03740908127012e1874200412181ba025c093893701ba17dc3b285f702424c2c549412187b60d9a06ec1ab0d82049c06e832f0242080c200861d024e1a6c40387710d26117c33b8463092e0e7c862931f12ae08dc99f8d0f08ee254c0c6855108aa11342378032892f1a6c40387db091f382461e4463a63e340222fc7db1c122faa101c3d70782080a090c0dd0356049c200861d0d36201c3b88783065e1b041eb845f0cee0d142b48463073e431498f8237267a352434386411192098c0b981a10241118e40387db1c12316222fc7db0ad238246054437a77a251a06ec0dd0d36201c0d58671024e16ec21b84010c4a0e7c31a8b2e886f03740d581270b761004312869b100e19c42b4839f0c6a2d3a1edc56916a506ae34d88070fb6049c20081ab0c3a0f3e70487e48357049c20080dd0b7618941ed8b63035627ac45c84010d3620143bc8b7114e628042a783cf17210f6e06e869b0a42049c4028779080206ac2dd862508c620b453985691402153c4f68ba1079f1f8c1f083cf067209421e7c6c11ada094206ec12707ae0cec51f840113460f3c31883db0bca01d431686b90d6a123c2ad854101ba1a54403880d0fb61fac3e884370ce212fa21bc7e50b3e40a49da823715da529c14d43db880219444168750879f16ec09383d7147e268c4818693019e125c31685770cee1a5440387db14e619c49f68e0316b90ef6538874686df4284333436d8b3a2e6a093c007023608dc590411b82360c3c55e411b824e046c02f836d073e18d45b741278236017c093836da55e4cd2093c39f0c6a2b5a08dc1271362046a093c127023617b43168b6e8237238433b811b152e001c990806f0bfe4f8434b8807100a1e0c3bc839f0f0e381a093c11b00de001c99085690ada238454b81270bda18b456b41278cee17fc9f08697100e20143c18779151a528c1cf876a82370c3c08d8abc824349241e7411b8d82049c1ea811b015a025a08dc127065e0f54360811b0c8204841e08653163610dc1ff863f104904860938d5d000e048434d88070fb61dc49448e0906dd046e08d81210ad60e7c55f41218ad2046e0938d5d0d820db42e7883d077a2aec5f28677244e224434a8121023651d4403880516361f6c3c1877907c216849bd8c3708be45921dec1271aba15b4470867725124c7c56c436d824e0f546ae86c1107a0db438b83bd143e2aec1ed8be48e2f0f0438b43bd8d36201c40687eb0dbe0ef4056933486db049c6ae86210fb9049e1b680970bee18a4093436d907a20dc41e869b100e19c41b648378ad221b238bc32f106e0a8414c87171bf121b643693e1165521b62b593e114b520f60039320906f0f54197861d25ed20c61d5827f0f624fe4a7b4825906e2aba3eec32f07aa4a4c5fc82e68faf0ce4194882d01ad177e00385de8a5719f429545e3800e178a03bc00700ed1f0e003914a8f1703ac3c547518c6220f2332d2750cc904ce2af8132889f0d442274743a2b20d5237cc20708591b6626f860f89ca156a2c5c99f0ad225a2262c0fb2855123e41283f5a9823aba187c017015604b400b830f0573114c34793830b4e09fc15c880b08b2502c23a80bb116622a217cd27512110ae61d893831d0609fc14e80f9116504f62c58942802f114c349812d061e005c37c82b90a120fd41ee8845117a1164228883f0d16188c0c8837106c619bc2d6890110620414a1a8099027a15440218211028a2ebc440831324c2250c0ce84c51ebe37a47788f431d463e44020860f01c60be4247413d87ba44b436c83b1281e49b409e46d98d161abc88c43f5802e1be409683630d36201c3f5868b0bae30d4207933d097e0a949b742b9802e1afc41186f9002e521c336861f08b204b434586932322175c31982b90d7e0d8c4ab8a670db2284c2a885330c6238cc0a2832b034a068c01183f48db31afc1d8886d299621ca2ebc95324ea116448086d8802f0a2c34993690e860d8c34d880d0dbe1f4440387eb0df20a2c2eb9335024e005c2a589ae8e870c3c0038ac30dff0f7c8c846f9825a1a2c372d4b10dc91b6622883a0851729f41458a7d0e85175e99a83bd877a049a00bc0171295169628a8d868407080c21b430f88a60c3a23ac45908a2107a187cf7d025a0c3c36083fb0d160c1419d847521a9166600d805c88eb1a3c13f83ab12da5014405430f825a0c3c2d28e82873300cc23a853e861f0c3c1eb812d0d820fec865430f9efa04b42d2830f0d820fec345842d0fba166486a430f8b4a3df4096889f0bae1b041fd868b1b12221c86a842d061e15147fa839908b21d422ebc5a50b3116c69fc94f7072d16961d5812c8b33187c36394cb285511ce1fd868b0df104b67be806f25460d8c00384731efa04b42cc845900de0f5c53f869b100e1e0c89b81730b4a15a45f592b115e5169660592b115ed16665b185218ad22da2239c4731efa4a8c0374473825a3df4037847307ae0d8c003867714e61a5c403933d186a1e0c25f92b102e64e4225fd385269111ce0968f7d08e5125e225855088e71164229806f07ae1a4c45a847308ef)))) (q (q (ReplayFast.packedGroup 6 0x11ec06c81df0e12261c39b87bf0eda13f43c684c1043f3c2c10f8f6c8edb04042cb8f6e8ddf11ec07780f11b6e3c9c4c390f5002603c479380f31ece1bbc3b6878b0ffe12b2317c51b0a6218bc764478b81e63d9c08084af1edd1b5e1f0840910d210b449144ad8d723da223fc8bf0027004c223c1011ede3dc42ca8f2701ee03f414f40139ee2004c7b584471c6e11fc79380f7007625047b6403b81fa3d9c07b8db700fa015c0808f6f099611ec06c80c3017e02eca708e3f1ec6110c17984b90bfe12b43ab90990eb61bac8708ed51aae00ec0e08ec902a60134785811110a512b616182f300ae0ab490a82151e8e2074281884f0382071478581111d9111fe03e805702023dbc265847b01b206ec23f878b212a1c246db80f9095e3d9a23fc1011ede132c23d88f11b6e03e47b382f31ec61b5c3df87bd21261ed4a708f6d087613042b9847f095a148c7858553031e3b22478c1011ede132c23d80d90e121efc26184fc8f77154c781470988f61bac4c08d56895f191c7b9444781e603bc14f403b9b6e00ec7a340139ee2004c2578f6d088e1c2471b80f30f751c267b88013095e3db422387091b6e03e43ddcf6705e6267a384c0b302023dbc265847b01b21c247b380fd1e4e3a3c0ad819b22d2355a384c47b0dae1efc281c6eb1aa912be0808f6f0996140c3df87bd0dd61bd42578f6701e603f471b8f2709822622257c47b02023dbc17b82f31ed212bc71b84c11aaa36dc07b89891e4d12be7b181011ede03bc6db8f73095e3d1c16b88f08a0711ec0808f6f01b213f42608e3701e6140c7b3401382023dbc7b884cb08f601a471b80ef01e603c47b385031b6e014479381011ede132c23d80d90f76004c051815302b23c2c29a893a802701443df87bb0dd6004c00080668daf11ec08085031edd01a60808f6f1ee2132c23d80d9018601f40348ec900a607143d987090f761f1c27e84c11eda3fb42a995250af501a60808f6f1ee2132c23d80d90186030405d86d71e4e03dca8d8db71ece00dc03486f10f82140e2818f72928336dc01b81011ede132c23d93748daf1b5c28d80c3238d1b5e7b881bb00fa04047b784cb08f6036436b87b327861eec2a984fd0982274a36bc47b00a236dc03a8535128111ee24181011ede030c4e38f73091636dc07c80ef01ee11048e388bf1ece38dc793847b0a3614d47b886470b2a06ec76480530dae27448cf46d782023dbc265807d01b21b5c9e184c10aa6274e7f68f6c93a30bcc7b186351b59271e08089bd9ede3dac4dbc4851ee519567858ec902ce19524d8c1671d91267e0918f6293233dac4c7c4891ee50406080945a9313369c74749879e4e36dc4c0c15b1d1d05061d58140906b22cc86342c9859220d43af497380be4f824b4ceb50b2e3dd24aed413006525560e88718886f18741ee82ef227a026c21b494b88164e64326492d846e0d8a0f3c1e7141909c673d8e851cfa35dc744848b04e1247e0b6820c922b1a8c1ee8099288e5332173d0a5128e08dc3c182e70f264102328c6510ea1045e3368116921f0dc4484c1311207120c92b81531dda1cb44968f3f1d42056c6f0453b893a47da046c08d076619fc4bf408d800e02340cbcb9f0ad22eca046c285000e005c47e8007073e2e1202ac08d00aa065a290c339065e4694502445fa962001c481845f0c3652c41d5853b03fe148222fd4b10756117a481cb23089d23de0048e9c91c3081406b471fa05a40222a7c5a70d021c7a1d7c3af0a9d235635e88bc87730eac1dc48c384aa0c3a45dc2371ef922e66548569197122ce11b830e915321740d44839861e033a130c01910710936130824d00651d063a08066914319a4336946d28d1214e0a5885302911cbe113872e913f19bc11481151039207e02b8083099a42520f3c95503ce207c64e472b8cfe1af42ed872b25b521e6026887891230374037487d844a001c132487b847e21ea224c44908f121ee0038b6c90ef025c34b486d818202fc202472b83b21caa427c0df1d751346389879f0a4613444c48f76907b073c0e892da906f23ac515483185620bb2155c2ab28291a860d886a1035d12de75784b6904b4fec96448019d0a36ac0ab8eb88fe7014402b8dcc8e9b0bd43a647dd83861c823e8d1fb0aa11ec61a9901e8d8b2c549d38b4c87e351141f845b18d160fec2d88d88889f1d1c362844f0ed70eac239444f8756113a362c6c50aa11d363a692c08e8f0eac3458d5d0a9e1b140e3871782364c9a37cc84f137906560ca8eff032a388473b46a183961c62342c93f05c9159e34885668ccf0d4c7174653973e31046898b351a2e0d1c5fb44738c6611cc1fd8d8906761fcc4f8444f8d1611cc1fd88870d4e219422793f90cde16a43dc43ad8c3e4cb47be83ad103a50c21dcc63306760fec6c487f30771153e1eb84728a77221c6c483fb0a9e3fd40ed946b108d05066c483fb0d16050429d42c5858a3dfa2c8c5911429168634286a10d463a642d3827f218650242208b1883cb0794563458f8ad645321fcc3d508e501560018055058e3a420a3c3f9028e0e5a2b6ca69023a279a29dc7b11b6214ec418456786a651f22a3c14703a247ba290c3fb0a42151c128454f910e163c6c445218b123622123c351048d125e9fe937888ef4d646a8446f86a209dc114926f1599081e9ad8d528283) (ReplayFast.packedGroup 6 0x5243768f710e7225e20acc1bd006e1c4c39287b320e648b417883ed06e210147b441519aae036c8c0414b89ca035a0a4c0eb006e355c37486ed0dea1ce4919878d043d04063ef8f6881fb36dc01b910c81f303ac2ca84d10e661842076c19d1edd01865108a290bda288a02cd11d1aad00fe5178a2d146500de01b8f6f001a506401b849d1edd00de01f80611ed6015c01b80591e4e054c006820b041a06cc0e581d1039e101c7858f711ed201fc07686db225e0afc2aa8f6681db0164793800d02a600fc10581cd09fa3b2201fc0611ed6132402b803709ce01647938153001a06847478f0b007e36dc407815700723b240e68211016601647938153001a073410881c1037e3dc47b483fb0bb502ce2038db701ce01fc059841308463da47b382f7263502ce025800d21d63d1c8d2920b05b63d9c4c98f6280c300dc0a980610936010a030c0611b6d028e415829e80c3110474781571d9214d424a934a806f00340a980371d92004c27e403781460164793815300c200fc6db80370aa20734059814e81b31f2c79340378906016479380611c6e054c05181cd0296009c006803701b102ce4858496806f130401b40618a6a38dc02c8f27039a054c0308e8f007a510c78581990146052401380910036146c07084e7001a3dac02b80b31eda1e842418079101d02ce02c8f27039a054c74794431e1606640a48105005a242c7b4906d066a3d8a030c0a300b23c9c0a9890b1c6e028c05981911d1e00f42b3851b00b23c9c0e681530e9601847b98957001a3dac24287a101b33db418284df0cb102ce747856706e2016479381cd02a60034104840708363da43a5879106a23c2c0cc90e51ec60bfc15e944b0c3a14e2051c0591e4e1f2c14f406981c2385c0494037806e53b437486f501c201a40494091899621ac7b840698322082a02cc9811b6e00fe0a9803b801a004e250804712fa0a449f2400d8076016471b80ef130e016471b80ef1b6e01440798f67001a3dc401d8f27037604047b78595007e132c009847b01b202fc87a86e70dda1bc439c87c1244207e44018f0b062a028a02cce8f02023dbc0068f7100763c9c2ca84cb08f6036401e819b01da4f2c049403b8026030c05f80c1103203f471b8f67056a00ec37b80bf0182030c40c8e3701ee36dc01f81011ede13a47818f6c80773a3c05f80c10186206471b80f71b6e00347b8801308f6424c3758d5702ae3b24089830900c2146c7b58573007500fe00685530aba00fc0c88013017e46c201fc059007d01860898535061101660068446807f016479380f7007e38dc0068f7100c202cc03489411ed600ee01d8f6c80c304047b7847b001a3dc4265803f1c6e016479380f71b6e03f47b38061002615ec28d80911d9222bc7b482f708fd018628187cc80b304047b7800d1ee2132c00980d9017e16540dd80611ed2016476480910af61f3484194971d1d02460068f710186146c29191c71ed501860068f7102023dbc2ca803f1c6e01840fb84091ece03e44788db680c300347b881bb02023dbc2ca84cb0e66084c2be403f82023dbc0068f710996004c06c80bf01de03cc0788db71ece3c9c0288595007e01647b4842d08120bdc0fb8733125e01b202cc113037622bc1c5851b029215ec0a987c70e7607d201fc1011ede00347b880f11e4e165407780d91d92056430887370dd618ba006c03f1e4e11ec0808f6f01b200346db80f901de3d9c71b88bf09423dac02b84c900b23a3c01e864701221bcc36b84ac80b3066c747400d807e3c9c0068ec9036e018402c8051002604047b780d9117e3dac264870901e63d9c27f86eb1d763d8c1188151010601fc7b68f0b022a00120a8c4ad00c200fc79388bf1ed61c240798f6702023dbc264805900a221a4373862e801b018402c8051007e3c9c006801308f604047b780d9017e22bc08981511ed20d447478039117e019c7b586e709921c2407980051ece3db4041886880b300fc00680130cda19ac05f815300b2056201fc00d002619b433580bf01ee36dc01f815300b212bc764403f8176030c060882f1ece02fc40c8e3701ee36dc23d81011ede00fc2608f6d088614f478586470fe20664747403f88f6355c37486f500260304811803f057e089a15ac2bf058e089e1618f471ec6089c15a4647802619ac06082bf0586191a006c1011ede003426488bf1ed5191e7cf8f628c5f36dc27fc47b21e9003635c800c89fb36dc257c1571d1d11fe6db803700fa11ec06c8720801b3da405d80c301820034793882f1ece0bdc2578e3701ee36dc01b807d08f6036429887dd1d9100367b4851b08f603640dc847f1b6e03e47b382f70a5e14c47b58ec9001a0554747447f820211fc7b744af82023dbc07780f11b6e3c9c23fc52f0c5e3daa076c10109863dba009c4fd01ee3c9c07c8f670dde38dc03e81011ede11fc7b584c900ae004c06c84af09823db42218f370a7a154c78581b51d1e107483a870529c203b2257c4fd01f23d9c3778e3702023dbc23f8f6b099211ec06c86471e8e00fc37e87c1095e13fa323c4fd094203e47b3847b02023dbc06785cb1ee6191c51b83c889fb1bbc71b847f1ed636dc3b681011ede132423d80d91aaa00dc37486f10dea1f04049856b09f91db63778e3702023dbc00984c11eda38fc83b47099c6e36dc0808f6f0992)) (q (ReplayFast.packedGroup 6 0x19c373879d09aa154c9ca405180263c9c0e8800d09ae143c4ab887280771e943d490010de202a4a1e40159d9200547b78f6b00263c9c0288e370076003c7b68037093a07dc4c7805880a33b2400a8f6f00263c9c8e281a70f96127432b8508802b003c7b680131e4e130471b804b133615640c88f0b002a039c01dc7cb1b6d00560de8e8f020e3dac0098f27001e3db400a871521061c9c40f817d05e2155c7b881d109ca206200ac1bd09ce3a3c083800f1eda3dac266805700263c9c04180371eee3dc40e887cb1b6e203c01c80670166056437340139d1e00dc0068013037600547b7809101d6165471b91c3032207d439b908300a23dac01d81be80a3004c0dd80151ede165401b80eb012238dc00691c3032207d439b9083009641e4028857103be003c747844108b6156c1af818f1d92525c28d80ab24ad00ee0288015012238dc7b5803b101e059c021403b801e3db421d86eb212600547b780eb1d1e00dc0ae803b284a36da028c483002a024471b80131ede165407581bb006e003425080fd0e6e02540fa403b802606cc01d4015802a120c0069418802b01b47858087002a074c02894dd1b6d01460078f6d00263a3c01b800d00a200e407180670dce08bc17884d901ad00560098e8f006e3b240498db70072038c03386e70e26134400a4093893a127c0fc8545117101b6009800f1eda3a3c01b81090aae178420e8db70e52127c84181671d923ddc00ad4971ed6146c74340139ee222fc7b58013002a26dc7b7401580da3dc2009cf7100260034a0a80371d1e3dc400a8db70072038c03386e70e4a1c4c0078f6d117e3dac26680570106024471b809f1d92041c0db81370f66024c0eb81dd1e163da41f6908c813f3dc40488e37010a22fc7b580371d1e00546db803901c6019c373800d03b6024c0dc8100812702140078f6d099a015c041800d0f660bc40a54015801a01b40488e37012a01b40488e371ede005445f8f6b03be024c78581d709ca0214075800f1eda133402b8083001a035c17887050e720702049c00d008e05cc8e1835f20f10246747819b012501b600684d70026142a00ac1b5036e1952009c483001e3db445f8f6b099a015c0418e8f006e003424e84a11ede36dc075803900ce255c07e86e70e521c4c3ef8f69037221a4a7e8f63002a075c0ed8f0b1d9204240c9908d03e640ec09b401181a23dbc6db80e700a200340518f6903860a7c048883329fa3d8a007ce8f006e003c71b801101da3dac0e78f6f012603840cd81991e4e3c2c3e58db7101e1d0437380131d9213442e98f7080270444184400f9d1e00dc006806d0096027c0c880131b6e00e40078483093a3dbc07380670dd2417c2a58125020e0424764893b1e15003e006800f1ede134c285400f801a4694025809f0886231c2dd8e8f002636dc01c819100da03b47b582bf011600dc24380e700ce1ba482f8731024a0414007824d048a3d1a009c04b001a027c8d283dd0942004c463854d0156464412a81cf002e11a47b740958322470a049cf6f01c23a3c01e8037012636dc04a8f6d245248ca04ac0931b6e3dbc747803d006e0044076880f02a1024e7b780e11d1e00dc00684a10f96004c79381671d9202547b584c901f23db406d80110125036e01e83868127022c06d8f6f01c216547b884dd04563c2c04984ef09e60f22049c0531d1e00f401b800d0126205c49582f102be3da207cc1b70982165c39a40958f963c9c006801302ce3b240db8f6f1d1e00dc45f80951ee203b42ca8f6d09821cd206dcf6f01c23a3c01e800d01b603e428d87cb0026004479381671eda3b2426094972372024a04ace8f007a00dc29785351ee23b24386809481f3036c3228f6f01c23a3c01e80f91ed6126c7fe8f6d0982131c04986fd0f8214043e588bf1e4e16547b840f99ede036c7478037001a1f2c0098f2702ce3b2408380f91eda130429240f981b6003400981671d921f2c7938f6f136e110c7b7803701f224947b840db9ede3a3c01e80371b6e036c0a8c4c302a103b624a8ffc81b73dbc6db848b1ee5025674780370a3614d4a498ec880db00348d28a71006e150446385452322143407640118886146c0458037001a01f404a8483092a128424e8f6b1b6e1fcc7b780e71aae1324373879f08ce004410f84df1d9214c47b880db1e4e01b432c40958a363a3c01b800d012a082494c85351ee23b240e2943d20021bb46ab820a812b02540e78f6e812b003404a820b841636da04ac0e104263dac2648e8f007a110c28d8037206a019c38886e70f3e119c008821f1d9214c47b880db1e4e089c04a8f0a81b73a3c0cd859501b5089e28d84431ed6084c07080371d1e00f403384c90dce1e7c2338011043e3b240e985311ee2015c03e808b001a137c06b806d80c60bc40368f68843f00dc81a900112523ddc785853d1ee1084e273800d101e082e2a280128413120c94c8f712152120c26d8ffd001a3fb42a982090a163dba104c51b1d1e00dc00684cb0a6a3b241ac84f70b2a13bc1048f271c6e06848e1420980fa3a3c01b800d020e07143d1943d05e21c541e586f51b4e3c9a0fcc51b1d923a1c7b5843f104d07de006915d282a22520e7c4d3001a0bea0e0c037060a0c447b38f6901d2447a0dfcec9020e3dda0d9c523136105268fb8291290d036e06d80371aae) (q (ReplayFast.packedGroup 6 0xccc9c6839082bb05640a69309176105665d98673029a2ec40358a3f02b22eac2ce8fdf023505660358151947e2b0a0a6c14d175605445d986bd00d622f4990414d829a2e1c2ce88a317290546461806a829b15245d9839f08a62eaa035c06b17664f040ac8013829a01ac5d9867f0d7a1fe40a88bad1742118453d8013176217cc4878b6882b301ac2a68bb2802718a400941518c6a004a0a7c681101504de1d985a0802705345d0806b176604dc46d8b7f0fca2bac9d486cb14f62da4009805a829b01ac2a18bb2826f01ac5d98bad026e1a0c47f8b7f0d961f942d18aeb16d2053402d4137975a01ac5d9813717622e840a783b3078a2da453d813102224f020a7c06b23f62eca09bc13700b5053637d821c826f1f940358bb315d64c245b4929d27522dfc53d80130a862e82035d32100d62eb409b839f175504de0358bad0ce62bac09b861b08022dfc3148bb10be204fe6168696826f01ac5d6867315d61f9404b85a30d2e016c40382a50c0901ae31a862d176201ac5d580510fc901ae31a862d17622bac46087e5012e01ac990805b054a0c3c11b86b716fe3f2c953875e80d74c84343830f00d6254c125835506f101ae575805b00de0f5c4488bab0fca0a9409b8bad00d646445d8413797462bac02d88911756025c3f282a5061e51147c48285218640449ed8f8e825b194420041118be611844814051972a167c4518b8702222ecc02886750a822e82028c5ff00a104462cf88a32781041634492eb01f353043ea405b820a316c0038b7501da4fd45df805b122204442298c5501f231742fb80dd024e4c2c61b8b03258615941cf83dd015a152c11b8c4918ae0f1c1818637122a063406b411180b604b462a8109022104b6076805b112204462a48c5c821303b45df800716ea19dc04b8697100e1dc497c812c820b03e462e810502123152082c45300b503b60768c5d01f3152402d40ed986e016c7038565189219942298e0f18ad016e0768c5d01fa016c5df8007106a2dd202dc00716ea03b462e80fd184e017c07c830f186e08dc3168c5b2652016a07cc0ed18ba017c07e8c2718ae03e4621847d08c23ea4080c3b10aa103e607e8c5701f2316c0768c5d00be19cc34a88070ee2005c11b800716ea09541b08c370c3e11449968459075a15144fe8565023a31244318a8c81f303b462e8673184e016c61b40ed81fa309c48880f902020ecc2d0854308fa315c07689b51885040607c80fd18b6309c5df81010d02236c2a680ab183a27f45818c370a120c5c2788543188647ec098872b1dae0a24405410181f2316c2a1810081f303f4361861f0a86114498487a701f103f60888c5d01fa0ecc2a685430fa103f60888c5d000e2dd462a810501f904466138c550bf60e7c62b869b100e1f6c9f6863518b104261cf862d18ad03f62a689fd01f203b42a48543021103e607e80f918aa315c2a18549184e17bc084cc4318ae2efc6138461121103e62a180f901f903b662b8c5b1c1617cc0768c5c820f1a1c2d7866f1b021d0a082cbbf0a92309c0838105046e18d44288c58820f17e43168c5a820b153446d848313fa2efc60e872b0a86310c003813116ea3b140f0823f151a2c0c51f8c370a12316c2788ef082032efc2a48c271886315c23085f3121203f62a689fc81f3310c2a48c2702a6244430f86c3261211445df81310f4e315c92b8461000e11649968b75006603e43b78857151a4be461b93090d86187c8eb86a918b2254c1ee8c4919be04fc29340f998862efc098867d0ef24084295852d07c215c496d40ed8a92309a075c2491591039e2a48cfa81b7170469f406780ce2bea06cc11d15b900fe2a58549045a152c06c803f15c2036a071c23702350366229854b01b214a406d40e1800e28fc53d867113b5036606d854b0c5a036206dc03f0a9629042298a3b01b617b43168a3c81b7152c2a08a2b08a628ec7ec88070fb6359ca3a403f8a9600fc2298a3b01670e7ca3a403f8a8215242a580b301b6114c003803f100e1dc4a528a7b218a4f7c4ff403f8d363f6401f40db846e036c2a5830f0a51036e2a580b301b30e7c53b40c58ad227ea059c6350a82152c9b185690cea114c2a580970d2a201c3ed8a211c122892054c37f0299028e6d481551b1d027e230890e812b09d452840938d7622bc3374091800e0f7a036d1f7093e0a82033c87b182d016619d91e1085a27c41ff80fb10e5015e44580c480a32e0c3f2403b809a36fa01bc0290112006404582650c3a185a00ac031003e0992009c82124f64af2008d4431af21572007c2290b9900360068495001d00360078441001a146c9a5400d801e004c793800d09323dba006cf73007636dc007848b1172003429a8ec8801b00dc01d8db71ee6122c747803901ce019c37387130dd6139c4ab800f00263c9c006943d125207147858f7109c200441e5400f80263c9c00a8057001e058424f400f9b6e2644747803900a2003c7b68f6b006e51ca02bc0511ed6003c7b68e8f006e3dbc4de85730f521bc401d8db7007215ba028c51b00263c9c00a81cd02ca053c0098f27001a16c41084015802a00ee00980d8802b3b247b5800f1eda3a3c01b8db700720054028803b0ae501464c88db6802b36dc00a8ec91ed6146c2918f71131e004c79381d11d1e00e40078f6d1ed600dc0288f6f01ce) (ReplayFast.packedGroup 6 0x5c07c8689000e15040af819315424ba408a8355049a0acc89e401b811218d42a28a7d14e2022401391010036005c0bf83bd01f2150c30e8541006e4ba401880330226451c35486ad257500c60188088804f005c044817f077a150c0038541032a29f40188545006e4ba40138354806f16a40048188804f009c2a092e9228e044c01b92ba832b18d40444189839a083479c81270389006e0448017000e007400d835511ca0a2a0bfd289011103e600380f8819715141ca40898a8615040448dd9073a022600b80cb00de15142258088827b265c2b489648197005c9938545089633ea044d2a30d12001c2a0801703562a8201bc58d027900c6018861d0b6e0acc14b402b800e0d5200bc5410196022400b802b006e1a4412c40cb8112094c0159219002e116a044c5450a82032c044827f075625b2065c02b0112486400b845b009629c42a186910e2e02560d881af254a072c38c82628113005c01580370d220c04709401794e2188c12a824f05f629c4311802b1c26114c2a28255049e02242d6871b0b76150c01b82bf05b2005c22c84750312199c0b983ab01960f841c0943b03aa1ac444d87070e3206142848469074e02542c08a7b141e0b9c062409584e23ae46d58f4102ae0252065ca710056188c70984530a8a095422c8189006e22845d7408988b200ac70985ab14e2188c12a824f083e05148f686af253d017614d837d054100ae6ae805d06a20d4c42a866d0d22022402e835106a6032c042803308821514538802b0e7e4ffc0bf93f6805701741a8835310aa0c34015835e819729c402e802b03620d441a988550cda1a44044c58507390176015835306a200dc5388459009a115402583270a8614240d88235023614742348195264900ae1a880370d2229c401580190a8a013402588790d4642ac75382e50486106c38c402b8112151495282110112032c310802b0a8a4fec01b805d06a60d4433686910d76190c1c981b280bb02242a2820d14e24fec1a981d11032160c02e40cb811208447f385450419022601583ab07f100ae538808901961d54015834c84231a8c5388211107e0f6c21580ca84231a8c8038545041a1a8c01b8a7108820bbc2a3855904221c6406082ea81972114235403781960d4c1a8866d0c3a1a4401b801f02be0b5c2c2804d000a048c4f442d7806e057c1ce42979cc6185a0afc0190c3a29c47f3809b0b32013448a81bd0e8900de065835306a219b430e8a71006e093c019854110aa110430b8545056206240af8fe7122a216402e82d305ae0d7c177814b08520e3414b42efa7ee4ffc9b042d786a605fc9ff877e82bf032c1a8835314e2187401b824f02be00ca0c4c04307b201e201bc0cb0cda001c0c494b1006d0626065835106a600cc336818905ae057e0af839c85af187453881af10aa0b5c30b418981960d4c1a88087006606240eb844127fd0626065835106a606243bf85830241032e06585411c2601340c940cb8a82384c2da85a908b615140658e1311ca29c430e824f0a86150402580ad037a0bbc4f4861505fe29c448a88590b31032e2a2800711ca384c2d485430a82032c17b814507560cbc42591ed00861ac217bc66702e60514348823728f60cdc1d583e101fe002447b8ee31ba6055c17b8a7a8197384c2da8a7101960cbc880893e819718743488a71049e032c025884a85ff083408d81c50b520ccc004850908d23d0a17bd0a5018907161e983ba82130144862810881eb255c3188533065618a435f861f265a07148fb80f505ee0aec73480fb0c5a4c1c345800710260bfc23a854506a6282c333830f02e6194c9f3805506610bfe4ab82fb828a11d217bca71253d0bae6e382ea85e31b0419c8d6c857318ec34488f30c7a097215ac56d15dd052e0e8814a815302a433742758fc604cc3bd424982c21cb2117c82b048508a655982e4844f402402d421f800e014210ec8c70ac1084e59285ef16b5047e109821d023e351a10ec8e90bd6081a109c213043a17c43a4421d8426047c6a242138bee17b480685691a95082e2fb88e8841320f449941e9841207a2097c67f0d7a04ba0f4c9c113ae07a44ef420986d6210c52b41f983f2131c79d41f99e7a13347a041f78d86188497941f583ea15245ea85ef0bf23024606862718164fd446941f58b8a1f843bb81f3a18a016a0f0c56900a1076e3f280972051050e0a1872f0cdd074e1ee80ac839f254c1ef41cd800e0f1a0e2c6310a6618cc06b41c38cbe017c34b41c18cee06fe80e8809260224b434b40c5818a016a0dec61d106106ae1ee81aa8153044c05441bb837a3e9a0dcc1d5244106ce3468398834f16ec21c419b8bd64fc20ccc5e70bbd064e2d483f282cf17cc7e3416581560ae20afc02f0961057602f869a82b315a402d414d8a123bc2046c1571de101460468bad02ba1f940a68bb100d601440ac415d811a18d45d6415981562eaa0a6c08d0c5a2eb2046c14d011a2ecc2f880970c522ec2046c14d23f61af42e7806b275202340ac815d176217cc2298b8682bb095431183330a760e420accbab0bde4f020a6c14d176218a40ac93c102ba2da433d87e50b4605345d886bf02be2eac2de87d90f1e1f24241806b0c420ccc32d942b0baa4ed407a846105460bac5388ba082bf120c0ac867f029a2ec435f806b0c42173ca2c8df504aa))))) (q (q (q (ReplayFast.packedGroup 6 0x18a477d8cdd033e3bd478a8f0d0812165c49740a7800e0fd49c3402187663c3a000c0b5015a0004001c6131fc500060bf80b502ee1af433f8191014e000403e80810d52068c00185431c4a08ac96d8e450042164c0af83871c7a2374706417f816a05dc0bf8543045505fe33f807d01024b6c92e81d50c16101471e837b1d5e4bd20bbc4df0d7a0694354860b228502d633f80ad0322029c0008083010202d40bf8189034a06842a1854d127a3b2c9f48ed31d2605dc796418982fe02b433f807f010602047658f1282ff02b405a86bd000e01fc041808102fe3c4c78f8fe30616183431482251df6067c7838efd1e32102444188b1047e08cc49a417f815a02d435e8191014e00040418081034a0684354860d1d263cb42a1854d127a4fa476981779f1a165c1c340b58cfe020c03e80811c863f8c3069019119902b6041807d010202d4056817702fe390c1c792db24ba51040dc802d1b2e0af20bfc4df02ee02b405a817f19b619fc96d81b9096d05fe05692ce82ef02d41ee817703ae07440d64177815a13940bb415f80fa02041da8e3c815b02d41ee854300fa020433f86bd039202b4a4e8cdb06ca08ac97a86bb097a3abc1bd8e3c816b0f7405a86bd02be02b4464415f8d7a02d41ee807f010602047f380ad05b6337c78940b58d7a06841ee87e9117a1aa416d8549118e142404180811e5a3e342cb895b134a13c44a44011816a00444c2856512b5052e4b3807d0102057c0a594e11c69057e4b3812d00fa0204a708e46829717443098ea8825b020c03e8e551c7103862b5856910cd02be05789aa8023004405ad29d015f15a44ba4011935645dc33f800700a21b0403d83d7075e1aa447785430a9a15244bd80111092252409880af112e02d430d89a3132a071c4d2850912b608fc2788ec2816b020417183c31da102be2a48949010618743f4850912b6269427892831ddd00ae05785690b76018406e889101c2049c00d83dd019e17ec1cf861d26ba016c34b880710221f6c3c1879b016a08dc0158c9924723022015c5bb00c2038400d91591b02033c2fd935d0d2e201c3ed898b0b361a1c015866e81c301b406e889100c217fc2dd80e116262bdc58f86770bf61a5c1cf8807100a1e0c3bc878701f903862b480af80da037444885ff015e2bcc59583670cee1a5c40388050f061de433b8b0f15fe241ca518df325ba2a0c17081b5021a1d6483a858e815f01842dd80cf024e22441ee88450d26006c03080af013606ac02681bd0362154442e84b30c1d02be093806101ba16ec00d889107ba21148ac8d810c3a21540578617054604b41b680e1029630ec4838be8829718d4448412d98ee30cc4838be080c303740308891025a15a41cf8635193104b606e806111220e7c070c63518fd02ce5228c8880c301842b480b30a8222441cf86351a4102ce03080e10ad204b40a3854b0165051e0988a82825b22441cf8635181103860ac8061873e150403080e119ca2f84619854b07c639b450d40e180c222442ff806d0cea1a5c40388050f061de40708af30f0e2bfa070c12700c2150406e869307ba152c0e689f901c22ef455889fa81c31a4c06e88910a960734070800700da04b403086750d2e20143bc88070f0617fc3c38be516c64f7c4b482370626128415040e180c219d434b8807024e18b461d8be919fe152c1b980e0825b30fc5f68d030a96051a030c5410b761a4c2fb854b025a01843168c3f17da340c0a3c373144d018661d8be919fe0dcc030412d99d218b467640ff886e0ac404c858908c501b603680ff27c2025c02f86290bee15a49858bec80db001c03680970bee18a43b2406d81fe001c34d880d10221b7c3cd856900da4f5c3b2862d073e2e62036c06d000e09ea036c0dd00be1a6c06e805f27c2001c096876500da201c40687db0fd61b7c95681470c6a052c85e88cb0d6e29d20a5c23701ba001c02f93e1100e1f6c3f5812d0eca203436f92ad028e18f418983fb1b121b0408d80351ada255c0a541478fca4f1c0ed412d81ba017c9f083fb000e01b431487e50d36201c3f585c114d622b409640ff800e014407f897301b903fe003805101fe4f8402f85f72616303207fc445000e25cc028406d8322049c02f93e10ad6087a02cc06d00b2186419d86c702a64a740af845f01fe064c19d81890d8e255c2278325028e46340bf41939232154424f8691054211bc467418987ee21d20bfc547108d057e0a980590c4e0cec3638919093e2bf2036c93700b318b402c8afd12ae11ca02cc33b00b201d431885e52626128c4f8405981fe057c94e833b080e054c1308043031201b4a54805880db054c02180ff02be4a7419d86c7080e01b40bf80970426224c2f485ef18620a94670417f9f2e394c7c488a71b361d9c37a8f5d02fe44cc577811d1d39062647480971f2e394c7c488a705e6366c5838b5d0ed21d9c15490ad0dea09bc006828702ff3d7489981910235057e28983f0820b089c02840f98a8a0732044c06f19f500de3e5807901de06c2018c6011a89009e2c088008037150400b8a710112187407c801b0a8a1004013803128861a840af82d3032618d452f8296806329c400d80890c3a100400b8545000e00c2013ca7100361514044861d0802005c0038027006325849fb86350209009e538801b0a8a022430e840124e2) (ReplayFast.packedGroup 6 0x1c02000c00121dd0446000906a8173000405c410f80021b4a077c0010d99039e00086c881c300043d940db80021b5205ac82900b502be6bd81710459029e00b855080c34dc45ce4013814e001c030801127522e4c2b4801280c3004406d85ef01c2029c03093a9261202bc11f8543016902be053801101b617bc0308629261202bc5a3885115e902be00880db0bde0184984859d015e2f8c2b481f481b703840038ba700c2036c070930917fd0386316806081b701841a2862d00c218a40538d3d27ba2d1205ac9dd15ea027c59b40af847e217c98040a983aa075c96d40a780c207dc0088483272e018400d86bd0cfe4a749848471097901862a6806100e328d42b48a1c80c302bc8fd83c30a860ecc030807f002217e435e867f0152346c6438bf1068a029c038815708660f841ae40a980220ecc03f85f9014e04c42bb40a78022054c35e867f00ae120c190814c80c30ecc0a9807f002217e424183c300c2010c1048293052a0a342a186cf00e2029c054813117f607bc5e440a99d8a3b347088ed9042e173c08840a79d7a38b47928f2b1e6204c43a640718a8600442418d1b190e13d40f785091e8501861e18153002201fc2fc84830a861b3c6ca80710262346c0308c8680e3054c2418bfb1792018627a81ef1bd220946d74011802201c403f80a7000e29cc61a8061015208dc187807c81530d1c3148097258501863148061015e4f849ef8237023628fc054406180be0182057c00714e5029e1398caa81032ea45a493e11a7101fe9aa8d308023004403888c300e201f42fb869b100e0e7c3ed840f0c6a10c2038c07f01ce331a008c01100fe020403880af014e2d2c69d8c53192a08fc1a38317059246f469f863511d102be03f808100e2029c05791f500f902be5a180af073e18d45a240af8bee02a65a38b290ad209b498f40a7814e0c3c07340a7846e02a45a58c53192a0c5c16480a71a7d02a611b80af01522c02057c0af014e306c18b809712d2016a057c237015343143bb881101521a6a038c07f0102331c58e8c69184a0c5c03882370a222f4c02f8083827e25a4136407180fe20e46634011810201fc0388cc7184a27141a380cf0d820f5c655830f046e0d6c3bb856910221aa4136801080e3020c03880e7015b0c3c1eb86c1247901c60738083061e08dc03880a9812e029e30d85a9082a0efa038c6c10c8a42841b7868b110e0fec1d5845f00e23f8c7d18f890f723c7421a800c810701f404180dd180a0d145a5823f260646f43ba88e90fa618d469f85c118a5020e4ab83ab01062d2c629823f068e43148de877511d21f4c31a80da810717dc9ef93e1046e043c1cf8b448103001c0f08b9280ff1524655854904e501f6695856919e501de27a81ef2235018e16182c71e9d002e0b4800b0d3a0732010c37f0226434a005c16901510026a21839b1275000e250855080030004001880702ba0024010800b0c52246a005c0010012236400188070cee02d2004c003100e008400080630cee1a5c00480070c5218d446885f112cd002604080010016018c03f92a1046e3f443c281c10006201c33b869720760c4c3bd94a304ce008420386930c5218d403b800880c7000403f8081000e2294950823700560c3c47a4003800e000c3c18021001601fc04088ab1be60f4445283430d16018c056807b8b5219ba031c07f01021e0c0058df307a2198c00188a50002017c70c40038f06000a010c58b0042000404b91cd254e1fb2010c02112ce029c40387eb0f06001c0418081015e168c3044021814e201c3c180070002002c203806f00c6485c00080a7100e1e0c003809700fe02041a18063061e08dc96183d11155004630d88768017001c45b8001004201f406e800b01de01ec03e8001002219dc070891b222206fc3c240e18016000405ac697012e17c431a89668023000403f80810022236203ec0010016057203dc0b50042038430f86c71fca01ec000807d0102230c3f7932d024618a415d8dc91c8d048e3f780011186025c1b18627111e451c9f48967029604b2070c0010042037403d800b019e23d433b80e1012e17d43138966816b000402f800b0c5a38544b3407b804202d403d876a816b002c010800101ba02d4077cfd711e9038634b8000816b1b1c000807b102a187c1878fe525fe230c3f7824b10ca00bc05a80970b52189c249862b111e052a05ac08300fa020472d81231c8d002e010800b0002037405a89950ad2258a05ac001118602d44468569112d02d6070800701690386403875d010201f416682370f06444400080dd061e244a05ac00101ba201c3ae807d01022314094830f0001002e01088070f06002c001d1110005002e00588b6815f1f948888916815b001c031d139118900860108062802300441874021900e1e0c0038020814f000404b869a80c700047eb869b00be237a010c8b122222412000c0010ad6458c000c00101c221c2008c2372541000605780110001000e02d856912190006056807b00fe0204003867f016a137c000802125b649740018f17014e21b41fa80631dea499466d807f010218a466e819f1e2a3c342ca892f112e0c5c4d240a7880601ec06b837100fe020466d8f0f103203bc079838307021f9a010c001016a02b435e867f00fe020400186b902be0084053415f810201fc7888cdb0c16)) (q (ReplayFast.packedGroup 6 0xd2406f872b23f603e41e489390cf6173c06e8b79062e0f8c713840b0fca1e543cb85a90efa1b7c8a3901300ce0dd41bb938b0ba23a540ab8dc481bb1e2448e80ad019e03e41e4831701be47ec9d4893901ca0372075c0df015a2bc45b088e3178a033c9d480f912721cac1e491fb17760c5c1a380e517b6168c1649285046e05cc2e6811702c5039618b85a91efa404c0338237218a1dc41f593b681c7150c05640df81b2247406f86a3015a4c1c4a840df8d4e033c351929f0e0602b406786a7269e0f2430d83170f12037671383cc81b34a74056406180c20142056c0cf137e02b40ae88070ee203641878e650f11036600389b8815b02b400c89be815b033c4df8007015a037406c8629079103660ae880d0dbe017c096938b01b1037605685a901ba26fc0ae88070ee21a2c187823706b60d0c33740dd937e001c4618ae481b3117c5bc40ad92a226fc1878237000e431c4dc406785261732032c05122ca016a022cb0518c20c5c60f402d87ba44f407f82ae8033000c03740158c6a0054064802d003207f41284019802a0f0c00c402d800600541e18205264d00a606c80508033000c9934015802a3df400c802908a652a2014c01508be186c9968df508460a7a00cc1ff002b1b0400a83d51aba0cbc30e83db13760ff41ff89a901ee094200ac00323f623a431485ff000e101c05680151f2e0064014829f22560114729826510fa037c10a8f89114e1d4a014c2371f2e0a1c1118fe11ba645847c480e5114e1d4c5778b5b16be08848de40199f2e0a8414c8f5d22563f8472980651f11005605691fb0006001c19c8329083600547ae88d711f20ae403380191f9e0a0400e802d01ba41e41918da51615006614e824923bd00560568007002a45e472980e30052006413240e386520ce415c951f057247ec0018fa90c7621ac128951b1f6607f4771852301d503761e586d928a902b631491fb023d02360468de88007000c1ce80ad01c603740018a6c81c7057440686df01c60fec02f83d700061b046ae83ab09da4c4c21781290626192c2b1898c81c7000c1ce409382ba201c3b880e3218900d686290c71781000e93a80070006024c3a380dd1579000e04986c107ae052c001939f24ea04ac2c48587006a08144738750806b04ac2c485870fae1b040974003825649d42c485870fae1b040018035299a239a001c1510256052c349858707ae49d42c484ed0fae160c0af88c90342000c114415f800e1acc4a98a99127d0546360814d8a42080a0a5c12b0296162493a8250829704ac3608205067204be35c80348257001c6c480dd0126052c095814d02a2081405f855f07ae1b0431a81810f6e00d41f08a810aba05cc34c88070f0604cc09741518abe0634128414d8966156a0a5c55b0db2450a0a4c00711f904be72c8b6a8257362406e8093157903ee344800707ea137c25c8e3f0c6a4ba4782872f0dc5024e18780930d261b042e58fe501f5024e360830f0b96172422892690a964a8c0a59275000e0f041258b19076e04ac31a845f077e37d404984b30f6e0a7c3e5842c825708dc04b8509000e1a6c7d8880701e602d207dc4531bb2154207cc151001d03d63fd886e81e71dc48629320817707cc02840b18b1204aa057ca3f001d02861418dbc813f0a340a740918a36027a044ccd5260101a60288d5116aa0b2402d400f92ae052c00780890c5a03d435f861f0c6611442a18069067a196c07d80f9135101a63188bdd04ba035c0ec92ea801f114c0348089029618a435f861f000e1144a1580bb01221aa422c81cf1202003c019409180d2187c35f865b285603ec319808905561aec04894870b5a1ac4442409180d2187c35f865b055650ac05f80bb011211440a58459141620fc25e406988a602c40a6809100d206a2048c0f3234901a631480890122187c318845109721afc0bc9311029a04bc4ab80b12322057c23c8645034a063c03480af02921164050855082bf15845ef81a52a06175ca3785508163001c0a586fe80d30c3c04b82910dba3ea47d88e9d1ca6493c7d684c901621304034414d8d7e02243188957045d04be04885510c6211648c8828f290e0cf48d28957014324040a58007065650341ef409182961afc2a680910142521c9f981630c6204bc19580a90a0d04be35f854d0122052c30f80a127e618c4a4385ad08a218a4941845912ba1524a15865b017e03ec9df86b1025d028635f80890a9a187c22891fb0a92052c22c8a0b27e60a3c3198b190cb60b7c08a80a08123187c8fc814b01210226314814b029a19fc3458088829b19a430f84510d7e1734314814b000e49d435481cf1631052e35f8453029619a40a6861f0b9a0a442628148829b052c34586890cfe1a1c2298afd078215420a5c61f0802114c0a58dd90739052e314861f0802114422986bf105a053443f863125ea14740c3832d029600b4a15865b0b9218cc07d83b9110905360a683ff105a18b430f88730d7e0cfc32d80fb07f6104457e414d8d7e114c35d82ab0fdd052e228887f0cde18c408a91430a39050e5bd8c2d15cd04b6091830e825322640368996824708dc09187f700be0afc9c5868b0b5252c412d83a108be1a2c2d4861b119a12d463c4123a03a20240e1835a8227017c9cd40938b521b041ff825103fe1ae435a807302e2050c04940ef81de) (q (ReplayFast.packedGroup 6 0x3452070c06b000e01443b2856b147e29ba06fc05f0055036661d90c5173103362b1805080db156c008406b80da01aa065c55d002102e618a894c815f167c03bc6750b4901ae015815d100e1f6c02f806b0ad201dc7048b3080ef00ac035856900be001c1cf863500ed01ae2dd8693000e0e7c5a784bf0c6a0066035805b015e025c00c815d100e1f6c3b88783218a02e45a68d4301774ac40b988c8817308fc7048b50815f016c0358d5116aa0c74041409199de31045f78275173d020e68685691a8d018600b8a630bfe19143458007002e0afc0418b971a1a33f44af8c39012e0574001867510760d1c4038c7d013a037469989690f0604ec11b804106260c6c464817323aa251c15182a907c20f9c20481ed05ca091485f81a101321cf42879143238e0182041c5ff000e15a407680511a8e0d1c04b815d000619d48218807101a325c04e80dd14da1e0c3f587af0dbe04ec0208457119235040b98665128e02b42a883e70c7213ac9a1815309220c6c00040818aca004203ec4e3089101860fc80e0808b19fc00393070891007e4e48515138627244e689cf068a19f4134401d803a007c2dc400b8102002c11b80071641002e022808308a201f428480192962020411b8007015a11640488033001605bc0b580af1f62018475280b4815f08dc2fe876504aa44ac0d490c7030a15da005c045010200640418459012202bc03e85090a8a08dc00380ad0172002c2fe8765218e2a4a05cc451015a0a149a586dc815f1144a5880330c3616a4182917905a245c414b84df030a22a2005d4b108a200cc2a285a9046e0954066829f00161a6c40387710176158c00886e1068615a41ad81430ec9024602289270031020e0018083008a0064040869308a2073430d85a90aa202448b880fb052d024616892551fc203049f2408391860112040c30f008901f602288c3001e0116015804480ef2cbc9f08b9880a733a4511813117d10116001806f000e011464b8053191601dc08380ca80a7000c0228bcd0cee02b464b80070d3220343d7806f020e32842fa8fcd18f901164e580030d2601bc2ff80ad01b219dc0c8804515020f8c03e8699120e2a0c96e8807100a204402981b70f061de43cd8e592946102c08682f504360b8407487570eb21c748419075037615440a9813901721174107407d803615143629236808b000c03786290cee000c003869910221e6c40387830ee202b402283e319aa01f40818764808b02b415f80b5008a4d0c630404d809a1f0a03fc0d90ec501f62fe937c80ef158c008403d802216a47be86ad0ab61574355889e802300f40088c78807b4a7401e407188a2116441f4011800e29cc008854d0079004e2f980ac8023004403e8013165200f435e88bd01c9004e008803d00fa1af40728569117a2d02008c08100224d7c5fd4011802201f407c807f062e389c61a4011807a1af400980e5002201c469b81d3168501c60088071007a01dc2a1803d01ca23545a08b3706e62c0203bc03d01021af40728af503a63002008c071007a004c0408011010603ac60083170c6a2ffc2f9807717f5020e041807d807a004c03e408380e203e403f8317010618d4008803d0a8602bc0488d2d06e63132048c5f3012102be5bb8d1b0be601da041c345007a313c1f1840b0f2a1df47c585431a390206365803d81ca00f40578a6d0102004467d86730bea1a5c40387db1c050206072803d19f628fc0038011010217ec3168b4527c22e9a040c0e5007a02bc3168d34807b33ec01e88c30106020467b85691a5d02065368cfb01fe020c037815d100e1f6c04b8e08807b020c04080df007a038c5a38cfb01fe01bc0ae88070fb6025c7048b4281c733ec07f806f02ba20443cd880d0dbe025c8fa8c9127ae34aa01ec0df06ae02040418cfb01fe01bc0ae88070ee2038c008803d022e4314580403d81ca33ec07f806f02ba201c3b890c5101a1b7c04b81910c9e044c27884f916021dc43ae82cf06c200f41b44117862e045a071c8b319f5037e67d80df046e0c3c67d800701c5037e0408cfb01fe020c037815d100e1d740038b7d0fca2ba41f48b72810302040038ba8810333ec041809706ae020445980ff19f6020c037815d100e1dc4094408380fe33ec041802b02ba18d440387db0e1e103a041ca6d000e03fc67d88c30106324c5be8b11025608dc0918bc901be4282041ccfb061e33ec08f8083180605744038771000e2ea411b8129a18a3142041c11f19f616a44618129025608dc06f808315ea0574345880726a219ba041ccfb062e020a095c30f19f504a6461800716ce2ba40ae805f1859047e67d88c3000e19dc008830f046e047c2fe813f21422ba208fccfb106a2ea208bc0ff16fa431460d40ff800633ea07ac4f1015903ae5fe80f91805039673f830681c72ba40368ba481bf17f422980ac81bb046c11b8abd27be4c8206cc371024d033e2f5820a815b033c36580ac819f038c05680cf01f21af433f80df01b203d431a8d631015036645c80d901ba31bc5ec8ccb01ca24e41b98c2a81cb4ea405640dd815a4a7406e80ad019e1af445e89ae81bb02b436580cf01be02b400393a912721af435480eb0f120d2406e888915ca2c341f180ff01ca08dc2e693ef039e058a07fc0cf1efa08dc072c77303de2c7a06ec00701d602b406793a90f12) (ReplayFast.packedGroup 6 0x4d2c106812f001e298452a8a5314ba295c1b989c0827f02ac2d386810cde04fc228895702861a8c3528e990b7e045412b414391b61534340845108a6150c3d3847910161a9c9fd8f4d033104fe340845108b2114c4ab90c30b6600cc2a185dd022a4e4435386a50f4d04f64f2810913c1003e6b48113001d04ee430810903cd04e60068508825f35940898d6a825b15a40494129801a04a2095c4530a1104a624e8508824f0384004808280171a1c036863f001502b624680ac82471244056412188ba02b208fc4850159046e24380ac822f122c0564113891202b2086c4f50159042e23080ac821317e405640fd8aa612ea07dc553031500462b0801081b3060c0084075896a0042039c5890021018e2c3801080bb003486a4059801a216a00ec00700b1003e07d800f1c820b04725400f80c60b12006c00f26120364007863124ea003405f80f906561afc007805d002e00742e1405d801e18a4345862d0f621afc318805d1046450ca5a405d801e4c243169275001a1a2c00381c70c52017403a80730aa10176345805d053619bc13b83a2803b003c3458007038e49d400680bf0c5218c431986b90ab612e4757838906f6253a006c6310c660032007c00f0cfe152407c862d000e18a455091591b020074a01401b8cfe001c1fa92f4801f003c3148004801f001c07280fd01fe03f40078083047e234c1a383450035041e0ac802c8207001c07240ff809a15a404d40fd8d7e208c06640fb9e9e38c41618f5681e7025c11f809a81e313bc05640ed8aa60362075c185002102462b480968007000c04840838006020a034c00300d100a6001802881d3000c15a40e7800608b2072c003032d038e001820681c3000c47440df80061be206ec00308d103660018cfa819b000c99340c780064c8a05dc00312ed02c600189a6815f000c4d640a78006349a050c003193d02760018bee8137000c59a409780062e7a049c00319dd02060018c8480ff000c68c407780063412037c00312e101ae0018ac480c3000c56e405f80062b8a026c00316a900d60018d528063000c607402d80063102015c0031615006e0018bc28033000c577400b87ea12e2004c5ef0159001623b800380060014004800b08a601fa004c003023608dc0ae8807000e006a001c0030016006434586e5000a29b40018019001236041ee88450016091c0e9818d00561ab42ad402b918e12cc40e8943055d002600c86290006002c00480190c6a00140ae880d0f5e02b40158cfd1a8a35040b38d1e805700140ae88110f36203436f805f006201dc9eb902680130064001800b0d1611bc2a280ad0c52142401585831b76204c31a812123fa268402386dd1c7e002200cc04d003200d4001800b02ba201c3c18005147e2a04543802d0176409a026c0350032000c00580050d262a1c018806100d500d600c88c324ea0c3c1258953000e23b200cc0110056158c18782370006002c0ae88070ee2001c084400380320f742298541000a29b403b8a81000618740268b590d32201c40887710f061e6c0168035046e48e44e540038032114c00180050d2601bc5438a3f00c200c2026c01908aa091c09086ad03a500662298005009a00c400c80810be2024c2b486351a0d024e0028453009a00c42a5808100be2a0403b8a3b180e051c2a08d1e810300148138077185a1a6a03bc003000a2512026c629003100b600281488033114c015854b003200148138a81150e0a940358031000601bc01680970ad21a2c0c6863318fa2884171804d0c6207bc06b832b1e5e03c4011406b800a409c002800300de0574408879b101a1b7c04b80190ad24f5c63e4019800e1a4c00c402d800a04f2015c00514d9006e0798e06801b0b7405880d6800b00ac0018007001a078400d811b00d602041238077001a001405684550aca0044090818d084e00b2002c08102ba201c3ed800d1316166c241806b048e006c08d861d0f060f742dd85650ad200446c080fd012605cc8ea82a305da001430b4093843a06ba040c15d100e1f6c035801b02360f740068081013611540d880ad03be1f2c4c593ed1c0615a432e8693014e326c6a483b125aa1a3c063831304c50206035801b0236057440387db00be01dc00685bb1c120e7c040854b043245646c088550ad24cf46a494010ae902060358693014e113402f815d100e1f6c00685bd0b360e7c7048569267a0be46a44077801a49d4040401b805608dc02f884102b9003603b85f7001a16ec00380dc801b00ac03b85f702ba201c3ed809306960274247801b079e057440387830fb60dc403b85f700d60afc349839f119205cc70491d51a1e028413f8665001a0ec4053401b813a024c1a5806b003600442b1801102ba201499e80cd01da02bc672409d813a00442b1839f0c6a33fa04ec06b07ba2114049834b02ba201c3b887db00ee063431d8635128600b411b920501b1024e0ae88070fb601dc2fb868b133a19ba03bc07700d6001c0018b7b190628fc0498c1880ef01dc0358c3f00b628fc702407781c201dc049c093024d01de03580e301c20d1c06f801b032228fc4b5896f19da340c33a8fd9208602744028811008208dc11d879b0c6a34442ce831f00ee145c085801101ce00b4385831327020492071c0e1068e101c06f806b00de05749618807046e1f6c08d8a3f1c12)))) (q (q (ReplayFast.packedGroup 6 0x4b7c498878f054e145c28c80ef05a900769e7827f003a0e1406c85748053005c0498373007d0096012800d0069009601580292546009400280290056001c028810701060f5405784ed005e190434380ed065e0d1c005949d00e6018c06b803705ca08dc469403781320332017c025000a020c03b802f01c100c60858fbe805700940028007020e01dc0068029002e029c0158083005e03842cf8565019a0f740288347014202bc01b810908aa152c07380490c061fb43be932f104208dc018893d094209fc9e7863f092a527c4ea81d5003901262b284a5002201b446980d901d6018c11b8921128636b41728641010900de47d864927e21fd2017c5eb03361fd447d86488057114c05580dd01c2168c33c810b0026013c3244029804a0014083800700520284026802b062e0a940418069207608dc018816501c20ea4229801280531b040128005020e001c02880af009a0d1c076802f01c20504018802900860f84a2487850efa00dc0a680e6806f3e2c01b40438d82133c03982f10ae900a60128005020e01340038051015e00bc070814100620a94058807700c2023c01481050e3e1dd43b783ed0ec21f4c85182cd05964754303823d04720c6425484a702e900a6026807700c2023c003800d0052039c2a583c1014a04fa017c0ed004a00bc0028107009a001c02883470b464a140b98451003900de00b80a6805f041c0038025000a020c015c051063a0132012c02f01da033400b803708a600940158550806f020c00b80a701da031c083800700a20d1c01b80a1016200bc15f85ff0c6a0384067859d0e1e19e48de905d0fb21f8411d85170a32428c3cd80b9048201441a3810f01b641d43ad82ad00ca0f441f3817c806f4a24017c10702060d1c0268037005e013403b86c1001a186c31a80e10c763f940528061011e005c22880a70902114c28480dd0216395a017c103020e0d1c02680a1005e00de041874f0c6a0382017c04d062e3df430d85a9015e01dc0838237077e14442b2803100ea116408a402b840207ec1a7402586be533406c834e804342fc40d401d80224e1c06540198212020a00bc5430032020c2a08017021200b200bc00d002e150c2a080dc802f005c2a08138802f00842a28543002e039c00e802f088601b48bf8ef11d4602340aa87cb1e8500762a08543002e039c7d88019003900862a180ec803b360422d8ea3008e37a4046815b21a63d0a00cc5450086150400c8543002e073422c80cd07ae00da00cc541001a14242a180dd002e010c0e680e70032009c2108429003a14bc354861b0055007600b8543008607342a0800d01ba039c2848019004e0324212802500420074070868d0e3616cc0558f930a7e0a1413e81d109ca3df440c82b701f60154074401d8a820034284854301ba039c00c801d0119006602185430a82003406e8509002e14dc2988535003200866bf8ea302263a7a00cd4430196073420380e700323f147918de90aae44247e18f430f7610842149005253e4e4200cc0cb0042044c6ce84510032137c05b40219bba3ef4790815b0aae3cf47dd90d3004201ec07e40438a86039c2a0800d01ba14247d8804304d6373c08985351f49010e2a0804301ee15e2021c5410086150c073800d01ba14240248e9b002e3cd40aa8edf288606a401485690145007600980e28033378c2ab8de6802f150c2a2801908a6024407380710d22005c1d5801d00f204ac06e8f8701be0504068409180e2117c00c407982f608c415d407180e2116400c407180321514066800d27e601c403c92a527f6039203cc0190a82033400680dd0a1215149f980e7012201e417d858080f30064038800d00f2030406180e5a42e2c8c32140918032151406693f300e2150400680dd0a12039c3488f3508ea19bc0a285c700ba009a00cc007003100b600680e280574bc4076806c803b0eac00e40198056150c00c8541005a020c028805b047e0392016c543003200ac2a08091010608fc2b4802d01cb0d1c2bf88d3026e049a015c543002e03fa00cc0e3002e020c2a080070212039400c804d005615fc2b480f281cb001c0728083047e020c0718541021215fc083413f81ba142472841378c4e001208ec6bb07c2252a08ac68b074103f6017937301fa032a045c08b002103ee0fe88e0810b021428240d18756221c1fd86430a3e1ee41cb80c1085a0a7c0b093e48147025c08e806a80cf019c79e8f43022636aa033c0670236047c6d740679b52045c79f405f804e220408b811f01450176229857901820a4c7be80c31d32190a01ec05f00ba00f202fc4530af203dc130804308a211640d481b10d4e19bc996825e80bb114c2bc80f70086019c35381b108a60984149828d0cde01c403386a3019a114c2bc80c11efa02fc47f8543029e0ba201ec03d23f6114c2bc80c3228603dc05f8043093e001402e80fb109a01ac02f84ab01ea3eaa01ec4530af203dc06180bf08b2256401e405d81ce114c2bc80f7017e0984021849f0cde01c48d8884d019601ac02f85db01ea3a6c76f81551e6900f630d85a900ce1144003921f0cde46c446680b7007a032c35483df0d7210b2019c6bd25b64ec402e80d11035003e4ab8137027e169c340845108b2114c2a680ab014a150c33786bd01561a0440589571fc209e4019811511b621bc2a7828d0512) (ReplayFast.packedGroup 6 0x4c40ce89df148251d40099206806f2ce469283171c4e144445d8d22805700a49ce8a1e804f006c0008029001a020445e8035000a00bc03d80170ad2007c086802713e62bcc0f78317213e04743308798804f0034014801f021a009c06289db07c60c5c9038e270026289431a8052804f0d1409881ef18662c9c1f183170ee6389c11b8f7d19d5007e61f8bed144e0dcc676401b80520174006802f006a006c004801700ee04c40138062803701c403a80f500a9002600080070052003404088bd006a002c00b807b00ae005401784491dd23bc40898d9108b2013c35388b4800b001c00b803514f602540038051005202f400382fd000e01441b98a30800300bc0038029000201ec54c89828003001c01480350012005c0028a7b00f60204000401580520354069806d010900260408017002a495a000c05700220004004806a802304a40084005805e001c014807b1532260c017800d0a12005c014807b010200d402b802f000a007c31a8001001a019c00880c5026a00dc001803b01061904042807301ae006c015808f1492293ca66831d13c900ae0088067021a3a8c6f480610ad600e402691af00863e7200dc0670052003400d94cd027a00ac0848a4713ee2274032403b80520c4403686b90142032a01bc005005200d4017801f0002005c03d808100ae00442b181348057292418e8a4e803f020400b80158c7e0112002c02f000a00260068509005200d400b809324ae001c03d8a990076116c4bf8999008e012c1828037012201bc008809b001206740268de8800b00a4017800700f600546c09159000a0d547244015805e0034284803500d600a400b809324ae01ec0408015017e02842bc91c3002200ac004801e806701ec04080290042005c00a81dd0065009e2b480688023017c008802680c33ed47dc81131bad008e011809c80bb01e42b4806080831dec3be87710f061e54044401d8082007201fc03f0039013e02e801c8093029c00e402d850a0072000c01d02da000403540118022047c08b8d7c8023360c08d8ea08003005c00e800d02da00bc31a8087013e00b40038001009e01fc8ac91cf2286360403e81d10092206440d801103461aa454c90ab0d0a189203ec01d005a013c03f809901190006017801d005a026431a8001002e007401680070b4e013c03f801500fa0044a6387230bc5006600c8d9480b301dc04b808b03c900960128058805704bc0154071821a03c40384059965604345994021811a034c02c40158042005200dc0210275000600d8000806700cc0004045808a0002053c021123d028e010846c814302a4000409f80424a9204ec02103d100ee01d800081370084436405980b2000204cc83d0001025e0108836812b008413d40938d9e0002048c0211fe1023e01081e6811b008425e408b804223aa043c02127f502169d8800081074b6c00040818d7a000203fc681000101ee33f800080f300845e34077804202ca03ac02118f501c60108c8280df00841a0406d80421012035c021041901a60108a0280cb008450440638042281a030c021179501560108c9c809f1a7c000404d9ef23d0c7788dfd1f710126010895480870a2400e4041813e000201fc0010512053a01bc02107ba025201ac54d000100be2a48000805b0ecc000402b9c4639e2007c00f000100a63658000801300a45248009149900a60848590804b03c407a8b5280434a74000401da3f6000200cceed02363bc200ac4bd004244fc40d400b8002152407c85088007021c0454001804a005c09680010d82000c0a680cc800b14740084003819a009400b8551000e001405d800107ae039c2b18453092a128424e86b713f200641f083fd000603ec00a84170836018c00589a88033000405d8107000e025c006807f01061adc04e81310cfa0d1c03780250086038480691bd0e1e16747768ee51de239ac020823b0fb2361c21e846507de0fb427d8119022100162b48024800300942b4802d004a001c083800d012e00142b580290002027400c8001013a020408383e3001a001406e894b005900660358081002e024c1b980e70cfa0f8c11b80dd068e0c4c18b809b07ba00640ef859306be04cc0b9877b0f561f148f194a3003a36e40209465232e049200cc3dd07c61e04368817304ce0d7c9c483a480030094006800501ba02042b5806b01da00a411b8509017600b4000831701360c4c00b85510762086400c8f350f960a8200cc59308123ebc7d0806305b900060148025002e024c002800d01ba14240038081012e00b4083800101c2495c08581011f49000600c864f22361fd43fb87fd03de07c40f187710f5a1e6c8048123015a02e402081210001006620c801880530094006800501ba02040038097020e005c049856b00d602ec01690c50eea1f3c3d7801d01c200ac014809c805743143b887930ede428c1f185111be6103418b817303be0d7c04d4029801a18d40d38ab5010500760858013015900162298107000e025c1a3801701260204037802d004a003404180290a96039c002863501c24034387859d237a19e43ec87e1048208ec82e878f0f36145c28c80b9207207ac07783e70bb211940884005804a020c07680cd020e00b40038097010200a404e8347002e024c03780bb001a00144698237048203cc11d801d01c2403438786790fb2)) (q (ReplayFast.packedGroup 3 0x6e0048049006a00a403d8007002e0054000802f08920034005801b00ce007e02785c70079006e0008009000e002c01a807b0052005c00a802f0892003402c808f0026028c0868030800700d40148001002a003403d808107ca09543119459006600846fa804f000601cc4ea4013801a00d4004808f000200bc009800f014500260028001005e00a40068081002e22f401a801b004e00240ce80b5004a03c4086801e804b0094015803700822082015cbe501ea3032013c01b000200a40068081117a00d4002802f002e009c02d93f5005600e457b89f5181a0c5c07a864d0fea1ff43b8879b219a427a01cc3e3006e) (q (ReplayFast.packedGroup 2 0x6c001800b009200a401a80170126003c02d800500f600540178449001a019c00980110032018c01c89f4803700240248029006a005c049800f00f6001c00a8001005e112400e80110269003e004807b000e00a400b8015000200bc22480350092006c00e90c3015600fc4d9802d0016019c00780a50045) (ReplayFast.packedGroup 0 0x4006807b006a007c0008009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34932 : (runProg 6 (evenMask 217) (s34932,get4 s34932 0) p34932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h84 h93 h98 h102 h106 h108 h112 h116 h119 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34932 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z795,Z4826,Z795,Z795⟩,⟨(R u127 Z1597 127),Z5484,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2738,(R Z6895 u74 74),Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4200 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z4960,Z969,Z969⟩,⟨Z1817,(R Z5604 u102 102),Z1817,Z1817⟩,⟨(R u121 Z3046 121),(R (R Z7072 u28 28) u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4362,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R Z5227 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2054,(R (R Z5734 u102 102) u112 112),Z2054,Z2054⟩,⟨Z3384,(R Z7305 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z626,Z4610,Z626,Z626⟩,⟨Z1372,Z5346,Z1372,Z1372⟩,⟨Z2438,(R Z6745 u74 74),Z2438,Z2438⟩,⟨Z3589,Z7637,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z828 1),(R Z4853 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1644,(R (R Z5521 u93 93) u102 102),Z1644,Z1644⟩,⟨(R u126 Z2813 126),Z6927,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4248,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4986,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u108 (R u98 Z1859 98) 108),Z5638,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7156 u74 74) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z457,Z4422,Z457,Z457⟩,⟨(R Z1207 u20 20),Z5252,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2206,(R Z5797 u112 112),Z2206,Z2206⟩,⟨Z3434,Z7378,Z3434,Z3434⟩⟩,⟨⟨Z680,(R Z4660 u112 112),Z680,Z680⟩,⟨Z1393,(R Z5383 u112 112),Z1393,Z1393⟩,⟨(R u57 Z2515 57),Z6780,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3644,(R Z7736 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4006 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,(R Z4886 u112 112),Z884,Z884⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5540 u93 93) u102 102),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6975,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4288 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R Z5008 u102 102),Z1077,Z1077⟩,⟨Z1928,Z5681,Z1928,Z1928⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7204,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z525,Z4477,Z525,Z525⟩,⟨Z1232,(R Z5285 u112 112),Z1232,Z1232⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5838 u112 112),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3491,Z7474,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z720 7),Z4734,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1437 84),(R Z5425 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2584 u34 34) u58 58),Z6822,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3696,(R Z7830 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,⟨Z909,(R Z4930 u112 112),Z909,Z909⟩,⟨Z1773,(R Z5574 u93 93),Z1773,Z1773⟩,⟨(R u57 Z2945 57),(R Z7042 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4322,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1119,Z5051,Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z5703,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,(R Z7254 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z577,(R Z4530 u102 102),Z577,Z577⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5315,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z5869,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3531,Z7567,Z3531,Z3531⟩⟩,⟨⟨Z765,Z4778,Z765,Z765⟩,⟨Z1553,(R Z5455 u102 102),Z1553,Z1553⟩,⟨(R u119 Z2656 119),(R Z6867 u116 116),(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z805,Z4832,Z805,Z805⟩,⟨Z1614,(R Z5489 u112 112),Z1614,Z1614⟩,⟨(R (R Z2744 u54 54) u61 61),Z6901,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4208,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z4968 u93 93) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1828,(R Z5618 u112 112),Z1828,Z1828⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7080 u74 74) u116 116),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4374 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R Z5231 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5739 u102 102),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z3390,Z7320,Z3390,Z3390⟩⟩,⟨⟨(R Z646 u93 93),Z4628,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1378,Z5357,Z1378,Z1378⟩,⟨(R u127 Z2443 127),Z6752,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3608,(R (R Z7650 u28 28) u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3955,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4857 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1651,(R Z5526 u93 93),Z1651,Z1651⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6939,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4258 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1041,(R Z4991 u102 102),Z1041,Z1041⟩,⟨Z1877,(R Z5654 u102 102),Z1877,Z1877⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7181,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z465 u42 42),Z4434,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u84 Z1213 84),(R Z5260 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2212 u44 44),Z5807,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3445,Z7416,Z3445,Z3445⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z4666 u112 112),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1424,Z5394,Z1424,Z1424⟩,⟨(R u121 Z2538 121),Z6786,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3651,(R (R Z7752 u28 28) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4023 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z892 84),Z4891,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1701 65),(R (R Z5559 u93 93) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z6983,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4294,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5027,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5687 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3317,(R Z7217 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z540,(R Z4487 u112 112),Z540,Z540⟩,⟨(R u57 Z1248 57),Z5289,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5843 u112 112),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3500,Z7501,Z3500,Z3500⟩⟩,⟨⟨Z728,Z4742,Z728,Z728⟩,⟨Z1458,Z5435,Z1458,Z1458⟩,⟨(R u98 Z2596 98),(R Z6837 u116 116),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3749⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4080 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z928,Z4935,Z928,Z928⟩,⟨Z1788,Z5590,Z1788,Z1788⟩,⟨(R u121 Z2955 121),(R Z7050 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4338,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1125,Z5200,Z1125,Z1125⟩,⟨Z2035,(R Z5720 u102 102),Z2035,Z2035⟩,⟨Z3352,Z7273,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z582 108),(R Z4539 u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5320 u112 112),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6717,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3547,(R Z7588 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z774,Z4787,Z774,Z774⟩,⟨Z1558,(R Z5459 u102 102),Z1558,Z1558⟩,⟨(R Z2663 u116 116),(R Z6876 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z809 u112 112),(R Z4838 u102 102),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1633,Z5494,Z1633,Z1633⟩,⟨(R u119 Z2758 119),(R Z6915 u116 116),(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z268,Z4220,Z268,Z268⟩,⟨(R u84 Z1008 84),(R Z4975 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1844 u34 34) u44 44),Z5626,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u121 Z3060 121),(R Z7107 u74 74),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4396 u93 93) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5239,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R Z2081 u112 112),(R Z5744 u102 102),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3417,Z7334,Z3417,Z3417⟩⟩,⟨⟨Z652,(R Z4649 u112 112),Z652,Z652⟩,⟨Z1385,(R Z5364 u102 102),Z1385,Z1385⟩,⟨(R u46 Z2456 46),Z6759,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3614,(R Z7680 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3984,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4872,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1655,(R Z5530 u93 93),Z1655,Z1655⟩,⟨(R u127 (R u119 Z2859 119) 127),Z6952,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4263,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1053,Z4996,Z1053,Z1053⟩,⟨Z1908,(R Z5658 u102 102),Z1908,Z1908⟩,⟨(R u127 Z3247 127),Z7191,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z503,(R Z4444 u112 112),Z503,Z503⟩,⟨(R u84 Z1220 84),(R Z5264 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2222 108),(R Z5820 u112 112),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3465,(R Z7442 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),Z4682,(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨(R u84 Z1428 84),(R Z5400 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2547 121),Z6794,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,(R (R Z7761 u28 28) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4036,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),Z4899,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z5563 u93 93),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R u119 Z2908 119),(R Z6996 u28 28),(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u71 Z330 71),Z4303,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,Z5033,Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5691 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,(R Z7228 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z545,Z4506,Z545,Z545⟩,⟨(R u121 Z1276 121),(R Z5294 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z5848 u112 112),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3506,Z7506,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z740 71),Z4747,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5445,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2623,(R Z6845 u28 28),Z2623,Z2623⟩,Z3756⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4095 u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z941 u20 20),Z4944,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1794,Z5594,Z1794,Z1794⟩,⟨Z3018,(R Z7057 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),(R Z4344 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,Z5210,Z1129,Z1129⟩,⟨Z2042,(R (R Z5725 u102 102) u112 112),Z2042,Z2042⟩,⟨Z3359,(R Z7285 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z593 u74 74),(R Z4545 u102 102),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1341,(R (R Z5329 u93 93) u102 102),Z1341,Z1341⟩,⟨Z2401,Z6726,Z2401,Z2401⟩,⟨Z3564,(R Z7594 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z778,Z4801,Z778,Z778⟩,⟨Z1574,Z5473,Z1574,Z1574⟩,⟨Z2671,(R Z6886 u74 74),Z2671,Z2671⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4846,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1639,(R (R Z5510 u93 93) u102 102),Z1639,Z1639⟩,⟨(R u126 Z2800 126),Z6921,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z287,(R Z4228 u112 112),Z287,Z287⟩,⟨(R (R u84 Z1018 84) u116 116),Z4982,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u108 Z1849 108),(R Z5633 u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7130 u28 28) u74 74),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z443,(R Z4408 u93 93),Z443,Z443⟩,⟨Z1198,(R Z5247 u102 102),Z1198,Z1198⟩,⟨(R u57 Z2099 57),(R Z5750 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3427,Z7347,Z3427,Z3427⟩⟩,⟨⟨Z657,(R Z4654 u112 112),Z657,Z657⟩,⟨Z1389,(R Z5368 u102 102),Z1389,Z1389⟩,⟨(R (R Z2479 u44 44) u64 64),Z6767,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3618,Z7713,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3994 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z869,Z4881,Z869,Z869⟩,⟨Z1659,(R (R Z5536 u93 93) u102 102),Z1659,Z1659⟩,⟨(R u119 Z2864 119),Z6965,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4272 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1073 u93 93),(R Z5004 u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z1920 u102 102),(R Z5673 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7197,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨Z515,Z4456,Z515,Z515⟩,⟨(R u84 Z1225 84),(R Z5278 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2232,Z5825,Z2232,Z2232⟩,⟨Z3472,(R (R Z7451 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),Z4702,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1432,Z5409,Z1432,Z1432⟩,⟨Z2556,Z6811,Z2556,Z2556⟩,⟨Z3670,(R Z7789 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4062,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z4925,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R (R Z5568 u93 93) u112 112),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2924,(R Z7020 u116 116),Z2924,Z2924⟩⟩,⟨⟨Z334,(R Z4315 u93 93),Z334,Z334⟩,⟨Z1109,(R Z5038 u112 112),Z1109,Z1109⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5696,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z3327,(R Z7246 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z551,(R (R Z4526 u102 102) u112 112),Z551,Z551⟩,⟨Z1296,Z5300,Z1296,Z1296⟩,⟨Z2336,Z5857,Z2336,Z2336⟩,⟨Z3522,(R Z7520 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),Z4772,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1544 126),Z5449,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2637,(R Z6854 u116 116),Z2637,Z2637⟩,Z3775⟩⟩,⟨⟨⟨Z189,Z4112,Z189,Z189⟩,⟨(R u84 Z947 84),(R Z4955 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1813,(R Z5600 u102 102),Z1813,Z1813⟩,⟨(R u57 Z3032 57),(R (R Z7066 u74 74) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4350,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z5218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2049,(R Z5729 u102 102),Z2049,Z2049⟩,⟨Z3376,(R Z7297 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z609,(R Z4594 u112 112),Z609,Z609⟩,⟨(R Z1365 u28 28),Z5340,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2412,(R Z6737 u74 74),Z2412,Z2412⟩,⟨Z3572,(R Z7625 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z783,(R Z4814 u93 93),Z783,Z783⟩,⟨Z1585,Z5478,Z1585,Z1585⟩,⟨Z2678,(R Z6890 u74 74),Z2678,Z2678⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z796,(R Z4827 u102 102),Z796,Z796⟩,⟨(R u127 Z1598 127),Z5485,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6896 u74 74),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),Z4962,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,(R Z5605 u102 102),Z1818,Z1818⟩,⟨(R u121 Z3047 121),(R Z7075 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z386,(R Z4370 u93 93),Z386,Z386⟩,⟨(R u71 Z1163 71),(R (R Z5228 u93 93) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2055,(R (R Z5735 u102 102) u112 112),Z2055,Z2055⟩,⟨Z3385,Z7308,Z3385,Z3385⟩⟩,⟨⟨Z629,Z4614,Z629,Z629⟩,⟨Z1373,(R Z5352 u102 102),Z1373,Z1373⟩,⟨(R u127 Z2439 127),(R (R Z6746 u74 74) u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3591,(R Z7641 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3931 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z4854 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1646,(R Z5523 u93 93),Z1646,Z1646⟩,⟨(R u126 Z2816 126),(R Z6930 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z297 u102 102),Z4254,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1023,Z4987,Z1023,Z1023⟩,⟨(R u108 Z1862 108),Z5639,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u126 Z3201 126),(R (R Z7165 u74 74) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z461,Z4423,Z461,Z461⟩,⟨(R Z1208 u20 20),Z5253,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2207,(R Z5798 u112 112),Z2207,Z2207⟩,⟨Z3437,(R Z7390 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z681,(R Z4662 u112 112),Z681,Z681⟩,⟨Z1421,(R Z5390 u112 112),Z1421,Z1421⟩,⟨(R u57 Z2518 57),Z6781,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R (R Z7739 u28 28) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),(R Z4887 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5552 u93 93) u112 112),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u119 Z2874 119),Z6976,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u71 Z322 71),Z4290,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R Z5009 u102 102),Z1079,Z1079⟩,⟨(R u46 Z1939 46),Z5682,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3301 126),Z7210,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z529,Z4478,Z529,Z529⟩,⟨Z1235,Z5286,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5839 u112 112),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3493,(R Z7481 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z722 7),Z4736,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1438 84),(R Z5429 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z6824,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3716,(R Z7835 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z156,Z4074,Z156,Z156⟩,⟨Z910,Z4931,Z910,Z910⟩,⟨Z1779,(R Z5575 u93 93),Z1779,Z1779⟩,⟨(R u57 Z2946 57),(R (R Z7043 u28 28) u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4324,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,Z5054,Z1121,Z1121⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5705,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3339,(R (R Z7255 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z578,(R Z4531 u102 102),Z578,Z578⟩,⟨Z1316,(R Z5316 u102 102),Z1316,Z1316⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6713 u74 74),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3534,(R Z7568 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z768,Z4780,Z768,Z768⟩,⟨Z1554,(R Z5456 u102 102),Z1554,Z1554⟩,⟨(R u119 Z2657 119),Z6869,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u112 112),Z4834,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5490 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2748 119),Z6903,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4210 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4971 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1837,Z5619,Z1837,Z1837⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7083 u74 74),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4378 u93 93) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5233 u93 93),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5740 u102 102),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3412,(R Z7322 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z649 u93 93),Z4636,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1379,Z5358,Z1379,Z1379⟩,⟨(R u127 Z2444 127),Z6753,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3609,Z7654,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3974,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4869 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1652,(R Z5527 u93 93),Z1652,Z1652⟩,⟨(R u119 Z2855 119),Z6941,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4259 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,Z4993,Z1044,Z1044⟩,⟨Z1879,(R Z5655 u102 102),Z1879,Z1879⟩,⟨(R u127 (R u119 Z3242 119) 127),Z7188,(R u127 (R u119 Z3242 119) 127),(R u127 (R u119 Z3242 119) 127)⟩⟩,⟨⟨Z493,Z4440,Z493,Z493⟩,⟨(R u84 Z1215 84),(R (R Z5261 u102 102) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2213 u44 44),(R Z5817 u112 112),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3446,(R Z7421 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R Z4667 u112 112),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R u84 Z1425 84),(R Z5397 u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2541 121),Z6788,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3653,(R Z7754 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4026,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z894 84),Z4894,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),(R Z5560 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z6985,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4296,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5029 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5688 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3318,Z7222,Z3318,Z3318⟩⟩,⟨⟨Z541,Z4490,Z541,Z541⟩,⟨(R u121 Z1265 121),Z5290,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5844 u112 112),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3501,(R Z7502 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z733 71),(R Z4744 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1461,(R Z5436 u112 112),Z1461,Z1461⟩,⟨(R u98 Z2605 98),(R Z6839 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3750⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4086,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z935,(R Z4938 u93 93),Z935,Z935⟩,⟨Z1790,(R Z5591 u112 112),Z1790,Z1790⟩,⟨(R u121 Z2957 121),(R (R Z7051 u74 74) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4340,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1126,(R Z5201 u112 112),Z1126,Z1126⟩,⟨Z2036,(R Z5721 u102 102),Z2036,Z2036⟩,⟨Z3353,Z7275,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z590 108),(R Z4541 u102 102),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5321,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6719,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3548,(R Z7590 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z775,(R Z4788 u102 102),Z775,Z775⟩,⟨Z1559,(R Z5460 u102 102),Z1559,Z1559⟩,⟨Z2667,(R Z6881 u116 116),Z2667,Z2667⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z810 u112 112),(R Z4842 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1635,Z5495,Z1635,Z1635⟩,⟨(R u119 Z2761 119),Z6917,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z269,Z4224,Z269,Z269⟩,⟨(R u84 Z1010 84),(R Z4976 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u98 Z1845 98),Z5629,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3071,(R Z7112 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),(R Z4399 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5240 u112 112),Z1182,Z1182⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5745 u102 102),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3422,Z7337,Z3422,Z3422⟩⟩,⟨⟨Z653,(R Z4650 u112 112),Z653,Z653⟩,⟨Z1386,(R Z5365 u102 102),Z1386,Z1386⟩,⟨(R u46 Z2458 46),Z6761,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3615,(R Z7690 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3986,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z4874,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1656,(R (R Z5533 u93 93) u102 102),Z1656,Z1656⟩,⟨(R u127 (R u119 Z2860 119) 127),(R Z6957 u116 116),(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4266,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,Z4997,Z1056,Z1056⟩,⟨Z1911,(R Z5659 u102 102),Z1911,Z1911⟩,⟨(R u127 (R u119 Z3254 119) 127),(R Z7192 u28 28),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨Z509,Z4446,Z509,Z509⟩,⟨(R u84 Z1221 84),(R Z5265 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2223 108),(R Z5821 u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3469,(R Z7446 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z705,Z4686,Z705,Z705⟩,⟨(R u84 Z1429 84),(R Z5401 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2548 121),Z6795,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R (R Z7766 u28 28) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4038,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),Z4922,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5564 u93 93),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u119 Z2913 119),(R (R Z6999 u28 28) u116 116),(R u119 Z2913 119),(R u119 Z2913 119)⟩⟩,⟨⟨(R u71 Z331 71),Z4304,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,Z5034,Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z5693,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3323,Z7232,Z3323,Z3323⟩⟩,⟨⟨Z546,(R Z4518 u102 102),Z546,Z546⟩,⟨(R u121 Z1277 121),(R Z5295 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z5850 u112 112),Z2295,Z2295⟩,⟨Z3517,(R Z7510 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),Z4748,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1539 126),Z5446,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2629,(R (R Z6846 u28 28) u116 116),Z2629,Z2629⟩,Z3757⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4098,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z942 u20 20),(R Z4945 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1799,Z5595,Z1799,Z1799⟩,⟨(R u57 Z3020 57),(R (R Z7058 u28 28) u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4346,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5211 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,(R Z5726 u102 102),Z2044,Z2044⟩,⟨Z3372,Z7293,Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z4546 u102 102),Z599,Z599⟩,⟨Z1358,(R Z5332 u93 93),Z1358,Z1358⟩,⟨Z2402,(R Z6729 u116 116),Z2402,Z2402⟩,⟨Z3566,(R (R Z7595 u28 28) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z779,(R Z4802 u102 102),Z779,Z779⟩,⟨(R Z1578 u63 63),(R Z5474 u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2672,(R Z6887 u74 74),Z2672,Z2672⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4850 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,(R Z5513 u93 93),Z1640,Z1640⟩,⟨(R u126 Z2803 126),(R Z6922 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z290,Z4239,Z290,Z290⟩,⟨(R (R u84 Z1019 84) u116 116),Z4983,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z1853 108),(R Z5634 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7132 u28 28) u74 74),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z446,(R Z4411 u93 93),Z446,Z446⟩,⟨Z1202,Z5249,Z1202,Z1202⟩,⟨Z2189,(R Z5789 u112 112),Z2189,Z2189⟩,⟨Z3428,(R Z7357 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z663,(R Z4655 u112 112),Z663,Z663⟩,⟨Z1390,(R Z5369 u102 102),Z1390,Z1390⟩,⟨Z2507,Z6772,Z2507,Z2507⟩,⟨Z3619,(R Z7716 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3996 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z873,(R Z4883 u112 112),Z873,Z873⟩,⟨(R u1 Z1672 1),(R (R Z5537 u93 93) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6971,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4284,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1074 u93 93),(R (R Z5005 u102 102) u112 112),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1922 u102 102),Z5674,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7199,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z518,Z4458,Z518,Z518⟩,⟨(R u84 Z1226 84),Z5279,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2233,Z5826,Z2233,Z2233⟩,⟨Z3475,Z7468,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z714 7),Z4712,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1433,(R Z5419 u93 93),Z1433,Z1433⟩,⟨Z2560,Z6813,Z2560,Z2560⟩,⟨Z3689,Z7818,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R Z4926 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u98 Z1761 98) u102 102),(R (R Z5569 u93 93) u112 112),(R (R u98 Z1761 98) u102 102),(R (R u98 Z1761 98) u102 102)⟩,⟨(R Z2930 u116 116),(R Z7025 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4316 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1112,(R Z5039 u112 112),Z1112,Z1112⟩,⟨(R u71 Z2016 71),Z5699,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3328,(R Z7248 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z557,(R (R Z4527 u102 102) u112 112),Z557,Z557⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5301,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z5858,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3524,(R Z7526 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),(R Z4773 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1545 126),Z5450,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u119 Z2651 119),Z6863,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3776⟩⟩,⟨⟨⟨Z194,Z4114,Z194,Z194⟩,⟨(R u84 Z948 84),Z4957,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1814,(R (R Z5601 u102 102) u112 112),Z1814,Z1814⟩,⟨(R u57 Z3033 57),(R Z7068 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4356,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),Z5220,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2050,(R Z5730 u102 102),Z2050,Z2050⟩,⟨Z3378,Z7300,Z3378,Z3378⟩⟩,⟨⟨Z620,(R Z4595 u112 112),Z620,Z620⟩,⟨Z1368,(R Z5341 u102 102),Z1368,Z1368⟩,⟨Z2423,(R (R Z6738 u28 28) u74 74),Z2423,Z2423⟩,⟨Z3574,(R Z7633 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z785,(R (R Z4815 u93 93) u102 102),Z785,Z785⟩,⟨(R u127 Z1586 127),(R Z5481 u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2680,(R (R Z6891 u28 28) u74 74),Z2680,Z2680⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,Z4829,Z798,Z798⟩,⟨(R Z1600 u93 93),Z5486,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6898 u74 74),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4204,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z998 84),Z4963,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1824,(R Z5606 u102 102),Z1824,Z1824⟩,⟨(R u121 Z3048 121),(R Z7077 u74 74),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R Z4371 u93 93),Z387,Z387⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5229 u93 93),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2062,(R (R Z5736 u102 102) u112 112),Z2062,Z2062⟩,⟨Z3386,Z7309,Z3386,Z3386⟩⟩,⟨⟨Z632,(R Z4623 u112 112),Z632,Z632⟩,⟨Z1375,Z5354,Z1375,Z1375⟩,⟨Z2440,Z6749,Z2440,Z2440⟩,⟨Z3593,(R Z7645 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z4855 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1649,(R Z5524 u93 93),Z1649,Z1649⟩,⟨(R Z2821 u102 102),Z6934,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R Z298 u102 102),Z4255,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1032,Z4988,Z1032,Z1032⟩,⟨Z1871,Z5640,Z1871,Z1871⟩,⟨(R u126 Z3203 126),Z7174,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4426 u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1209 84),Z5256,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2208,(R Z5799 u112 112),Z2208,Z2208⟩,⟨Z3441,(R Z7409 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z686,(R Z4663 u112 112),Z686,Z686⟩,⟨(R u84 Z1422 84),Z5391,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2524 57),(R Z6783 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3647,(R Z7749 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),Z4889,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5553 u93 93),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2878,Z6979,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z324 71),Z4291,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R Z5010 u102 102),Z1082,Z1082⟩,⟨Z1977,Z5683,Z1977,Z1977⟩,⟨(R u126 Z3303 126),(R Z7213 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z535,Z4482,Z535,Z535⟩,⟨(R u57 Z1239 57),Z5287,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5840 u112 112),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3495,Z7489,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z723 7),Z4739,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1440 84),Z5431,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z6832,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨Z3718,(R Z7846 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4078 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z915,Z4933,Z915,Z915⟩,⟨Z1782,(R Z5577 u93 93),Z1782,Z1782⟩,⟨(R u57 Z2947 57),(R Z7046 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4326 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1123,Z5196,Z1123,Z1123⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R Z5718 u102 102) u112 112),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨Z3341,(R Z7263 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u108 Z579 108),(R Z4532 u102 102),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1319,Z5318,Z1319,Z1319⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6715,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3545,Z7572,Z3545,Z3545⟩⟩,⟨⟨Z770,Z4781,Z770,Z770⟩,⟨Z1555,(R (R Z5457 u102 102) u112 112),Z1555,Z1555⟩,⟨(R u119 Z2658 119),(R Z6872 u116 116),(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z807 u112 112),Z4835,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5491 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2749 119),Z6905,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨Z247,(R Z4211 u102 102),Z247,Z247⟩,⟨(R u84 Z1004 84),(R (R Z4972 u93 93) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1839 u34 34) u44 44),Z5621,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u121 Z3058 121),(R Z7084 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4379 u93 93) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5235,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u102 102),(R Z5741 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3413,Z7332,Z3413,Z3413⟩⟩,⟨⟨(R Z650 u93 93),Z4640,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1381,Z5360,Z1381,Z1381⟩,⟨(R u127 Z2446 127),(R Z6754 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3611,Z7673,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3976,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4870,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1653,(R Z5528 u93 93),Z1653,Z1653⟩,⟨(R u127 (R u119 Z2856 119) 127),(R Z6944 u116 116),(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4260 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,Z4994,Z1046,Z1046⟩,⟨Z1893,(R (R Z5656 u102 102) u112 112),Z1893,Z1893⟩,⟨(R u127 (R u119 Z3245 119) 127),Z7189,(R u127 (R u119 Z3245 119) 127),(R u127 (R u119 Z3245 119) 127)⟩⟩,⟨⟨Z499,(R Z4442 u112 112),Z499,Z499⟩,⟨Z1217,(R Z5262 u102 102),Z1217,Z1217⟩,⟨(R Z2214 u44 44),(R Z5818 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3447,Z7428,Z3447,Z3447⟩⟩,⟨⟨(R Z702 u110 110),(R Z4668 u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1426,(R Z5398 u112 112),Z1426,Z1426⟩,⟨(R u121 Z2542 121),Z6790,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3654,(R (R Z7757 u28 28) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4028,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z897,Z4895,Z897,Z897⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z5561 u93 93),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z6990 u116 116),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4300,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5031,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5689 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,(R Z7225 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z543,Z4494,Z543,Z543⟩,⟨(R u121 Z1270 121),(R Z5292 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5845 u112 112),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3503,Z7503,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z736 71),Z4745,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5437,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6841 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3753⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4088,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z938 u20 20),Z4940,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,Z5592,Z1791,Z1791⟩,⟨(R u121 Z2962 121),(R Z7054 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4342 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1127,Z5203,Z1127,Z1127⟩,⟨Z2038,(R Z5722 u102 102),Z2038,Z2038⟩,⟨Z3355,(R Z7276 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u108 Z591 108),(R Z4542 u102 102),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1339 u74 74) u122 122),Z5325,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6720,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3550,(R Z7591 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z776,(R Z4792 u112 112),Z776,Z776⟩,⟨Z1564,(R Z5461 u102 102),Z1564,Z1564⟩,⟨Z2668,(R Z6884 u74 74),Z2668,Z2668⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z4843,Z811,Z811⟩,⟨Z1637,Z5496,Z1637,Z1637⟩,⟨Z2764,Z6918,Z2764,Z2764⟩⟩,⟨⟨Z270,(R Z4226 u112 112),Z270,Z270⟩,⟨(R u84 Z1013 84),Z4979,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 (R u98 Z1846 98) 108),Z5630,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7121 u74 74),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4400 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1191,Z5241,Z1191,Z1191⟩,⟨(R u57 Z2095 57),(R Z5747 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3424,Z7338,Z3424,Z3424⟩⟩,⟨⟨Z654,(R Z4651 u112 112),Z654,Z654⟩,⟨Z1387,(R (R Z5366 u102 102) u112 112),Z1387,Z1387⟩,⟨Z2463,(R Z6762 u116 116),Z2463,Z2463⟩,⟨Z3616,(R Z7692 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3988,Z35,Z35⟩,⟨Z859,(R Z4876 u112 112),Z859,Z859⟩,⟨Z1657,(R (R Z5534 u93 93) u102 102),Z1657,Z1657⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6959,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4270 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1070 u93 93),Z4998,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1914,(R Z5660 u102 102),Z1914,Z1914⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7193,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨Z512,Z4447,Z512,Z512⟩,⟨Z1222,(R Z5266 u102 102),Z1222,Z1222⟩,⟨(R u108 Z2224 108),Z5823,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3470,(R Z7448 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),Z4688,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1430,Z5403,Z1430,Z1430⟩,⟨(R u121 Z2550 121),(R Z6804 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,Z7777,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),(R Z4923 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z5566 u93 93) u112 112),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u119 Z2914 119),Z7016,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u71 Z332 71),Z4306,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1107,(R Z5036 u112 112),Z1107,Z1107⟩,⟨(R u71 Z2010 71),Z5694,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3325,Z7235,Z3325,Z3325⟩⟩,⟨⟨Z547,(R Z4522 u102 102),Z547,Z547⟩,⟨(R Z1282 u93 93),(R Z5296 u112 112),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2304 46),Z5854,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3519,Z7513,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),Z4749,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1541 126),(R Z5447 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2634 u55 55),Z6849,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3762⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4100,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z943,Z4947,Z943,Z943⟩,⟨Z1805,Z5596,Z1805,Z1805⟩,⟨(R u57 Z3021 57),(R Z7061 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4347,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),Z5214,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,(R Z5727 u102 102),Z2047,Z2047⟩,⟨Z3373,Z7295,Z3373,Z3373⟩⟩,⟨⟨Z602,(R Z4547 u102 102),Z602,Z602⟩,⟨(R Z1363 u28 28),(R (R Z5333 u93 93) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2406,(R Z6732 u74 74),Z2406,Z2406⟩,⟨Z3568,Z7613,Z3568,Z3568⟩⟩,⟨⟨Z780,(R Z4806 u112 112),Z780,Z780⟩,⟨(R Z1579 u63 63),Z5475,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2674,(R Z6888 u74 74),Z2674,Z2674⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R Z4851 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1642,(R (R Z5514 u93 93) u112 112),Z1642,Z1642⟩,⟨(R u126 Z2807 126),Z6925,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z294,Z4244,Z294,Z294⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4984 u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u108 (R u98 Z1855 98) 108),(R Z5635 u112 112),(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨(R u108 Z3107 108),(R (R (R Z7135 u28 28) u74 74) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z452,(R Z4412 u93 93),Z452,Z452⟩,⟨(R Z1203 u20 20),Z5250,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2200,Z5792,Z2200,Z2200⟩,⟨Z3430,(R (R Z7360 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u46 Z665 46),(R Z4658 u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1391,(R Z5370 u102 102),Z1391,Z1391⟩,⟨(R u57 Z2509 57),Z6774,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7725 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z881,(R Z4884 u112 112),Z881,Z881⟩,⟨(R u1 Z1674 1),(R (R Z5538 u93 93) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 (R u119 Z2866 119) 127),(R Z6972 u28 28),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4286 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1075 u93 93),(R Z5006 u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1923,Z5675,Z1923,Z1923⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7200 u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z519,Z4462,Z519,Z519⟩,⟨(R u84 Z1227 84),Z5281,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2235,Z5828,Z2235,Z2235⟩,⟨Z3488,Z7469,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z716 7),Z4716,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1434 84),(R (R Z5420 u93 93) u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z6816 u116 116),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3690,Z7824,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4066 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z4928,Z907,Z907⟩,⟨Z1770,(R (R Z5570 u93 93) u112 112),Z1770,Z1770⟩,⟨(R u57 Z2939 57),(R Z7029 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4318,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R Z5040 u112 112),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5700,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,(R Z7250 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4528 u102 102) u112 112),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5303,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z5860,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3528,(R (R Z7529 u28 28) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z751 71),Z4776,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1546 126),Z5451,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u119 Z2652 119),Z6864,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4116,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z4958,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1815,(R Z5602 u102 102),Z1815,Z1815⟩,⟨(R u57 Z3034 57),(R Z7069 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4358,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z5223 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R (R Z5732 u102 102) u112 112),Z2052,Z2052⟩,⟨Z3380,Z7301,Z3380,Z3380⟩⟩,⟨⟨Z621,Z4598,Z621,Z621⟩,⟨Z1369,Z5344,Z1369,Z1369⟩,⟨(R Z2425 u63 63),(R Z6741 u74 74),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3575,Z7634,Z3575,Z3575⟩⟩,⟨⟨Z787,(R (R Z4819 u93 93) u112 112),Z787,Z787⟩,⟨(R u127 Z1588 127),Z5482,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2683,(R Z6892 u74 74),Z2683,Z2683⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z801,(R Z4831 u112 112),Z801,Z801⟩,⟨Z1606,(R Z5488 u112 112),Z1606,Z1606⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R Z6899 u74 74) u116 116),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4206,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z999 84),(R Z4967 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1825,Z5617,Z1825,Z1825⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7079 u74 74),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4372 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5230 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2075,(R Z5738 u102 102),Z2075,Z2075⟩,⟨Z3388,Z7314,Z3388,Z3388⟩⟩,⟨⟨Z638,(R Z4624 u112 112),Z638,Z638⟩,⟨Z1376,(R Z5356 u112 112),Z1376,Z1376⟩,⟨(R u127 Z2441 127),Z6751,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3594,(R Z7647 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3947 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4856 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1650,(R (R Z5525 u93 93) u112 112),Z1650,Z1650⟩,⟨(R u119 Z2852 119),(R Z6936 u28 28),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u7 Z302 7),Z4256,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1038,Z4989,Z1038,Z1038⟩,⟨Z1874,Z5643,Z1874,Z1874⟩,⟨(R u126 Z3208 126),Z7176,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4428 u102 102),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1212,(R Z5259 u102 102),Z1212,Z1212⟩,⟨(R Z2210 u44 44),(R Z5800 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3443,(R Z7413 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z692,(R Z4665 u112 112),Z692,Z692⟩,⟨Z1423,Z5392,Z1423,Z1423⟩,⟨(R u121 Z2535 121),Z6784,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,(R Z7751 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4022 u112 112),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z891 84),Z4890,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),(R Z5555 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2897,(R Z6980 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z325 71),Z4292,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1088,(R Z5022 u112 112),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5685,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3305 126),Z7216,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z538,(R Z4486 u112 112),Z538,Z538⟩,⟨(R u57 Z1242 57),Z5288,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2276 108),(R Z5841 u112 112),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3498,(R Z7491 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R Z4740 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1443,(R Z5432 u102 102),Z1443,Z1443⟩,⟨(R u98 Z2592 98),Z6834,(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3742⟩⟩,⟨⟨⟨Z163,(R Z4079 u102 102),Z163,Z163⟩,⟨Z917,Z4934,Z917,Z917⟩,⟨Z1787,(R Z5587 u102 102),Z1787,Z1787⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7048 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4334,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1124,(R Z5197 u102 102),Z1124,Z1124⟩,⟨Z2030,(R Z5719 u102 102),Z2030,Z2030⟩,⟨Z3351,Z7272,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z581 108),(R Z4535 u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1336 u122 122),Z5319,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6716,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3546,(R Z7578 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z771,Z4782,Z771,Z771⟩,⟨Z1556,(R Z5458 u102 102),Z1556,Z1556⟩,⟨Z2659,Z6875,Z2659,Z2659⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z808 u112 112),Z4836,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5492 u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2757 119),Z6906,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z267,(R Z4212 u102 102),Z267,Z267⟩,⟨(R u84 Z1007 84),(R Z4973 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1842 u34 34) u44 44),(R Z5625 u112 112),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨(R u121 Z3059 121),(R (R Z7097 u28 28) u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4394 u93 93) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5236 u102 102),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5743 u102 102),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3415,(R Z7333 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z651 u93 93),Z4644,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1384,Z5361,Z1384,Z1384⟩,⟨(R Z2449 u112 112),Z6757,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3613,(R Z7676 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4871,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1654,(R Z5529 u93 93),Z1654,Z1654⟩,⟨(R u119 Z2858 119),Z6950,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u7 Z308 7),Z4262,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1049,(R Z4995 u112 112),Z1049,Z1049⟩,⟨Z1897,(R Z5657 u102 102),Z1897,Z1897⟩,⟨(R u127 (R u119 Z3246 119) 127),Z7190,(R u127 (R u119 Z3246 119) 127),(R u127 (R u119 Z3246 119) 127)⟩⟩,⟨⟨Z500,(R Z4443 u112 112),Z500,Z500⟩,⟨(R u84 Z1219 84),(R Z5263 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2220 108),(R Z5819 u112 112),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3449,(R Z7432 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),Z4674,(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨Z1427,(R Z5399 u112 112),Z1427,Z1427⟩,⟨(R u121 Z2544 121),(R Z6791 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3656,(R Z7760 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,Z4030,Z88,Z88⟩,⟨Z899,Z4898,Z899,Z899⟩,⟨(R u98 Z1741 98),(R Z5562 u93 93),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6994 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4302,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5032,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5690 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3321,Z7227,Z3321,Z3321⟩⟩,⟨⟨Z544,Z4502,Z544,Z544⟩,⟨(R u121 Z1271 121),(R Z5293 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2288 108),(R Z5847 u112 112),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3505,Z7505,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z739 71),Z4746,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5443 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,(R Z6843 u28 28),Z2613,Z2613⟩,Z3754⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4092,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z940 u20 20),(R Z4941 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1793,Z5593,Z1793,Z1793⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7056 u74 74),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4343 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1128,Z5206,Z1128,Z1128⟩,⟨Z2041,(R Z5723 u102 102),Z2041,Z2041⟩,⟨Z3357,Z7278,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z592 108),(R Z4544 u102 102),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z5328 u93 93),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6724,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3563,(R Z7592 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z777,Z4793,Z777,Z777⟩,⟨Z1565,(R Z5462 u102 102),Z1565,Z1565⟩,⟨Z2669,(R Z6885 u74 74),Z2669,Z2669⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4844,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,Z5497,Z1638,Z1638⟩,⟨(R Z2770 u125 125),Z6920,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z284,(R Z4227 u112 112),Z284,Z284⟩,⟨(R u84 Z1017 84),(R Z4980 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 Z1848 98),(R Z5632 u112 112),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7128 u28 28) u74 74),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z436 u74 74) u105 105),(R Z4407 u93 93),(R (R Z436 u74 74) u105 105),(R (R Z436 u74 74) u105 105)⟩,⟨Z1197,Z5243,Z1197,Z1197⟩,⟨(R u57 Z2097 57),(R Z5748 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3425,Z7340,Z3425,Z3425⟩⟩,⟨⟨(R u46 Z656 46),(R Z4652 u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1388,(R Z5367 u102 102),Z1388,Z1388⟩,⟨(R u46 Z2469 46),Z6764,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3617,(R (R Z7695 u28 28) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3990,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z4880,Z864,Z864⟩,⟨Z1658,(R (R (R Z5535 u93 93) u102 102) u112 112),Z1658,Z1658⟩,⟨(R u119 Z2863 119),(R Z6961 u28 28),(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4271 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1072,Z5000,Z1072,Z1072⟩,⟨(R Z1919 u102 102),(R Z5661 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3256 127),Z7195,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z514,Z4450,Z514,Z514⟩,⟨Z1223,Z5277,Z1223,Z1223⟩,⟨(R u108 Z2225 108),Z5824,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3471,(R Z7450 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),Z4698,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1431 84),Z5408,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2551 121),(R Z6808 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,(R Z7780 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),Z4924,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u98 Z1754 98),(R (R Z5567 u93 93) u112 112),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2920,Z7017,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z333 71),Z4308,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,(R Z5037 u112 112),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z5695,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,Z7243,Z3326,Z3326⟩⟩,⟨⟨Z548,(R Z4524 u102 102),Z548,Z548⟩,⟨Z1288,Z5299,Z1288,Z1288⟩,⟨Z2310,Z5855,Z2310,Z2310⟩,⟨Z3521,Z7515,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),Z4771,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1542 126),Z5448,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2635 u55 55),Z6851,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3763⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4108,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z945 84),Z4954,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1808,(R Z5599 u102 102),Z1808,Z1808⟩,⟨(R u57 Z3022 57),(R Z7063 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4348,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5215 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2048,(R Z5728 u102 102),Z2048,Z2048⟩,⟨Z3375,Z7296,Z3375,Z3375⟩⟩,⟨⟨Z605,(R Z4548 u102 102),Z605,Z605⟩,⟨(R Z1364 u28 28),(R Z5335 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2408,(R Z6733 u74 74),Z2408,Z2408⟩,⟨Z3570,(R Z7616 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z782,Z4807,Z782,Z782⟩,⟨Z1584,Z5476,Z1584,Z1584⟩,⟨Z2677,(R Z6889 u74 74),Z2677,Z2677⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),(R (R Z4852 u102 102) u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1643,(R Z5515 u93 93),Z1643,Z1643⟩,⟨(R u126 Z2809 126),Z6926,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4246,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4985,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u98 Z1857 98),(R Z5636 u112 112),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u108 Z3116 108),(R Z7153 u74 74),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z454,(R Z4416 u93 93),Z454,Z454⟩,⟨(R Z1205 u20 20),(R Z5251 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2204,(R Z5796 u112 112),Z2204,Z2204⟩,⟨Z3433,Z7364,Z3433,Z3433⟩⟩,⟨⟨(R u46 Z667 46),(R Z4659 u112 112),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1392,(R Z5371 u102 102),Z1392,Z1392⟩,⟨(R u57 Z2512 57),(R Z6777 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R Z7734 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4002,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,(R Z4885 u112 112),Z882,Z882⟩,⟨(R u1 Z1675 1),(R (R Z5539 u93 93) u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6973,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4287 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5007 u102 102),Z1076,Z1076⟩,⟨(R u46 Z1926 46),(R Z5680 u112 112),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7203,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z522,(R Z4470 u102 102),Z522,Z522⟩,⟨Z1228,Z5283,Z1228,Z1228⟩,⟨(R Z2241 u105 105),Z5833,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3489,(R Z7472 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),Z4722,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1435 84),(R (R Z5424 u93 93) u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6818,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3691,(R Z7825 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4068 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z908,Z4929,Z908,Z908⟩,⟨Z1771,(R Z5573 u93 93),Z1771,Z1771⟩,⟨(R u57 Z2941 57),(R Z7040 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4319,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,Z5043,Z1118,Z1118⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5702,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3335,(R Z7252 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4529 u102 102),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5310,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5866,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3530,(R Z7559 u116 116),Z3530,Z3530⟩⟩,⟨⟨Z758,(R Z4777 u112 112),Z758,Z758⟩,⟨(R Z1547 u93 93),Z5452,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2655,Z6866,Z2655,Z2655⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4196,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),(R Z4959 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1816,(R Z5603 u102 102),Z1816,Z1816⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7070 u74 74),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4360,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R (R Z5224 u93 93) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,(R (R Z5733 u102 102) u112 112),Z2053,Z2053⟩,⟨Z3382,Z7302,Z3382,Z3382⟩⟩,⟨⟨Z625,Z4602,Z625,Z625⟩,⟨Z1370,(R Z5345 u112 112),Z1370,Z1370⟩,⟨(R Z2427 u63 63),(R Z6743 u74 74),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3579,Z7636,Z3579,Z3579⟩⟩,⟨⟨Z790,(R Z4820 u93 93),Z790,Z790⟩,⟨(R u127 Z1589 127),Z5483,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2719,(R Z6894 u74 74),Z2719,Z2719⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34932 ok34932)
