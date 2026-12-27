import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s28833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347495383051) (lf 57349) (lf 57349)) (node (lf 12148121765) (lf 7084369478396991160372) (lf 12148121765) (lf 12148121765)) (node (lf 13960298636) (lf 7305766411889671651336) (lf 13960298636) (lf 13960298636)) (node (lf 3490073) (lf 7674755355251759988778) (lf 3490073) (lf 3490073))) (node (node (lf 647199) (lf 6641530511643681980440) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 8486367065097252634678) (lf 1433647) (lf 1433647)) (node (lf 53332690034767) (lf 7453376395475658784780) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211591) (lf 999907975236354118) (lf 3211591) (lf 3211591))) (node (node (lf 12282224791) (lf 1008889886126374936) (lf 12282224791) (lf 12282224791)) (node (lf 12685058227) (lf 105561572573248) (lf 12685058227) (lf 12685058227)) (node (lf 9076870068535266394278) (lf 7674611231267590848538) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 126452897726475)) (node (node (lf 12819112095) (lf 1008892085149630492) (lf 12819112095) (lf 12819112095)) (node (lf 96111964126363120197550110) (lf 630578720528236552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7986798647) (lf 7453232293481722200100) (lf 7986798647) (lf 7986798647)) (lf 981879282806915079))) (node (node (node (lf 1335435) (lf 105561572507659) (lf 1335435) (lf 1335435)) (node (lf 15637733513) (lf 1116991671687921716) (lf 15637733513) (lf 15637733513)) (node (lf 13893198023) (lf 1044949471886704648) (lf 13893198023) (lf 13893198023)) (node (lf 3162407) (lf 8191246178216592326704) (lf 3162407) (lf 3162407))) (node (node (lf 7600842271574581133446) (lf 8855211858086892765208) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 9150593966940080570422) (lf 12819226795) (lf 12819226795)) (node (lf 6510338129) (lf 7305631311597431685142) (lf 6510338129) (lf 6510338129)) (lf 3178841)) (node (node (lf 10805780617) (lf 774704906270769180) (lf 10805780617) (lf 10805780617)) (node (lf 105015642841239) (lf 119853479051336) (lf 105015642841239) (lf 105015642841239)) (node (lf 1957999) (lf 7674755346455666966554) (lf 1957999) (lf 1957999)) (lf 83567715745803)) (node (node (lf 53330676293649) (lf 8043591158634331406380) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691421881) (lf 6272586614173472079880) (lf 106115691421881) (lf 106115691421881)) (node (lf 140754200363192) (lf 7453340379872779288612) (lf 140754200363192) (lf 140754200363192)) (lf 98959939239943))) (node (node (node (lf 40133852274697) (lf 1035947767908483083) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936280432214152) (lf 8265123228703135580212) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16174948559) (lf 693631314334793740) (lf 16174948559) (lf 16174948559)) (node (lf 3522861) (lf 936857586492899398) (lf 3522861) (lf 3522861))) (node (node (lf 10805715081) (lf 819738699897421848) (lf 10805715081) (lf 10805715081)) (node (lf 16174686383) (lf 123151745351738) (lf 16174686383) (lf 16174686383)) (node (lf 1153045214564843680) (lf 127555698081814) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424615)) (node (node (lf 711654513434574986) (lf 8264961085922410414108) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12416622745) (lf 131949851967560) (lf 12416622745) (lf 12416622745)) (node (lf 1974385) (lf 7453232291282698944544) (lf 1974385) (lf 1974385)) (lf 774704906874748956)) (node (node (lf 123708011454617) (lf 981879282807029804) (lf 123708011454617) (lf 123708011454617)) (node (lf 7121298999747529801888) (lf 6125057697579801018376) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 3195139) (lf 7453277330577507614758) (lf 3195139) (lf 3195139)) (lf 1116991672695062580))) (node (node (node (lf 1155085) (lf 131950455947364) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 9150620987438333214772) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 66526426767385) (lf 7453250294686092181516) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391803) (lf 7674737351848366751806) (lf 3391803) (lf 3391803))) (node (node (lf 12147990675) (lf 8265006119719660945432) (lf 12147990675) (lf 12147990675)) (node (lf 3557187603) (lf 123153758814266) (lf 3557187603) (lf 3557187603)) (node (lf 61029808136231) (lf 127553415872534) (lf 61029808136231) (lf 61029808136231)) (lf 3473785)) (node (node (lf 103914654638221) (lf 864776897073512476) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559197) (lf 1035951066443448416) (lf 12953559197) (lf 12953559197)) (node (lf 1153054011731607728) (lf 7674737335355692335136) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 85771235917852)) (node (node (lf 11476983971) (lf 94566456295468) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 6494019600652427411464) (lf 48933703852041) (lf 48933703852041)) (node (lf 3178765) (lf 7674755353052736733222) (lf 3178765) (lf 3178765)) (lf 1080963975187660854)))) (node (node (node (node (lf 548869) (lf 105557948628999) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 819754094939258932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6376005711) (lf 8191210127429340741640) (lf 6376005711) (lf 6376005711)) (node (lf 3277083) (lf 8191291210914331230250) (lf 3277083) (lf 3277083))) (node (node (lf 1302673) (lf 8043483061248158040088) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 100062269603894) (lf 7449485359) (lf 7449485359)) (node (lf 12913153249393756454942) (lf 1044946173620207628) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342663) (lf 1071984267951456326) (lf 3342663) (lf 3342663))) (node (node (lf 48930482233367) (lf 83571340247064) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685058213) (lf 8855419045659984740416) (lf 12685058213) (lf 12685058213)) (node (lf 136905372803303) (lf 7453277323980437848090) (lf 136905372803303) (lf 136905372803303)) (lf 702645113813434392)) (node (node (lf 14966579355) (lf 1008892086894460956) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 6124994647185017716744) (lf 106115691372703) (lf 106115691372703)) (node (lf 2023655) (lf 7453250307880231714852) (lf 2023655) (lf 2023655)) (lf 1008900883859898412))) (node (node (node (lf 2483101701) (lf 123151745351691) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 8265006135112823734324) (lf 12416491657) (lf 12416491657)) (node (lf 16040714439) (lf 8781650052977196253192) (lf 16040714439) (lf 16040714439)) (node (lf 3309863) (lf 1044946176036126768) (lf 3309863) (lf 3309863))) (node (node (lf 3288473613) (lf 810731499703140376) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 9150620988537844842550) (lf 16040583343) (lf 16040583343)) (node (lf 53332689952801) (lf 7674584207470803320854) (lf 53332689952801) (lf 53332689952801)) (lf 3211615)) (node (node (lf 828750302635278472) (lf 810733699665920028) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076626847213796245654) (lf 119855223881800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69826572574799) (lf 8781559990880253329434) (lf 69826572574799) (lf 69826572574799)) (lf 1008889885857349643)) (node (node (lf 87046201075363972919787536) (lf 8855247897879028072492) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389089) (lf 7453178234893030866952) (lf 106115691389089) (lf 106115691389089)) (node (lf 1720444884563640414) (lf 891802892078989348) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 864790093830291508))) (node (node (node (lf 9740205143286557491204) (lf 119856096591962) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994466657705893576714) (lf 9150566944242804670516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1080987069898670224) (lf 720652912099065868) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3309873) (lf 936859785516154954) (lf 3309873) (lf 3309873))) (node (node (lf 14027071633) (lf 819738703521300504) (lf 14027071633) (lf 14027071633)) (node (lf 16174686381) (lf 136347495497786) (lf 16174686381) (lf 16174686381)) (node (lf 6778806339) (lf 7453376400973216923670) (lf 6778806339) (lf 6778806339)) (lf 3375473)) (node (node (lf 1286173) (lf 864776894657544220) (lf 1286173) (lf 1286173)) (node (lf 136902151184537) (lf 8855446081551400173658) (lf 136902151184537) (lf 136902151184537)) (node (lf 202317723467824) (lf 765699903489130528) (lf 202317723467824) (lf 202317723467824)) (lf 810733698323546123)) (node (node (lf 8265006124671624773784) (lf 1116987273641410604) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602263833815416992) (lf 7453223270889304653832) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935)) (lf 98964502642699))) (node (node (node (lf 9887652997286160605194) (lf 136347495727115) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 103915728511147) (lf 864791188308705334) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376087579) (lf 8781415867995595816972) (lf 6376087579) (lf 6376087579)) (node (lf 3211583) (lf 7674755366246876266558) (lf 3211583) (lf 3211583))) (node (node (lf 1286297) (lf 981868287690866712) (lf 1286297) (lf 1286297)) (node (lf 12282405043) (lf 8456536122) (lf 12282405043) (lf 12282405043)) (node (lf 13208400238163494748198) (lf 7674566195271317061658) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3219847)) (node (node (lf 2214846491) (lf 1008892084880998428) (lf 2214846491) (lf 2214846491)) (node (lf 864795044384964764) (lf 9150621011627589025888) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 811059) (lf 909815091565248544) (lf 811059) (lf 811059)) (lf 1116978478555529244)) (node (node (lf 15235113123) (lf 8855419034664868462636) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061658451976) (lf 7305703361494888349704) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 3293453) (lf 936839987864404006) (lf 3293453) (lf 3293453)) (lf 100064014286859)))) (node (node (node (node (lf 548875) (lf 1008911876090232843) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 819754096684089396) (lf 15503515811) (lf 15503515811)) (node (lf 7449731147) (lf 891787498916200456) (lf 7449731147) (lf 7449731147)) (node (lf 3490077) (lf 909828291610361904) (lf 3490077) (lf 3490077))) (node (node (lf 1433739) (lf 6641602569237720039448) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 100064014434358) (lf 4228243495) (lf 4228243495)) (node (lf 123710025195679) (lf 1071933684510818316) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162443) (lf 8781650089261079969866) (lf 3162443) (lf 3162443))) (node (node (lf 10330573015638421454856) (lf 6715389547731715719196) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 34638307581975) (lf 9150593972437638709312) (lf 34638307581975) (lf 34638307581975)) (node (lf 136355549880550) (lf 909828290133966874) (lf 136355549880550) (lf 136355549880550)) (lf 810731505138958360)) (node (node (lf 1318945) (lf 9150620974244193681436) (lf 1318945) (lf 1318945)) (node (lf 105565935485086) (lf 7305586267904576503816) (lf 105565935485086) (lf 105565935485086)) (node (lf 206716307161176) (lf 7305703376888051138596) (lf 206716307161176) (lf 206716307161176)) (lf 1035922481624170540))) (node (node (node (lf 188423) (lf 126450682888203) (lf 188423) (lf 188423)) (node (lf 15637881009) (lf 864790092957876276) (lf 15637881009) (lf 15637881009)) (node (lf 62127843434569) (lf 5903651734897633214476) (lf 62127843434569) (lf 62127843434569)) (node (lf 3244331) (lf 1071953475720118320) (lf 3244331) (lf 3244331))) (node (node (lf 5435957257) (lf 8264952076524132401176) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 1116992771602710582) (lf 35737416605713) (lf 35737416605713)) (node (lf 12986944728738332016672) (lf 747680007421476886) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490145)) (node (node (lf 50031738724379) (lf 8486313007608072929308) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 1117015860944044104) (lf 12416639157) (lf 12416639157)) (node (lf 13503521126143398363182) (lf 127553684307994) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1035911484024225803)) (node (node (lf 123705863954585) (lf 7084369473998944649260) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744801) (lf 6051252706886319079432) (lf 141300197744801) (lf 141300197744801)) (node (lf 17249018097) (lf 1044946175230820388) (lf 17249018097) (lf 17249018097)) (lf 1008905281637974068))) (node (node (node (lf 106507) (lf 1035951066443415563) (lf 106507) (lf 106507)) (node (lf 11611234467) (lf 8855446060660679245876) (lf 11611234467) (lf 11611234467)) (node (lf 16510599366) (lf 738667310608580620) (lf 16510599366) (lf 16510599366)) (node (lf 3473717) (lf 1071967774337515594) (lf 3473717) (lf 3473717))) (node (node (lf 5570224147) (lf 1008889885857628184) (lf 5570224147) (lf 5570224147)) (node (lf 16174817457) (lf 1035947767908483130) (lf 16174817457) (lf 16174817457)) (node (lf 23891583074) (lf 1044943975268007958) (lf 23891583074) (lf 23891583074)) (lf 3539313)) (node (node (lf 2214830093) (lf 85768618328092) (lf 2214830093) (lf 2214830093)) (node (lf 32439015923739) (lf 1080983764853358682) (lf 32439015923739) (lf 32439015923739)) (node (lf 141303419363537) (lf 909828290536620064) (lf 141303419363537) (lf 141303419363537)) (lf 85771235573788)) (node (node (lf 1335331) (lf 8265006130714777223212) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 8781388844198808289288) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 3547567) (lf 127555698212902) (lf 3547567) (lf 3547567)) (lf 864791193341919286))) (node (node (node (lf 11611021453) (lf 1117019160485757030) (lf 11611021453) (lf 11611021453)) (node (lf 97318390243469) (lf 100062269489206) (lf 97318390243469) (lf 97318390243469)) (node (lf 14899962058) (lf 1044931879968833548) (lf 14899962058) (lf 14899962058)) (node (lf 3350935) (lf 936853182003937342) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 1080947480969412632) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 1117024657037197370) (lf 12282388627) (lf 12282388627)) (node (lf 131407277777095) (lf 6272640667264605274138) (lf 131407277777095) (lf 131407277777095)) (lf 3408255)) (node (node (lf 2080595991) (lf 1116978477548503068) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211759) (lf 136347898544228) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859763) (lf 936836689329520672) (lf 1859763) (lf 1859763)) (lf 85771236130844)) (node (node (lf 55528894341157) (lf 9150593961442522431532) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698537163) (lf 1044931879700398088) (lf 14698537163) (lf 14698537163)) (node (lf 3260687) (lf 828759099868315690) (lf 3260687) (lf 3260687)) (lf 4832313355)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035933474257109003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1008905279020417076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448523) (lf 8191264170624869285896) (lf 14027448523) (lf 14027448523)) (node (lf 3277089) (lf 7674701315354766327856) (lf 3277089) (lf 3277089))) (node (node (lf 1695879) (lf 774702703623634968) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 8855419040162426601526) (lf 11879702695) (lf 11879702695)) (node (lf 14967070879) (lf 693636811892932630) (lf 14967070879) (lf 14967070879)) (node (lf 3211601) (lf 127558247759960) (lf 3211601) (lf 3211601))) (node (node (lf 12416393367) (lf 8264916049926136627228) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091763) (lf 9150620994035402981440) (lf 105015777091763) (lf 105015777091763)) (node (lf 15973761226) (lf 7453340374375221149722) (lf 15973761226) (lf 15973761226)) (lf 83572212318232)) (node (node (lf 53328528777241) (lf 6715425585324827770924) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 8191029983444245594120) (lf 35738356162593) (lf 35738356162593)) (node (lf 140754200477928) (lf 855785095276511268) (lf 140754200477928) (lf 140754200477928)) (lf 1116987274916986924))) (node (node (node (lf 1237127) (lf 9329164360) (lf 1237127) (lf 1237127)) (node (lf 1044936280432230564) (lf 1035926877187407924) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12396644407632502259728) (lf 7010456379322219577356) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3391789) (lf 104465953390654) (lf 3391789) (lf 3391789))) (node (node (lf 9731940489) (lf 9150395792063801491480) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 105559827677242) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 141302345375905) (lf 855785094336987158) (lf 141302345375905) (lf 141302345375905)) (lf 3424613)) (node (node (lf 85232590957989897477251082) (lf 819740897981153308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416639129) (lf 136347495727176) (lf 12416639129) (lf 12416639129)) (node (lf 16175194287) (lf 7674584212968361459744) (lf 16175194287) (lf 16175194287)) (lf 1116976279532273688)) (node (node (lf 106113677893777) (lf 9150404810258172526636) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 7453205256490795139080) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248952513) (lf 127554355396644) (lf 17248952513) (lf 17248952513)) (lf 1035926877187244043))) (node (node (node (lf 1155211) (lf 1117015862219309152) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 1080962874132430900) (lf 26941055131685) (lf 26941055131685)) (node (lf 135254830006422) (lf 7453232280287582666764) (lf 135254830006422) (lf 135254830006422)) (node (lf 3408183) (lf 15570763864) (lf 3408183) (lf 3408183))) (node (node (lf 10403111059) (lf 1116976278525132824) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 123152013983802) (lf 1466419) (lf 1466419)) (node (lf 23891583012) (lf 1044946174291296278) (lf 23891583012) (lf 23891583012)) (lf 3375481)) (node (node (lf 12684861595) (lf 85770363158556) (lf 12684861595) (lf 12684861595)) (node (lf 1414162721943142426) (lf 1035947769519194202) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141303419117745) (lf 7453340377673756033056) (lf 141303419117745) (lf 141303419117745)) (lf 981870490002604060)) (node (node (lf 11208532131) (lf 94564711465004) (lf 11208532131) (lf 11208532131)) (node (lf 126457663250566) (lf 7453232278088559411208) (lf 126457663250566) (lf 126457663250566)) (node (lf 3227913) (lf 7674737338654227218470) (lf 3227913) (lf 3227913)) (lf 1008906381418037302))) (node (node (node (lf 385041) (lf 131950456062064) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 864791188845625398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 794715) (lf 101164465717260) (lf 794715) (lf 794715)) (node (lf 3473729) (lf 127556100227134) (lf 3473729) (lf 3473729))) (node (node (lf 10256632915856606773254) (lf 981868288362102808) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 20669964338) (lf 105559827742784) (lf 20669964338) (lf 20669964338)) (node (lf 131407143526599) (lf 747682206444732442) (lf 131407143526599) (lf 131407143526599)) (lf 94567060045835)) (node (node (lf 6375596055) (lf 8486484144393913319452) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705591) (lf 6051162634893771505672) (lf 69823216705591) (lf 69823216705591)) (node (lf 8121147495) (lf 127554086961184) (lf 8121147495) (lf 8121147495)) (lf 94561892663307)) (node (node (lf 10773348923200854310916) (lf 1035922480751755308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712331) (lf 936849886690279432) (lf 1712331) (lf 1712331)) (node (lf 3227927) (lf 855785095679164458) (lf 3227927) (lf 3227927)) (lf 123154631229498))))) (node (node (node (node (node (lf 90117) (lf 136348770959418) (lf 90117) (lf 90117)) (node (lf 98967590576290) (lf 819754093060210740) (lf 98967590576290) (lf 98967590576290)) (node (lf 1695823) (lf 7453340364479616499720) (lf 1695823) (lf 1695823)) (node (lf 3162395) (lf 909820589123387434) (lf 3162395) (lf 3162395))) (node (node (lf 81605370723245044590002182) (lf 702645108646051864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 9150449851752004452406) (lf 3288719403) (lf 3288719403)) (node (lf 69825498701915) (lf 891789697939456012) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227975) (lf 127556637098054) (lf 3227975) (lf 3227975))) (node (node (lf 6715326495144419672198) (lf 8486511163792654336024) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170917) (lf 8265123235300205346880) (lf 12148170917) (lf 12148170917)) (node (lf 8781695141208057757862) (lf 765696604954247194) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 131950455947275)) (node (node (lf 14966595743) (lf 8486511165991677591580) (lf 14966595743) (lf 14966595743)) (node (lf 96114251527134608856825886) (lf 1044912088490803208) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16712130791) (lf 747687704002871332) (lf 16712130791) (lf 16712130791)) (lf 981879282806915083))) (node (node (node (lf 1335443) (lf 105562445430848) (lf 1335443) (lf 1335443)) (node (lf 12416589989) (lf 98964502691892) (lf 12416589989) (lf 12416589989)) (node (lf 14966972619) (lf 999873890375893000) (lf 14966972619) (lf 14966972619)) (node (lf 3211559) (lf 1044943977012838448) (lf 3211559) (lf 3211559))) (node (node (lf 1187857) (lf 9150359763266782461976) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 1008906380545622070) (lf 16040452267) (lf 16040452267)) (node (lf 6510338081) (lf 7453205264187376533526) (lf 6510338081) (lf 6510338081)) (lf 3227993)) (node (node (lf 12416458905) (lf 6715425576528734748700) (lf 12416458905) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 1035947767908483144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69826572574823) (lf 909811793030365210) (lf 69826572574823) (lf 69826572574823)) (lf 83572212432920)) (node (node (lf 87045020344130017658339344) (lf 8264952087519248678956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691421873) (lf 828747002958528520) (lf 106115691421873) (lf 106115691421873)) (node (lf 2105533) (lf 7674701308757696561188) (lf 2105533) (lf 2105533)) (lf 98959939239947))) (node (node (node (lf 9739988966106397196292) (lf 1080983764853276683) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 981883681524891700) (lf 1400875) (lf 1400875)) (node (lf 16175079633) (lf 8191048000041778364428) (lf 16175079633) (lf 16175079633)) (node (lf 3178801) (lf 108863999901766) (lf 3178801) (lf 3178801))) (node (node (lf 11879456905) (lf 8043600154838469885976) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607919) (lf 6711476282) (lf 132504104607919) (lf 132504104607919)) (node (lf 140752589553824) (lf 7453340372176197894166) (lf 140752589553824) (lf 140752589553824)) (lf 3457383)) (node (node (lf 8043492070650799079562) (lf 819740900799725596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 136347898544200) (lf 16711622837) (lf 16711622837)) (node (lf 62129856716849) (lf 747685504979615776) (lf 62129856716849) (lf 62129856716849)) (lf 774704900767711243)) (node (node (lf 123708011454609) (lf 1008900880973905964) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595545776) (lf 6272631650169745866760) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 3227907) (lf 792724799788285990) (lf 3227907) (lf 3227907)) (lf 1116991671687872523))) (node (node (node (lf 80999653353768227677749252) (lf 131948912345099) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 1035926878798266420) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1549291054346862616) (lf 765688908372852748) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3440955) (lf 891817185730150462) (lf 3440955) (lf 3440955))) (node (node (lf 1286291) (lf 864774698050256920) (lf 1286291) (lf 1286291)) (node (lf 3959873587) (lf 126450683117626) (lf 3959873587) (lf 3959873587)) (node (lf 65427854647335) (lf 1071939182068957206) (lf 65427854647335) (lf 65427854647335)) (lf 3506553)) (node (node (lf 12684861581) (lf 9150449837458353291292) (lf 12684861581) (lf 12684861581)) (node (lf 12685058221) (lf 1080987063388242016) (lf 12685058221) (lf 12685058221)) (node (lf 1153054011328954544) (lf 891800693055733792) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 1035913685262712860)) (node (node (lf 12013854883) (lf 8265123224305089069100) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061658452038) (lf 828755799051681800) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 3195149) (lf 909818390100131878) (lf 3195149) (lf 3195149)) (lf 1080963973643681803)))) (node (node (node (node (lf 548871) (lf 981890277923356683) (lf 548871) (lf 548871)) (node (lf 10847144912193109417990) (lf 8486322028001467220020) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449747535) (lf 1044939576281907208) (lf 7449747535) (lf 7449747535)) (node (lf 3293467) (lf 999892582073565226) (lf 3293467) (lf 3293467))) (node (node (lf 1433745) (lf 702645111464624152) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 1035927976699035702) (lf 3154468903) (lf 3154468903)) (node (lf 12913288357932668928030) (lf 936825694213242892) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408201) (lf 936859779073704010) (lf 3408201) (lf 3408201))) (node (node (lf 48929945346057) (lf 9150666008041444212760) (lf 48929945346057) (lf 48929945346057)) (node (lf 846777897163571364) (lf 9150566950839874437184) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16175145191) (lf 792718202718519322) (lf 16175145191) (lf 16175145191)) (lf 702645114081869848)) (node (node (lf 12819095703) (lf 1035913683048103964) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 6493929528659879837704) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577781943) (lf 765702102512386084) (lf 16577781943) (lf 16577781943)) (lf 94564711235595))) (node (node (node (lf 2483134469) (lf 9060515912) (lf 2483134469) (lf 2483134469)) (node (lf 15637880997) (lf 864790091213045812) (lf 15637880997) (lf 15637880997)) (node (lf 16040845519) (lf 828744804203675660) (lf 16040845519) (lf 16040845519)) (node (lf 3326247) (lf 936845485422542896) (lf 3326247) (lf 3326247))) (node (node (lf 5435957261) (lf 7084360455804573614104) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1035927978309894198) (lf 1450033) (lf 1450033)) (node (lf 6510288929) (lf 738672808166719510) (lf 6510288929) (lf 6510288929)) (lf 3277151)) (node (node (lf 1269787) (lf 8043591149838238384156) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 123152013983816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69826572574767) (lf 936833390794637338) (lf 69826572574767) (lf 69826572574767)) (lf 1008889888743620632)) (node (node (lf 87046201075363972785569808) (lf 9150395803058917769260) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197744825) (lf 7674539163777948139528) (lf 141300197744825) (lf 141300197744825)) (node (lf 1720444884563640382) (lf 7674755351953225105444) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 98965375221812))) (node (node (node (lf 9740205143287027277830) (lf 123152013983755) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10994520702001000833034) (lf 981883683269722164) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16577716423) (lf 1044923083875680268) (lf 16577716423) (lf 16577716423)) (node (lf 3375413) (lf 111063023157322) (lf 3375413) (lf 3375413))) (node (node (lf 14027202705) (lf 864774695634288664) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 8456306746) (lf 106114751766673) (lf 106114751766673)) (node (lf 1892579) (lf 7674737329858134196246) (lf 1892579) (lf 1892579)) (lf 3408241)) (node (node (lf 18143888236557) (lf 85766739279900) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 9150593986731289870426) (lf 16711622809) (lf 16711622809)) (node (lf 141303419363561) (lf 7453277327278972731424) (lf 141303419363561) (lf 141303419363561)) (lf 810733704162213916)) (node (node (lf 8265006124671624773776) (lf 94566456180780) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 7674584199774221926408) (lf 5033746499) (lf 5033746499)) (node (lf 3449251) (lf 936849888703545382) (lf 3449251) (lf 3449251)) (lf 98965375664180))) (node (node (node (lf 9887652997285959254020) (lf 136348770959460) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390292621) (lf 100060390441014) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107521051) (lf 828759097855049740) (lf 6107521051) (lf 6107521051)) (node (lf 3244351) (lf 909831584239665214) (lf 3244351) (lf 3244351))) (node (node (lf 1482905) (lf 1008889885857742872) (lf 1482905) (lf 1482905)) (node (lf 12148170915) (lf 1080990361923141690) (lf 12148170915) (lf 12148170915)) (node (lf 131407277777123) (lf 720660608680460314) (lf 131407277777123) (lf 131407277777123)) (lf 3416479)) (node (node (lf 2214846487) (lf 85768618442780) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 1035951068054077536) (lf 1564735) (lf 1564735)) (node (lf 1666396739890462770) (lf 8191264183819008819232) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116978477548142603)) (node (node (lf 8338730055520019054755) (lf 9150566939844758159404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1486230763019452426) (lf 7453277314084833198088) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3162383) (lf 999890383050309670) (lf 3162383) (lf 3162383)) (lf 100064887291958)))) (node (node (node (node (lf 286739) (lf 1008911878976176192) (lf 286739) (lf 286739)) (node (lf 12282355879) (lf 864790088797077556) (lf 12282355879) (lf 12282355879)) (node (lf 6375989319) (lf 1044943974328483848) (lf 6375989319) (lf 6375989319)) (node (lf 3178785) (lf 101166881636400) (lf 3178785) (lf 3178785))) (node (node (lf 1695883) (lf 6715389545532692463640) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 8265123229802647207990) (lf 7449468967) (lf 7449468967)) (node (lf 15101321423) (lf 6272586621870053474326) (lf 15101321423) (lf 15101321423)) (node (lf 3195211) (lf 999913472794493008) (lf 3195211) (lf 3195211))) (node (node (lf 1261056276323049480) (lf 774704901707366428) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 65425170161703) (lf 1008911878103760960) (lf 65425170161703) (lf 65425170161703)) (node (lf 16040878251) (lf 101165405241370) (lf 16040878251) (lf 16040878251)) (lf 819738698689216523)) (node (node (lf 35736342749213) (lf 1035913684658733084) (lf 35736342749213) (lf 35736342749213)) (node (lf 864796144030826654) (lf 7453160220494521352200) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 25233924214) (lf 7453277329477995986980) (lf 25233924214) (lf 25233924214)) (lf 1080958476085461003))) (node (node (node (lf 319495) (lf 126453166161992) (lf 319495) (lf 319495)) (node (lf 15637815433) (lf 981883680853655604) (lf 15637815433) (lf 15637815433)) (node (lf 62128917192783) (lf 6125012663782550487052) (lf 62128917192783) (lf 62128917192783)) (node (lf 3260715) (lf 891817192172601406) (lf 3260715) (lf 3260715))) (node (node (lf 3288604689) (lf 810731502521712664) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 105557948629050) (lf 62126769446957) (lf 62126769446957)) (node (lf 141302345490641) (lf 7453250300183650320406) (lf 141302345490641) (lf 141302345490641)) (lf 3514795)) (node (node (lf 50031738740763) (lf 8855247889082935050268) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 123153758814280) (lf 136901614297269) (lf 136901614297269)) (node (lf 13503584176538181550126) (lf 1071941381092212762) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1080947482513244184)) (node (node (lf 123708011454623) (lf 819749695013699628) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171377) (lf 828750301493461000) (lf 106115557171377) (lf 106115557171377)) (node (lf 17249018081) (lf 936838888352776228) (lf 17249018081) (lf 17249018081)) (lf 1008905279020367883))) (node (node (node (lf 221195) (lf 1080987063388209163) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 9150593965840568942644) (lf 11745452195) (lf 11745452195)) (node (lf 14899789974) (lf 1044925282898968588) (lf 14899789974) (lf 14899789974)) (node (lf 3506485) (lf 114361558040656) (lf 3506485) (lf 3506485))) (node (node (lf 1237139) (lf 83569595072536) (lf 1237139) (lf 1237139)) (node (lf 16174686353) (lf 1080983764853276730) (lf 16174686353) (lf 16174686353)) (node (lf 195719848542244) (lf 7674755344256643710998) (lf 195719848542244) (lf 195719848542244)) (lf 3359091)) (node (node (lf 1279039888305635340) (lf 1035913683047759900) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814629418) (lf 1117012562409193562) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 132507191877809) (lf 101165807894560) (lf 132507191877809) (lf 132507191877809)) (lf 864776894657298443)) (node (node (lf 2617548835) (lf 864785694911365164) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 6272640657369000624136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3383707) (lf 1071957877524906022) (lf 3383707) (lf 3383707)) (lf 981884783653765174))) (node (node (node (lf 11611119757) (lf 1117019159478976523) (lf 11611119757) (lf 11611119757)) (node (lf 103915728511117) (lf 1035927976698921014) (lf 103915728511117) (lf 103915728511117)) (node (lf 14899962010) (lf 855785093665898508) (lf 14899962010) (lf 14899962010)) (node (lf 3375425) (lf 8191291221909447508030) (lf 3375425) (lf 3375425))) (node (node (lf 84022336846697872777953286) (lf 1116976278525247512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 819754100241744018) (lf 136347898544186) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 131407277777063) (lf 828753601236353050) (lf 131407277777063) (lf 131407277777063)) (lf 3441023)) (node (node (lf 4228112411) (lf 85770363273244) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956087) (lf 1117019159881777254) (lf 69823350956087) (lf 69823350956087)) (node (lf 16510632114) (lf 8191291205416773091360) (lf 16510632114) (lf 16510632114)) (lf 810742494416699403)) (node (node (lf 55528357404677) (lf 1008900882987483180) (lf 55528357404677) (lf 55528357404677)) (node (lf 1695947) (lf 855785093397463048) (lf 1695947) (lf 1695947)) (node (lf 3293455) (lf 7453277332776530870314) (lf 3293455) (lf 3293455)) (lf 119856096297018)))) (node (node (node (node (lf 1204359) (lf 1080969472745799744) (lf 1204359) (lf 1204359)) (node (lf 12416589991) (lf 98962757861428) (lf 12416589991) (lf 12416589991)) (node (lf 14027448519) (lf 1044946173351772168) (lf 14027448519) (lf 14027448519)) (node (lf 3326241) (lf 1044939578966261808) (lf 3326241) (lf 3326241))) (node (node (lf 1433759) (lf 8043555118842196099096) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 9150566945342316298294) (lf 12819243183) (lf 12819243183)) (node (lf 1008928926708908190) (lf 6051252714582900473878) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244369) (lf 130857453863000) (lf 3244369) (lf 3244369))) (node (node (lf 88520954929289) (lf 8486276978811053899804) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957927) (lf 1035933475868033088) (lf 101717107957927) (lf 101717107957927)) (node (lf 15973761194) (lf 855768597501820954) (lf 15973761194) (lf 15973761194)) (lf 864774700399067160)) (node (node (lf 53330676293661) (lf 810742494819418156) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028272) (lf 1044917586049024008) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153058410315186360) (lf 909828290805055524) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 94566456066059))) (node (node (node (lf 1368199) (lf 1008926169741606923) (lf 1368199) (lf 1368199)) (node (lf 1044931881714614408) (lf 1080962874132201524) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12396716473473078771728) (lf 7305604284502109274124) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3440941) (lf 127556101013566) (lf 3440941) (lf 3440941))) (node (node (lf 10805715085) (lf 810731504266543128) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 1035933474257109050) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 140752589668560) (lf 909828289865531414) (lf 140752589668560) (lf 140752589668560)) (lf 3457381)) (node (node (lf 85232590957989897410068490) (lf 7084369465202851627036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 8456536136) (lf 16711622839) (lf 16711622839)) (node (lf 16040911055) (lf 738678305724858400) (lf 16040911055) (lf 16040911055)) (lf 1116976279800709144)) (node (node (lf 123705863938193) (lf 819749698637578284) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197695665) (lf 7674566185375712411656) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821441) (lf 828755801064947750) (lf 17248821441) (lf 17248821441)) (lf 1080962875676033076))) (node (node (node (lf 1269899) (lf 123154363039840) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 1116991671688265780) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769417) (lf 747674509863337996) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424567) (lf 130854232637528) (lf 3424567) (lf 3424567))) (node (node (lf 12013723795) (lf 83571339903000) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1035951066443415610) (lf 3691421747) (lf 3691421747)) (node (lf 1892455) (lf 8781559988681230073878) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 103914386186381) (lf 864776895194464284) (lf 103914386186381) (lf 103914386186381)) (node (lf 11584834533905444192282) (lf 9150666044325327929434) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1153054011731804368) (lf 855771896036704288) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 1008892084880637959)) (node (node (lf 11476967587) (lf 1035922479140896812) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 7674593206973476683784) (lf 48933703852103) (lf 48933703852103)) (node (lf 3260681) (lf 891803991590617126) (lf 3260681) (lf 3260681)) (lf 100062269456395))) (node (node (node (lf 253963) (lf 131949851967499) (lf 253963) (lf 253963)) (node (lf 846773498580123788) (lf 8043645207327418089526) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 745501) (lf 127555697999884) (lf 745501) (lf 745501)) (node (lf 3522881) (lf 1071984267414585406) (lf 3522881) (lf 3522881))) (node (node (lf 10671562903) (lf 8855419023669752184856) (lf 10671562903) (lf 10671562903)) (node (lf 169328347856932) (lf 1035933474257174592) (lf 169328347856932) (lf 169328347856932)) (node (lf 127008828350631) (lf 828755800259641370) (lf 127008828350631) (lf 127008828350631)) (lf 100064618266635)) (node (node (lf 6375858207) (lf 8855419025868775440412) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705583) (lf 6272523563778688778248) (lf 69823216705583) (lf 69823216705583)) (node (lf 8121147447) (lf 1071944679627096096) (lf 8121147447) (lf 8121147447)) (lf 94567328596012)) (node (node (lf 10773348927598900822020) (lf 9150666019036560490540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027415693) (lf 101164197281800) (lf 14027415693) (lf 14027415693)) (node (lf 3277079) (lf 909828291207708714) (lf 3277079) (lf 3277079)) (lf 6711361547))))) (node (node (node (node (node (lf 155653) (lf 8456192011) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 8043600170231632674868) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 7674701293364533772296) (lf 5436465227) (lf 5436465227)) (node (lf 3195163) (lf 8191264189316566958122) (lf 3195163) (lf 3195163))) (node (node (lf 1187979) (lf 7084252369413516525592) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 864791192469504054) (lf 3288719399) (lf 3288719399)) (node (lf 69825498701903) (lf 7674755338759085572108) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260743) (lf 1071965570348023878) (lf 3260743) (lf 3260743))) (node (node (lf 1253401) (lf 9150593950447406153752) (lf 1253401) (lf 1253401)) (node (lf 12685090997) (lf 981890278594658368) (lf 12685090997) (lf 12685090997)) (node (lf 9076870068535266164902) (lf 8191120065332397817882) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 136348502523915)) (node (node (lf 10671579287) (lf 8855446047466539712540) (lf 10671579287) (lf 10671579287)) (node (lf 96114251522628260181950494) (lf 5682272789415183171592) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2040055) (lf 828755800930730020) (lf 2040055) (lf 2040055)) (lf 981879286095626284))) (node (node (node (lf 89070240874630) (lf 123151745351687) (lf 89070240874630) (lf 89070240874630)) (node (lf 11879620745) (lf 864790089333997620) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 127552476348424) (lf 16040714443) (lf 16040714443)) (node (lf 3227943) (lf 909823887658270768) (lf 3227943) (lf 3227943))) (node (node (lf 1140957193) (lf 774702707247513624) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 1116992771199893558) (lf 12819226791) (lf 12819226791)) (node (lf 53332690018385) (lf 720658409657204758) (lf 53332690018385) (lf 53332690018385)) (lf 3277145)) (node (node (lf 12416393353) (lf 810733698726395932) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925158) (lf 1080983764853276744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62129856897103) (lf 8191264180520473935898) (lf 62129856897103) (lf 62129856897103)) (lf 981868290979348504)) (node (node (lf 87046200935750735069642768) (lf 810742497637990444) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691421857) (lf 7010456377123196321800) (lf 106115691421857) (lf 106115691421857)) (node (lf 2097340) (lf 7453376408669798318116) (lf 2097340) (lf 2097340)) (lf 98965375107124))) (node (node (node (lf 79791760533807327459983364) (lf 1117012562409111563) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 8486484157588052852788) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101206673) (lf 8781343810401557757964) (lf 15101206673) (lf 15101206673)) (node (lf 3211569) (lf 999907981276201030) (lf 3211569) (lf 3211569))) (node (node (lf 14026940553) (lf 819738701776470040) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 126450682888250) (lf 12953460909) (lf 12953460909)) (node (lf 1859683) (lf 855766398478565398) (lf 1859683) (lf 1859683)) (lf 3285391)) (node (node (lf 981871590655615114) (lf 9150404801462079504412) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953526425) (lf 1008926170010091610) (lf 12953526425) (lf 12953526425)) (node (lf 202317723713616) (lf 7010528447911373914144) (lf 202317723713616) (lf 202317723713616)) (lf 774704907143184412)) (node (node (lf 7084274890716363292816) (lf 94564711350316) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9445602264933595545760) (lf 6493992579054663139336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 3252619) (lf 855785095410728998) (lf 3252619) (lf 3252619)) (lf 1116991672963498036))) (node (node (node (lf 9887580933094851559428) (lf 131950724382820) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1351104630041640972) (lf 9150666023434607001652) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1794139) (lf 8191120057635816423436) (lf 1794139) (lf 1794139)) (node (lf 3473723) (lf 8191246185913173721150) (lf 3473723) (lf 3473723))) (node (node (lf 1482899) (lf 9150449835259330035736) (lf 1482899) (lf 1482899)) (node (lf 3959840803) (lf 131948912345146) (lf 3959840803) (lf 3959840803)) (node (lf 13208400242012121219142) (lf 7010483408616565243930) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539321)) (node (node (lf 846764701413228684) (lf 864776898818342940) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058205) (lf 1117015860944076896) (lf 12685058205) (lf 12685058205)) (node (lf 974947) (lf 1044943975939096608) (lf 974947) (lf 974947)) (lf 1035913683047514123)) (node (node (lf 15235080355) (lf 981879283478380588) (lf 15235080355) (lf 15235080355)) (node (lf 1477224663142154248) (lf 7305676339897124077576) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3244301) (lf 8191264187117543702566) (lf 3244301) (lf 3244301)) (lf 1116992772206690358)))) (node (node (node (node (lf 155659) (lf 981890281211904064) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 8855256909476329340980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 7453376393276635529224) (lf 5302214727) (lf 5302214727)) (node (lf 3391773) (lf 127554758049834) (lf 3391773) (lf 3391773))) (node (node (lf 1695889) (lf 9150287705672744402968) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1080963973643829302) (lf 4228243499) (lf 4228243499)) (node (lf 15101321435) (lf 999876089399148556) (lf 15101321435) (lf 15101321435)) (node (lf 3457353) (lf 1044949476315889738) (lf 3457353) (lf 3457353))) (node (node (lf 48930482233353) (lf 1116976278928293912) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499191) (lf 981890280339488832) (lf 1499191) (lf 1499191)) (node (lf 16712016103) (lf 8191147086930162090010) (lf 16712016103) (lf 16712016103)) (lf 774702701744422923)) (node (node (lf 14966579351) (lf 1116978477548732444) (lf 14966579351) (lf 14966579351)) (node (lf 105565935550638) (lf 828744803935240200) (lf 105565935550638) (lf 105565935550638)) (node (lf 2023607) (lf 1044928583044513828) (lf 2023607) (lf 2023607)) (lf 94567328940076))) (node (node (node (lf 1105927) (lf 9328951368) (lf 1105927) (lf 1105927)) (node (lf 15637717129) (lf 8486367063997741006900) (lf 15637717129) (lf 15637717129)) (node (lf 1712209) (lf 7453160222693544607756) (lf 1712209) (lf 1712209)) (node (lf 3162411) (lf 999895880608448560) (lf 3162411) (lf 3162411))) (node (node (lf 2214731785) (lf 810731500642664472) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 9150666024534118629430) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223393) (lf 828753600967917590) (lf 6510223393) (lf 6510223393)) (lf 3318163)) (node (node (lf 32437673631771) (lf 8264952078723155656732) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653868811560468630) (lf 1035951066443415624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69826438291535) (lf 8191291202118238208026) (lf 69826438291535) (lf 69826438291535)) (lf 83569594793995)) (node (node (lf 106113677910173) (lf 810742499382820908) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 693629115311538184) (lf 106115691323553) (lf 106115691323553)) (node (lf 1720444884563509310) (lf 909817290588504100) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 981883684142137396))) (node (node (node (lf 83572548509830) (lf 123154631262304) (lf 83572548509830) (lf 83572548509830)) (node (lf 10994520702000933650442) (lf 1008905279289163828) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966907031) (lf 828752500785184780) (lf 14966907031) (lf 14966907031)) (node (lf 3391797) (lf 999910180299456586) (lf 3391797) (lf 3391797))) (node (node (lf 1204243) (lf 83567716024344) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 1008926169741606970) (lf 132504104607917) (lf 132504104607917)) (node (lf 15504007331) (lf 891795195497594902) (lf 15504007331) (lf 15504007331)) (lf 3457393)) (node (node (lf 2214830107) (lf 981870486714007580) (lf 2214830107) (lf 2214830107)) (node (lf 9150449853405433594008) (lf 1008926171754922074) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 132507192074449) (lf 1044931881311010848) (lf 132507192074449) (lf 132507192074449)) (lf 819740903416971292)) (node (node (lf 8265006124671624741008) (lf 864785691287486508) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630279) (lf 738665111585325064) (lf 1630279) (lf 1630279)) (node (lf 3482023) (lf 101166210547750) (lf 3482023) (lf 3482023)) (lf 100059450884107))) (node (node (node (lf 95118293082253) (lf 8456536075) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059301) (lf 981884780365168694) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232909840411) (lf 7453277316283856453644) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 8191264200311683235902) (lf 3277119) (lf 3277119))) (node (node (lf 1482909) (lf 83569595187224) (lf 1482909) (lf 1482909)) (node (lf 12148170899) (lf 1117019159478976570) (lf 12148170899) (lf 12148170899)) (node (lf 128108608643271) (lf 828752501724708890) (lf 128108608643271) (lf 128108608643271)) (lf 3359103)) (node (node (lf 4228128799) (lf 1035913683047874588) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 1117015861346893920) (lf 35738356244535) (lf 35738356244535)) (node (lf 2023651) (lf 1044946174962384928) (lf 2023651) (lf 2023651)) (lf 1116978478823964700)) (node (node (lf 1351717) (lf 981879285223211052) (lf 1351717) (lf 1351717)) (node (lf 1486237360290619402) (lf 7674638242969750470664) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 3211535) (lf 127554489614374) (lf 3211535) (lf 3211535)) (lf 105557411708939)))) (node (node (node (node (lf 548883) (lf 105562445217856) (lf 548883) (lf 548883)) (node (lf 15503646887) (lf 98960878813236) (lf 15503646887) (lf 15503646887)) (node (lf 7449731143) (lf 7674755336560062316552) (lf 7449731143) (lf 7449731143)) (node (lf 3211553) (lf 127555698294832) (lf 3211553) (lf 3211553))) (node (node (lf 1302663) (lf 774702702684110872) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 981884781036519478) (lf 7449600047) (lf 7449600047)) (node (lf 15101321375) (lf 828747003898052630) (lf 15101321375) (lf 15101321375)) (node (lf 3293515) (lf 127557308186704) (lf 3293515) (lf 3293515))) (node (node (lf 10805780631) (lf 774704902646890524) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503578662) (lf 1116998268758032448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16040681643) (lf 127555698114586) (lf 16040681643) (lf 16040681643)) (lf 83571943882776)) (node (node (lf 53328528793625) (lf 9150666010240467468316) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015575691422) (lf 7674521149379438624776) (lf 105015575691422) (lf 105015575691422)) (node (lf 206716307161176) (lf 792723700276658212) (lf 206716307161176) (lf 206716307161176)) (lf 1116987274648551468))) (node (node (node (lf 581639) (lf 136348502523976) (lf 581639) (lf 581639)) (node (lf 15637880969) (lf 1008905279020531764) (lf 15637880969) (lf 15637880969)) (node (lf 62128917192777) (lf 6272586616372495335436) (lf 62128917192777) (lf 62128917192777)) (node (lf 3309867) (lf 909831590682116158) (lf 3309867) (lf 3309867))) (node (node (lf 5436088337) (lf 8486313005409049673752) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 981890277923356730) (lf 62126769446929) (lf 62126769446929)) (node (lf 123710025113761) (lf 7453277321781414592534) (lf 123710025113761) (lf 123710025113761)) (lf 3375461)) (node (node (lf 85231410240267290920763402) (lf 9150395794262824747036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 126450683117640) (lf 12953526455) (lf 12953526455)) (node (lf 16175194343) (lf 8781650062872800903194) (lf 16175194343) (lf 16175194343)) (lf 1080947480969019403)) (node (node (lf 106113677893785) (lf 8043600165833586163756) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171361) (lf 7010483398720960593928) (lf 106115557171361) (lf 106115557171361)) (node (lf 17249018049) (lf 1044949473765752868) (lf 17249018049) (lf 17249018049)) (lf 1008905281906409524))) (node (node (node (lf 352267) (lf 1117015861950873696) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 1008905281033994292) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16510599318) (lf 6272640659568023879692) (lf 16510599318) (lf 16510599318)) (node (lf 3522869) (lf 127557308973136) (lf 3522869) (lf 3522869))) (node (node (lf 1269907) (lf 1035911484024504344) (lf 1269907) (lf 1269907)) (node (lf 132504104607889) (lf 1117012562409111610) (lf 132504104607889) (lf 132504104607889)) (node (lf 195719848542244) (lf 909809594007109654) (lf 195719848542244) (lf 195719848542244)) (lf 3539315)) (node (node (lf 10805813403) (lf 1080949679992553500) (lf 10805813403) (lf 10805813403)) (node (lf 1414164371814629402) (lf 119855223963738) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141303419314385) (lf 999900283084193824) (lf 141303419314385) (lf 141303419314385)) (lf 864776899690758172)) (node (node (lf 2885984291) (lf 981879282807144492) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 828753600028393480) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 3178761) (lf 7453340380972290916390) (lf 3178761) (lf 3178761)) (lf 1008906381149601846))) (node (node (node (lf 774704907479523466) (lf 126452293746699) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103915460010125) (lf 1116992771199549494) (lf 103915460010125) (lf 103915460010125)) (node (lf 122060489179290) (lf 909828289194442764) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408193) (lf 1044949475510583358) (lf 3408193) (lf 3408193))) (node (node (lf 10256524826167014998022) (lf 83571340017688) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 981890277923422272) (lf 1482805) (lf 1482805)) (node (lf 135805324288199) (lf 7453232287984164061210) (lf 135805324288199) (lf 135805324288199)) (lf 3473791)) (node (node (lf 6375596059) (lf 8265123215508996046876) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956079) (lf 5534653800828964536328) (lf 69823350956079) (lf 69823350956079)) (node (lf 2023543) (lf 1044949473497317408) (lf 2023543) (lf 2023543)) (lf 819749693805658123)) (node (node (lf 55528894275589) (lf 94566456524844) (lf 55528894275589) (lf 55528894275589)) (node (lf 1794251) (lf 891813890416492552) (lf 1794251) (lf 1794251)) (node (lf 3326223) (lf 792726998811541546) (lf 3326223) (lf 3326223)) (lf 123151745236999)))) (node (node (node (node (lf 1335431) (lf 1116998269764829248) (lf 1335431) (lf 1335431)) (node (lf 11879637129) (lf 1035926877187293236) (lf 11879637129) (lf 11879637129)) (node (lf 14966989007) (lf 8781559980984648679432) (lf 14966989007) (lf 14966989007)) (node (lf 3195173) (lf 7674737344151785357360) (lf 3195173) (lf 3195173))) (node (node (lf 1695903) (lf 8264916047727113371672) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 981884782781349942) (lf 16040468655) (lf 16040468655)) (node (lf 1843297) (lf 828750302432985110) (lf 1843297) (lf 1843297)) (lf 3260753)) (node (node (lf 101715631349911) (lf 8855211860285916020764) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 1116998269160849472) (lf 105015777091751) (lf 105015777091751)) (node (lf 15973564586) (lf 8191210137324945391642) (lf 15973564586) (lf 15973564586)) (lf 864774695634010123)) (node (node (lf 35736342700049) (lf 7084360466799689891884) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028256) (lf 5903651732698609958920) (lf 175926223028256) (lf 175926223028256)) (node (lf 140754200477880) (lf 936849888569327652) (lf 140754200477880) (lf 140754200477880)) (lf 819754091852234763))) (node (node (node (lf 1630343) (lf 1008926172627337306) (lf 1630343) (lf 1630343)) (node (lf 1044936279761125512) (lf 1116991671688036404) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 101553901350691461298454544) (lf 7453178237092054122508) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3457325) (lf 1071961177267748926) (lf 3457325) (lf 3457325))) (node (node (lf 11879456909) (lf 819738698957897752) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1116998268757737530) (lf 11879702701) (lf 11879702701)) (node (lf 123709957996704) (lf 101165136805910) (lf 123709957996704) (lf 123709957996704)) (lf 3539301)) (node (node (lf 120407194837147) (lf 819740898920677404) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297241) (lf 126452293746760) (lf 136901614297241) (lf 136901614297241)) (node (lf 16040911023) (lf 1044925284241145888) (lf 16040911023) (lf 16040911023)) (lf 83571944439832)) (node (node (lf 123708011454621) (lf 864785690750566444) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695649) (lf 720650713075810312) (lf 141300197695649) (lf 141300197695649)) (node (lf 1157561459784024256) (lf 7453250308979743342630) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 1080962874132037643))) (node (node (node (lf 1400971) (lf 123153758814219) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 98964503035956) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287234073) (lf 828755799320117260) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522871) (lf 127558248497246) (lf 3522871) (lf 3522871))) (node (node (lf 12013756563) (lf 864774696171208728) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1080987063388209210) (lf 3959857203) (lf 3959857203)) (node (lf 61029808365639) (lf 936831191771381782) (lf 61029808365639) (lf 61029808365639)) (lf 3424633)) (node (node (lf 10805813389) (lf 8043645193033766928412) (lf 10805813389) (lf 10805813389)) (node (lf 12953559221) (lf 1080983765792981082) (lf 12953559221) (lf 12953559221)) (node (lf 1153054011731804336) (lf 1044939577892519968) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 1008892084880637963)) (node (node (lf 12013838499) (lf 1080958476085690412) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 747672310840082440) (lf 44535120453641) (lf 44535120453641)) (node (lf 3293449) (lf 8191246172719034187814) (lf 3293449) (lf 3293449)) (lf 1035927978913873974))) (node (node (node (lf 385035) (lf 136348502573176) (lf 385035) (lf 385035)) (node (lf 846771849111306380) (lf 8265006136212335362102) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 794653) (lf 7453340366678639755276) (lf 794653) (lf 794653)) (node (lf 3547567) (lf 936857580050448454) (lf 3547567) (lf 3547567))) (node (node (lf 12282175639) (lf 9150566928849641881624) (lf 12282175639) (lf 12282175639)) (node (lf 20669964324) (lf 1080969471201968192) (lf 20669964324) (lf 20669964324)) (node (lf 135805726941383) (lf 7010528444612839030810) (lf 135805726941383) (lf 135805726941383)) (lf 105562176487435)) (node (node (lf 10805829787) (lf 9150566931048665137180) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705567) (lf 7305541231908302716936) (lf 69823216705567) (lf 69823216705567)) (node (lf 8523800679) (lf 1071984265401319456) (lf 8523800679) (lf 8523800679)) (lf 864785695783780396)) (node (node (lf 11611185315) (lf 1116987274044571692) (lf 11611185315) (lf 11611185315)) (node (lf 1663117) (lf 999900281473581064) (lf 1663117) (lf 1663117)) (node (lf 3293463) (lf 7453340383171314171946) (lf 3293463) (lf 3293463)) (lf 126450682773515))))) (node (node (node (node (node (lf 286725) (lf 9329164346) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 8264961099116549947444) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465223) (lf 855758701897170952) (lf 5436465223) (lf 5436465223)) (node (lf 3244315) (lf 1044946175633473578) (lf 3244315) (lf 3244315))) (node (node (lf 1187975) (lf 702645109585575960) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 1008906378532159542) (lf 4228259887) (lf 4228259887)) (node (lf 69825364451407) (lf 909804096448970764) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293511) (lf 1044957172628963398) (lf 3293511) (lf 3293511))) (node (node (lf 18143619768329) (lf 1116976278525476888) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622757) (lf 8486484164185122619456) (lf 12416622757) (lf 12416622757)) (node (lf 9076870067985174806694) (lf 828759098794573850) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060728843)) (node (node (lf 12819095707) (lf 9150593952646429409308) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372719) (lf 6051207670890045292552) (lf 106115691372719) (lf 106115691372719)) (node (lf 16712130743) (lf 7305676355290286866468) (lf 16712130743) (lf 16712130743)) (lf 1008900880973791243))) (node (node (node (lf 872488965) (lf 123154362794056) (lf 872488965) (lf 872488965)) (node (lf 15637815461) (lf 8043645206227906461748) (lf 15637815461) (lf 15637815461)) (node (lf 14966972615) (lf 1071931485487562760) (lf 14966972615) (lf 14966972615)) (node (lf 3260711) (lf 8191264192615101841456) (lf 3260711) (lf 3260711))) (node (node (lf 2214731789) (lf 6715425574329711493144) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 100064014663734) (lf 16040452263) (lf 16040452263)) (node (lf 53332690018337) (lf 7453223278585886048278) (lf 53332690018337) (lf 53332690018337)) (lf 3162463)) (node (node (lf 101715631349897) (lf 7084360458003596869660) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651925142) (lf 1117012562409111624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62129856897071) (lf 1044946174559731738) (lf 62129856897071) (lf 62129856897071)) (lf 1008889888475185176)) (node (node (lf 87046201075363972919820304) (lf 8486313016404165951532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389105) (lf 7305604282303086018568) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826438225983) (lf 7674737337554715590692) (lf 69826438225983) (lf 69826438225983)) (lf 864790088797028363))) (node (node (node (lf 9740205138888510980100) (lf 1117012563684425818) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 8855419039062914973748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174948497) (lf 7453205258689818394636) (lf 16174948497) (lf 16174948497)) (node (lf 3244337) (lf 127556637884486) (lf 3244337) (lf 3244337))) (node (node (lf 11879587985) (lf 9150404799263056248856) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 131948912115770) (lf 11879686289) (lf 11879686289)) (node (lf 6913040483) (lf 1044939577221431318) (lf 6913040483) (lf 6913040483)) (lf 3309935)) (node (node (lf 981871590588432522) (lf 819740902544556060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711688377) (lf 8486511200076538052698) (lf 16711688377) (lf 16711688377)) (node (lf 202317723713584) (lf 7453250305681208459296) (lf 202317723713584) (lf 202317723713584)) (lf 810733703893778460)) (node (node (lf 8264866511433774596240) (lf 1080958476085575724) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9445602264933327044768) (lf 7305649318299359805448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 3318163) (lf 891813892429758502) (lf 3318163) (lf 3318163)) (lf 98964502642695))) (node (node (node (lf 9887652990688889487364) (lf 136348502524004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351106279510409228) (lf 1116991672091082804) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376087635) (lf 1044928581433901068) (lf 6376087635) (lf 6376087635)) (node (lf 3522875) (lf 1044943977952362558) (lf 3522875) (lf 3522875))) (node (node (lf 12147990681) (lf 864774699795087384) (lf 12147990681) (lf 12147990681)) (node (lf 3959840787) (lf 136347495727162) (lf 3959840787) (lf 3959840787)) (node (lf 13208400242012121219110) (lf 7453205266386399789082) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3187075)) (node (node (lf 1302559) (lf 981870486714122268) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 123153758847072) (lf 12684992669) (lf 12684992669)) (node (lf 974899) (lf 7674755349754201849888) (lf 974899) (lf 974899)) (lf 1080949679992307723)) (node (node (lf 12013887651) (lf 8486484153190006341676) (lf 12013887651) (lf 12013887651)) (node (lf 12101460473106039095304) (lf 7453250292487068925960) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 3260685) (lf 1044946175365038118) (lf 3260685) (lf 3260685)) (lf 1116992772475125814)))) (node (node (node (node (lf 286731) (lf 1008911878707740736) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 9150404814656219037748) (lf 12282290339) (lf 12282290339)) (node (lf 6375989323) (lf 7674737322161552801800) (lf 6375989323) (lf 6375989323)) (node (lf 3440925) (lf 855785096081817648) (lf 3440925) (lf 3440925))) (node (node (lf 1302667) (lf 702645113209454616) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 1116992771199664182) (lf 7449468971) (lf 7449468971)) (node (lf 123710025195727) (lf 127552744783884) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490121) (lf 127556905533514) (lf 3490121) (lf 3490121))) (node (node (lf 1261056276323049494) (lf 6641602571436743295004) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 30239992635415) (lf 1008911876358930496) (lf 30239992635415) (lf 30239992635415)) (node (lf 16712081641) (lf 855785094605422618) (lf 16712081641) (lf 16712081641)) (lf 810731504870522904)) (node (node (lf 14966841503) (lf 85770363502620) (lf 14966841503) (lf 14966841503)) (node (lf 105565935550622) (lf 7010438362724686807048) (lf 105565935550622) (lf 105565935550622)) (node (lf 2039929) (lf 828759099465662500) (lf 2039929) (lf 2039929)) (lf 1035922479140667403))) (node (node (node (lf 73735) (lf 126452897726536) (lf 73735) (lf 73735)) (node (lf 12416589961) (lf 9150449850652492824628) (lf 12416589961) (lf 12416589961)) (node (lf 53331750412361) (lf 675616915825278988) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195179) (lf 127555160703024) (lf 3195179) (lf 3195179))) (node (node (lf 3288473609) (lf 8043591147639215128600) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 1080963974583681078) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287299617) (lf 7453232285785140805654) (lf 53332287299617) (lf 53332287299617)) (lf 3342687)) (node (node (lf 32437539397651) (lf 810733701544968220) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115288719541) (lf 1080987063388209224) (lf 106115288719541) (lf 106115288719541)) (node (lf 69826438291503) (lf 999883785980543002) (lf 69826438291503) (lf 69826438291503)) (lf 1035911486239457304)) (node (node (lf 123705863954589) (lf 819749694074175532) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 1044919785072312328) (lf 141300197744817) (lf 141300197744817)) (node (lf 1720444884026638398) (lf 8191264186018032074788) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1008905279020367879))) (node (node (node (lf 1138699) (lf 1035951068658057312) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 8486511179185817124916) (lf 11745468587) (lf 11745468587)) (node (lf 16577716375) (lf 7453223273088327909388) (lf 16577716375) (lf 16577716375)) (node (lf 3424565) (lf 127556906319946) (lf 3424565) (lf 3424565))) (node (node (lf 1812127763) (lf 981868287690752024) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 119853479051322) (lf 12953460881) (lf 12953460881)) (node (lf 1859747) (lf 8191246163922941165590) (lf 1859747) (lf 1859747)) (lf 3482023)) (node (node (lf 1946378253) (lf 1008892084880883740) (lf 1946378253) (lf 1946378253)) (node (lf 34638576050203) (lf 1035947767908565082) (lf 34638576050203) (lf 34638576050203)) (node (lf 132507192074417) (lf 855785095008075808) (lf 132507192074417) (lf 132507192074417)) (lf 85765799510027)) (node (node (lf 8265006124671490523280) (lf 8043645201829859950636) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 56630151028807) (lf 1044925282630533128) (lf 56630151028807) (lf 56630151028807)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795)) (lf 864791188308672523))) (node (node (node (lf 10537279629) (lf 1080990361923141643) (lf 10537279629) (lf 10537279629)) (node (lf 95119232770189) (lf 1008906378532044854) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610245001371) (lf 792710506137124876) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309887) (lf 1044946176975650878) (lf 3309887) (lf 3309887))) (node (node (lf 98966516727954) (lf 1035911484024619032) (lf 98966516727954) (lf 98966516727954)) (node (lf 12282388643) (lf 126452293746746) (lf 12282388643) (lf 12282388643)) (node (lf 135805726957799) (lf 7453223280784909303834) (lf 135805726957799) (lf 135805726957799)) (lf 3383707)) (node (node (lf 6375612447) (lf 1080949679992668188) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956091) (lf 1117019159478976612) (lf 69823350956091) (lf 69823350956091)) (node (lf 2023603) (lf 8781559994178788212768) (lf 2023603) (lf 2023603)) (lf 85770362912779)) (node (node (lf 55528894275619) (lf 8486511174787770613804) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175256455500754599946) (lf 792708307113869320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3244303) (lf 1071947978161979430) (lf 3244303) (lf 3244303)) (lf 4832313351)))) (node (node (node (node (lf 548899) (lf 1035933476472012864) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 981883680853540916) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 909801897425715208) (lf 7449862223) (lf 7449862223)) (node (lf 3244321) (lf 7453340386469849055280) (lf 3244321) (lf 3244321))) (node (node (lf 1433735) (lf 7084324427007554584600) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 8486484158687564480566) (lf 11879702699) (lf 11879702699)) (node (lf 14967070927) (lf 7453178242589612261398) (lf 14967070927) (lf 14967070927)) (node (lf 3178833) (lf 1071971067906162768) (lf 3178833) (lf 3178833))) (node (node (lf 10268893321) (lf 8043555121041219354652) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578646) (lf 105561572802624) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15235375275) (lf 1071957876719599642) (lf 15235375275) (lf 15235375275)) (lf 83566776221707)) (node (node (lf 35736342732825) (lf 1116978477951549468) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 675614716802023432) (lf 1581121) (lf 1581121)) (node (lf 25233924184) (lf 1044931881579446308) (lf 25233924184) (lf 25233924184)) (lf 1116987273641295883))) (node (node (node (lf 1122439) (lf 136348770959432) (lf 1122439) (lf 1122439)) (node (lf 828759099600830600) (lf 98962757976116) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 53331750363153) (lf 828747003226963980) (lf 53331750363153) (lf 53331750363153)) (node (lf 3375405) (lf 936853188446388286) (lf 3375405) (lf 3375405))) (node (node (lf 5436219409) (lf 8855247886883911794712) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 1008911876090232890) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 141302345490593) (lf 792716003695263766) (lf 141302345490593) (lf 141302345490593)) (lf 3391845)) (node (node (lf 85232590831888008332066826) (lf 810733703289798684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 131948912345160) (lf 136902151184567) (lf 136902151184567)) (node (lf 16175194319) (lf 7453223284083444187168) (lf 16175194319) (lf 16175194319)) (lf 1116976278524854279)) (node (node (lf 123705863938201) (lf 8486322023603420708908) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557105825) (lf 7305631303900850290696) (lf 106115557105825) (lf 106115557105825)) (node (lf 17248952545) (lf 999889283538681892) (lf 17248952545) (lf 17248952545)) (lf 98962757812235))) (node (node (node (lf 614411) (lf 1117015860944044043) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1035926877187637300) (lf 1417261) (lf 1417261)) (node (lf 16510402710) (lf 828753600296828940) (lf 16510402710) (lf 16510402710)) (node (lf 3359031) (lf 122058139484248) (lf 3359031) (lf 3359031))) (node (node (lf 1466515) (lf 1080947480969297944) (lf 1466515) (lf 1466515)) (node (lf 8855301943827497320592) (lf 119855223881786) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 195719848542244) (lf 8191264178321450680342) (lf 195719848542244) (lf 195719848542244)) (lf 3252619)) (node (node (lf 10537361549) (lf 1116978477548388380) (lf 10537361549) (lf 10537361549)) (node (lf 1414164371814563866) (lf 9150621008329054142554) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 132506789224625) (lf 127555698163744) (lf 132506789224625) (lf 132506789224625)) (lf 981870486713761803)) (node (node (lf 2886000675) (lf 1008900880974020652) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 7305658325498614562824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 3211529) (lf 7674701309857208188966) (lf 3211529) (lf 3211529)) (lf 1008906378532012043))) (node (node (node (lf 253969) (lf 1117024658043895920) (lf 253969) (lf 253969)) (node (lf 846773498580123812) (lf 100064014319670) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698496154) (lf 936849886958714892) (lf 14698496154) (lf 14698496154)) (node (lf 3440961) (lf 999903577189843006) (lf 3440961) (lf 3440961))) (node (node (lf 10256632915856673923078) (lf 8265123213309972791320) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 169328347856932) (lf 1008911876090298432) (lf 169328347856932) (lf 169328347856932)) (node (lf 128108608413863) (lf 7674593216869081333786) (lf 128108608413863) (lf 128108608413863)) (lf 3539327)) (node (node (lf 4228112407) (lf 981870487385358364) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956063) (lf 5903588682303826657288) (lf 69823350956063) (lf 69823350956063)) (node (lf 8523817079) (lf 999887084515426336) (lf 8523817079) (lf 8523817079)) (lf 94561892663303)) (node (node (lf 10773132750418740527108) (lf 9150620983040286703660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698537163) (lf 909828288926007304) (lf 14698537163) (lf 14698537163)) (node (lf 3162391) (lf 1044931881982099498) (lf 3162391) (lf 3162391)) (lf 123151745237003)))) (node (node (node (node (lf 1204363) (lf 105562176995392) (lf 1204363) (lf 1204363)) (node (lf 15637880999) (lf 1080962874132086836) (lf 15637880999) (lf 15637880999)) (node (lf 16040730831) (lf 936823495189987336) (lf 16040730831) (lf 16040730831)) (node (lf 3227941) (lf 891809489148756016) (lf 3227941) (lf 3227941))) (node (node (lf 1695919) (lf 8486276976612030644248) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1008906378800791606) (lf 11745452199) (lf 11745452199)) (node (lf 6510338137) (lf 7010483406417541988374) (lf 6510338137) (lf 6510338137)) (lf 3342673)) (node (node (lf 101715094462601) (lf 9150359765465805717532) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 1008926169741606984) (lf 105015777091735) (lf 105015777091735)) (node (lf 15168258218) (lf 891797394520850458) (lf 15168258218) (lf 15168258218)) (lf 83567715745799)) (node (node (lf 53330676293657) (lf 810742495758942252) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926222913568) (lf 6051225685288554807304) (lf 175926222913568) (lf 175926222913568)) (node (lf 136905708339384) (lf 101166076330020) (lf 136905708339384) (lf 136905708339384)) (lf 819754097556504628))) (node (node (node (lf 1122313) (lf 119856096378970) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230536) (lf 98964502806580) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15101206735) (lf 7674539165976971395084) (lf 15101206735) (lf 15101206735)) (node (lf 3506477) (lf 909835988728627270) (lf 3506477) (lf 3506477))) (node (node (lf 14026940557) (lf 7084369463003828371480) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 119852807815226) (lf 12953460911) (lf 12953460911)) (node (lf 140752589668512) (lf 999900282413105174) (lf 140752589668512) (lf 140752589668512)) (lf 3359079)) (node (node (lf 120407060603027) (lf 8043600157037493141532) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 1117024657037197384) (lf 12953526453) (lf 12953526453)) (node (lf 1080995317645164718) (lf 828753601639006240) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 83571339624459)) (node (node (lf 123705863905425) (lf 94562832302124) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197630113) (lf 1044923083607244808) (lf 141300197630113) (lf 141300197630113)) (node (lf 3187075) (lf 828759099599880230) (lf 3187075) (lf 3187075)) (lf 1080962875944468532))) (node (node (node (lf 1663115) (lf 126450683117579) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 8855473082258443518004) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769369) (lf 7010528436916257636364) (lf 66526963769369) (lf 66526963769369)) (node (lf 3359035) (lf 7453376422963449479230) (lf 3359035) (lf 3359035))) (node (node (lf 1253523) (lf 8043645190834743672856) (lf 1253523) (lf 1253523)) (node (lf 3557187619) (lf 1117015860944044090) (lf 3557187619) (lf 3557187619)) (node (lf 65428391780423) (lf 999881586957287446) (lf 65428391780423) (lf 65428391780423)) (lf 3449251)) (node (node (lf 12684894365) (lf 8265006121918684200988) (lf 12684894365) (lf 12684894365)) (node (lf 12953559213) (lf 1117012562812010586) (lf 12953559213) (lf 12953559213)) (node (lf 1085498367650955440) (lf 7453376406470775062560) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1008892087766876188)) (node (node (lf 15235063971) (lf 1116987273641525292) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 1044926382142177288) (lf 48933166964745) (lf 48933166964745)) (node (lf 3326217) (lf 1044943976341749798) (lf 3326217) (lf 3326217)) (lf 1035927976698888203))) (node (node (node (lf 385055) (lf 6346382606463792283672) (lf 385055) (lf 385055)) (node (lf 846773498580074636) (lf 864791190724673590) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1826911) (lf 855760900920426508) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 1044949476047454278) (lf 3162439) (lf 3162439))) (node (node (lf 12282159251) (lf 981868290106933272) (lf 12282159251) (lf 12282159251)) (node (lf 12416622771) (lf 1116998268757803072) (lf 12416622771) (lf 12416622771)) (node (lf 135805189808295) (lf 7453250302382673575962) (lf 135805189808295) (lf 135805189808295)) (lf 123154362793995)) (node (node (lf 10805829783) (lf 981870489130188828) (lf 10805829783) (lf 10805829783)) (node (lf 69823216672815) (lf 7453115184498247565320) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523800631) (lf 828753601907441700) (lf 8523800631) (lf 8523800631)) (lf 94562832187399)) (node (node (lf 12148056227) (lf 819754092120686644) (lf 12148056227) (lf 12148056227)) (node (lf 1712269) (lf 127555697967112) (lf 1712269) (lf 1712269)) (node (lf 3326231) (lf 7453376411968333201450) (lf 3326231) (lf 3326231)) (lf 131948912001035))))))
set_option maxRecDepth 524288 in
private def p28833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412605b84090105411e2f88082a08b052409a4f7b8056029c7bd4ff580663fd2821c0cb2083107405046898d12019a81fc93906e6252281ec2bf014140ee16080a0a07319fc2ea45c9805e015c2e49014a06f1b4433e867b073d40d60a481c4a0670ce419250318baa012a817c05900be1002816c007008540ae1458f428d031a04349c6e90d2540a634b8438a04f012c812cfa9035140860b980532041408e1888f50a043033c1888f7ca03f09340098134a03b096c80c501b861a0e5280cc02700cd405e7d38630a02b101401783cb07ba0f4a809c0830bd61b9c2ea8046a02300bc08380f4a01f04d423d813a9fcf12a47f3500d9f4e1a6a805c5eb010540267a38208a00300bc8005007869e0e02802c0ad200700bc02550018052010a7ffc107015a0a147a84f3d805e3cf27fec39905753fee254843c9ea300bc7c586ad0c52081c00980071ea13e2e01785dd0bfa3e2a7fcc36f14d93fde0a481a48cdb1b143364f5981063d640d44ff5819e05c402a834f062204d40798ff39efe181a7f8c6ad0c693fbe18f8f169fdb076c13d4feb81a63ed2344c68901053fa62f680829d97020c76584389fcf020c21e8ecb9d9617aa7f2cfcb073d3f8e7d481a29fc33e9c2f240f3819e03ca123c34f048d3f7e14d83909fbb0dbc1cd4fdb810612040d34fd98de2198637586609faf3dfc30b4fd58d8a18ca7e9c0631fa318d435685e89f9f016405e827100e93f360e084c29f971b7433b45c78b8e1a7a78bc3a70719197e78b865e8dbb1b7c36e45f38be6020a775c2dd05f118b63168eeb056d3e560eb8f951e853c761cd8f1d0cbd3f2679382f69f8f110c2b04fc585ba0bda7e1c18707293f06171837906a93de605d8f788ddb1bbc3768f2e9f7f0b741aa865f0dde1b642c94fbd883e02827ddc42b09353ee605c86209f6f022404780749f6b00e40c5831f0205049e09383a9018207127d1c2dd1f453ece01985f10c4e020c296820c9f6309247b2c0831eca18ba7d7c6e70c593eb608380429f571b5c3124fa98c2e3e9e36b85d89f4b12740d34f7d8062020c7be80f89f470bdc78783549f431bbc32f4f9f80a2097c0334f9d9e4e164a7c1c62f1f060ae27cdc2dd1e533ca42c945e38dd2178a79fcf3f0571174e2e986ed0b593e6675386b49f2f015401981d71f1a3e5612486231f271ba43174f91837a0f227c7c0331f193dee0b4814b1317020c03286898bd61b9c2f0462180b201d22fac91b126207c44c545c98d12171e04185c90be916fe31086290b7e171c2ea86871ef517be2f780829ef73dec02346838dae1a0a7c6c1d704113e2e021800501e53e260318f87856e3e162f18f838dd219127c0cf7d01053dfe36b85f89efb17e436b85ee8c93171c3244f7b80120f4a7bcc05902ba01d27bbc6e70bed3d5e0188f569eeb00c401480ad020e3cf602180831e7a17527b9c6c50c113dc61cb8f6f861a0e327a6cf4d0c413db60b880f29ed70a941944f698dce18827b3c6e90c0919fe373867e9ecb1ba42f64f6383023d8614d83ad07213d7e30981a49ebb068c7adc0831eb33cf4309414580b605127abc0cf1eab020c2f785c58b8a17e407a4f5381a6040a2fdc5fb0d8a189a7a8c0f300863d3e2fb8f4d8dce17527a5c5c70c513d260de84c09e8f18a404185c70be53d1618f83a90719051e02d81469e87075c103414781b2051a7a0c2b71e7f020c3218f3d8dce17aa79dc08901160e5279cc33b0b351b3637a85470b9b17343664f378aee3c942d54eab80b6051a32ec5771d550e3e2bb8592871b0e3c04d838c8ba3174432e4f0f9e1e197a0f1c1e303ca15ca77ec3611df93cd678d8f259e4a1bb2799c0fd06513cc62bc85909e5f15dc2d64f099e12197a796c2dd1e571654794c2f91e4f1b6c326c6eb0c99172e36e85cb0cee0e6a792c5d30db21652791c3650b490cde2c385b5066e1672783c5b11e0d3c862bb85949e3f077c0124f1d8ba619ca78dc57f0b593c660cf839c9e2f174c339839c9e2b0e7418b8f138ce6195e37786568c9f193c1ce85cb0ced3c463768f0f8dde192a786c2db05f13c2e2da83470b39180622385608b9f173c3004f098dde1b62783c5090b313c160de84c29e07172c32d83169e03183c77fc6df0c9d0b0e16a82c301413bf60dc806f02c93bee15082549df316cc2cc4ef78b52151437686ef0d913bd62bf837306293bce0ed826d04a90c0e18180d701dd3bc619f835d06153bbe08a80d301dd3bb62d985a09dd71b9c3214ee986be1692773c3db18250f6601e858907b13b9601b80c102420132771c6c50bf5108601e84211dc30f6427ac4ed09ea15ca76fc093013200920efc1dd03be15ca76ec58908a63b6e01e842107b13b66060817f0236071276bc42b01413b562b684549da716d42d046a78b06167a0e7c6e70d4d07260e7808903913b4625a8ecf883a1122766c3b7018e0b5a765c6e70d2d3b2614e853e9d8f12e42d24ec589661692761c183038a071c760c5bb0b493afe22a84530b123af620d8ebb807a0f6275cc183096a107424d4eb7806e03140264eb58af6117c2ca4eb386ce1692758c3610b4907860f082549d5f164c2698ead8db61ade37586b69d57164c2d58ea98db23a9e37786ec9d4b16cc19e859c9d4715ec2ca4ea18566152274fc2e306da0d4a74ec1e1053e0862130c2b304c1) (ReplayFast.packedGroup 6 0x423e20483ff1a4141160778fb7060e0c1413b460583ae00cc02a8287007205cc1a7824d0c6218bc31a86d70dd21ab431285ed0c8a19a430580d30206063430280af01063e3426d9045073235ac82484131ace3af46af504589b6027404d8173050e0e0c15b82bb0a5a095c2a08fb70a7e05247488487027118160c68173050e306482483ff1829121602a828700722f6467a8d41015e05cc1a7839901a6040c044818d1bca121437486050c5e093466480132089121601785ed0c2a19a40418383090a06a4846c10d1bc5422e1049089822a41f2843ccef0456349a83cc3bd0b4901d605d805900ea071483c908586be09da841c0bb00b241540a480752103071c2fb81c4a0ff04746e4507d82fe3d4e01c8f52a0f302ec02c8075038e071413a8ec09fb73f6c83c507b807205fc08d8102a0f33844818c2351c513f6e10490311fb63e5283bc2291b1141d62538e02a0e70d8c13b50638b6640b62c285989fb70a1c02a81d7205a3f6c8318c3d19ce096c832c2490c5e1ba43229064a0c7075c143906318ea3544838c0a904b6052c8365069a0d2096c63a506383ae418c12d825920df08a46275063823e0a1c02a834f049a18bc37486450c621b5c30f9065188e02a4831906d80aa0d3c12686350d5a17a482a800500c541961439064a0c7052462380d301de0bd41838d37005607da7edcfdb1a22075c02a8287045233bc12c906304913f6e0eb805500660a1c0b9834f049a18bc31a86e90d5a17b430a860b20da415409c80cd1fb60a1c01c8d51022e02cc1cc81a70206020c0c684811c993f6e31786e90c2a17b402a8033050e00e408f906302060964114818d1a6e36bc05983991fb541b605c81490c42095c83190698c5e1ba432282871aa241960598399056d418e31786e90c8a08d483180b31ad9418e14382b7073235b281ac2490c5e18d437486ad0c8a17a415b8063072e40d2830c25b04b2313a82fc2351a4d415602a8173069e417c09a50319b7a33d48168d41073202cc1a782872062372280fc0550c32185436286e90c66181480f503180aa08a46c081d504b218b4126502d807205fc08d8f529fa73f4c12545f78b763ba2104c2090bee39ba807cda1045238d2737ce35046a39ba2fbc5f71a1237046f98cb5200f014c0b9834f019e00cc14881d706224192337cd89045237ea314c0a90066074c12f802b040e19bc3144fad850e36f467a8caf18b201540b9834f019e096c12586350d5a182c09a814b1dca35022fbc5c50bee3e566fd8f43846a381a2fbc2870bee325c18881d700aa00cc7a186250dae18c412482590bf333bc1148d108bef075c02a8287069e093431886d70c4a00cc1438f4320a60c4411a8cd881e705cc019831101e517166e482351bcd08267ca82091baa385c68c8dfd1806330c7d285f9019e05c405781d700a60a140198fad0b8a17dc6ac4fad806605240ae8d5900963e2e0b880af0bb21b5c30b84790349012e057804b07fe39a41f08e6a8bf3033c0b880af03ae014c14280331f16356408385f9029217de2fb8f970492136c318862f0dae1ba42ec85ed0c8a012c04182b9079e418a2fbc107015e00cc02c825700ea02fc73480f51cd617dc1f086e7206117e6067817100a604dc30386d70bf240427c5cf8b1f4b042c7354f8b819e05c40eb8053050a00cc2e2d05d0b8a0922304c05320c108267ca82091b8236f45ec8cf5195e01541a78173019e18248074cc980aa0164125825700e917162e286308c1302bc017834f00aa0a1c30386090dae1b142ec8633049a092c00382571ef23eb46a0466ba0ce05cc057802f069e0a1c07985f70dce175401780551f161ab431a902d049917f67be80f9090e17f4335838484133e5402c80330522401c8298311192e32d45c98cb300a605cc057834f03ae0934318862f0c6a1b5c37486ad0bb2187c31285ed0c2a1914334860b0412020c26d840320aa11946648cd720d2328c1cc8ffd07060adc2a0852904ae336c29f808b013601d424d81491f4941a605d818320d20e5c835c15d02460712834c0af05220adc82ec2571ef1332605780832092104c6698ebd199141560578053027604e406680050292010c08280ef05ea0c1c653825903ed401e148803320ba2ea46848cff192e01540eb81771ffe3d0c67386250dae18c47bc825704913e568038f9520aa37046de8bd919ea31641438055069e02bc12d824b0c6a1ab42f49018a0ab0c4482a8c969f2b401c7ca900700a605cc82e8dc11b7a2f646578c59050e0d3c017825b049618c436b85f901e6419e0858de2a0bb05cc0298033052241746f98cb5069e075c0679065849a18c436b85f901f14176148803300a641741a781d7049a18c436b86251e854176148817320ba32ca803cdd51c2e34646fe8c0318fa0a1402981d7015e009c12d90070491418e2188e5f9cbe3af47344f9599ea342461e8cff00660a44028825b1f29418609d905f9faa093282ecbe7015e416e7a890598216380a82bc47709353f567ea8608a0ab014c1488311196a2e4c6598c2d015e0d3c0eb802704b60934803c6350cdf1ab42f480668cd71ab433743c7852200cc0b990071e86189436b866a87830f1c2d183c0a0a737241888cba8c071b9c301505180a202a412f802b00c5413e0bf80a09ecb3d94126504d80660822825c11b0099)) (q (ReplayFast.packedGroup 6 0xcae12581d7050a012c041830d065630f412d8381849218c47d58e9c8657075c142832b049a09241a7825b18f9012e1258083061a012c3354303820e397a025c3810496020c186804b19fe37f45f38173078e351c3638cb31c0a189418686c7196637f41cc82850bb2081c00381d306063bca2ecc30d0d8e32cc6fe8399015e189c7a586190bba068c800830382920c0c6c443c7815e0a141e38645050a02bc1e3817f00eb057403a43c79bfa05cc186905b1965012e125838101060c3466483c71806356474e8f4b0bba17640254669849a3e4c33443c783ae0a141868e9d0c46189c7c98619049a09241a782591752339c67780af07321b1c0b68c97078e0c0c0a490908607034c18180ef060e39be2c6832499930c340eb82851d3a188c7c9905d04910e061258083061a0e04335ce171a1237cc146834f03ae17e6126832b8c623eac1034323864615bc19543819f2a092c1428083061a075c74e86231f26093412482591cde0d3c2fc424b81060c3467a8dd51b7a37041a7828d0702316412d80a9049618cc7f8866d0bd23b441cb83991a82372433586c517b119ae62c80a91b7a096c67a8fad04523b646c0814903aa3bea1c0ccf51baa05cc6de828d069e3704041830d00b217145ec866b195e00e46648d4107320e043348f9301a609340e88024999333d43358caf20fe33d43358caf02fe05cc1a7815d01760a340e28cc9072e18cc3368380809700bc02545fd82f617f2783c1751ead380e0178e02890b0a0c2424efb851a41b2773c0511f111a2602886889dc300cc8044edd8af63efa377c2931f651bae01e8ee08b9310342e445bf806a16fa374c16b1ee91b9e76e84548dbf0a3482a424780aa091a36bc03920951b562048ffa8da70a4481046cf82d64042363c16b1ffd1b1602890188d870a2c7cb46c187c23b9a023c02f008d010e0178042809300bc0244045805e011209ac0530269081e019820680cf0144033406b80a201aa124c055049104de02981368277014c09d43d3806a0f4a031c05100c50fae02b83ea87a300d41e843d7806a0f5a1eac03507a904e60298138841b00cc106420b8066082a07cc03101f103d601880f481ef00c407b43ed80ae0fb2032c05100c901a60288068849b015412643ef80ae0fba125c05504951ae636f86c08cb71b7c32d46b38dbe1ae231cc6eb0c711836375860c80331b5c00c46a38dae1a8a30fc6d70c3d1a46373900a8cfb1b9c348467b8cfa19ea333c67d0ccd195633e86548c8319f432046b18d661ac2347c6b30d1d184635986108d7f1b3c361468d8d9e1a3235dc6cf0d75170e37785c28d5f1bbc35f46718ce21aba34fc6710d3d1ab635686c68d571b1435546a58d8a1a9230cc6c50c31170637485c08c3b1ba430e456b8daa15aa2e1c6d30ad500662e180188b83170400c4ef3815a00bc7f14ed1869e05cc14683809d3b00cc8154e5f819e00c47b64e27860e048c07741278302049a31ac5850b3918be02e8efa8c5b017477945ed81923b4210cc03b0431095602e825483c301740f041038072040a026c0370099050e02d81428283016c0a0431382323faa104c5831e0d047e01d8e9c810708241898dd51c2e34646fe828500a6075c8448d590166020c63e825b0296092431a86ad0bd2018c013802b201e300a041ce172112356468c81691bfa014c08f8c030106046471a44858c5a0922041c0d3016600cc01c8103031a39b404182571f6e052424285d9821a39aa242c0b30096176436b8617034a129c735408383ae0a1401982491f2e18bc26d86e90bda020c82484131cbd047e242811f1c69121601c80b900990c4e10480391fb612141898d0917d637046f98c6d00a605cc0178291069e075c052824d0c5e18d437486ad0bda1854305808301a638447e98d4b029604e408c8103031a3e347134ffd821a06927e9c03902fe04740814313850e42241898cf5187a33fc673805104b6075c832431382e63f4c019831317ce31846a380af004e0e640a586251fc73f8c02143138066014c143834f03ae0c4c069824d0c6218d436b86ad0bb217a481380af20d2407482a800500863ff4838501d815e014c0a49045203a41c6623810d190d411601990010086009c0778307189d409e1438bb920e22dfa7fec25b20d93f4e02982871b7a2f646a08c59069e02bc0a5802704b63f4a242cfdb041212146848beb1b8237cc0298173069e00bc14881d7049a18bc31a86e90d5a17b430a860b1c2217c46a580ad0106046406980ad00a600e4081818d208a389c0a481391f1b12040d2810d1c4917c601c817f023a040c0669082890b3f6c104848519fe36f45f3805302e600cc7c68d470be2381608c8dfa9c0712bc1f090268be3034c01c81030be218960868e028be306347028399015e17c483a81a88be30a1c30c86c50be241243124f8da0fa191608e8dfa8c7b08ac703462587fe3802302c2650ca217ae367863c890b3f6c104908b090a17ac18983c782323442189c1d70066041402a828702e60d3c12686310c5e1b5c37486250bda185432286690232392c6a88bf7015a0e640d48ffd078e3e3404183830866129c18985251ded17ae08c8dc8890b00e424280330c0a2ea467380d3020634440c68d2501a60e640b680af00aa0a1c8228149211e020c2f586e70c2642460d1810d1a45) (ReplayFast.packedGroup 6 0x40c40eb80331ee2012c82e80b320ca2ea46908313192e348c0b583e1095e3e5480182570bb6188430c8ff6a0cb09d482e90310096053c082831320e2095c310814920d208ac66c80b31d1a419483ac3e11d1d41a62e180b3194e41a46d5507182d202cc0eb8033050609247ca863119a63dfc06786cea0bb01d40918ce684eb3dc4025905d04ea41b65d48313192e041c2e1908684eb4174818804b029e05a405981d7006609d4189906d020e334c838822b194d41c6141805504b200a41248f830c623e4c7d38fe90862011a836c1d7006608ac2e18169016636ac6538f9504ae18840a490699f16400c1f08dac9f2b0a0c02a82491f0618c47c98fa71fd210c4801427585060c4c66c81070d8e170c1868db11f2a09d2832cf8b2005417602580751c0a339a7ebc4a7034a3f5c07a5031886633d27b8d0311ee23d0a82dc6911ebd3dc682f803f029f01d4219804b029e022c04480b906262e4c1ca8381205512167629056829f012c03a83131ee22e4c0a783818212305a13ac1d70c4209d412b830d0701053e02584331ee240ac7ca804b086601d47b881d7205602cc02a862104ae053c2424f9582c63e527b8c1251fd5068e7b881a2a0ab120407a8ff3026d41260b486330c323dba815c30d063e17145c94f898a3e133c1014f6f8346053e1cb838c80eb10cc0eb8283029e02bc03a8f6f2092311a7b7c075029e10cc0258f6f0116032405781d705063e248158c752093096c1248ff10bd21b12815c181015e0a0c1d48313208a1784815825b0d893e2605781d7050641247c4504b8086009c63a5049830202bc14183a9208a17540219003004e32141f08c86a08b075c7b49035840e4086186838a9edf01d40a780af0866075c141804b1ede04140918f8998ea096c0138f889edf06040eb90211ede31d4189902b985a409e0858c869edf075c0c0902118ea0ea41898c2d1ede1712810c0af0506015412d8027206901d603a8d5100ea012c0a790210626328c0858d68a04301d40a7804b1aa202bc6b48313194640841ff8d66a043033c0b883e1203b400c80cc5d51eee03d27edc1351faa093213ac3071f2e09d47cacf950b4901d60a780af0866075c02a804b030202ec03a81051ef2057412b81c5072e12127dfc1df040537fe7d38046885310a475d4075830202bc0eb828300ea3f6c6ff81231ef2057412b8fbf04920e5c3188fa72006405e05d8e4b20220f847244fdb8b86048c6cd4075830201d22e1c0af050609647c6424b8b86192a0a7c4330506012c125814f188e2ee412d80a91fb5053e0a780a916fe31d47f1c2351911053e0eb8033050601540a78b7f04b61b0c1248f8309b618c47c985411f56081c1869089172605c47f484030a4a30742fdc2a90a7d053e7f185fb0506418463a814f1b353f8e114812702923f4e11a8ffe84973f4c02581810496041403a4cc9820a0132125c43300963324054824b188e2dfc7f1822918e93f8e05481d70506418412486311f56081c1868c7507523f8a125cfd300963b9412550119d8e072a125c18104962fda664c433050633248088c471772096c7edc14f1fb540460eb82831dca2dfc12d82490c623dfc7d58207061a42245c9900b82e2402606780f49fff41841418db11eea32227f1c18113161472664c43300963f8c5dc8fdb03ae0a0c12c8ee704920e5c66486309ff704946a84feb817201327f1c1d700aa060405d8f7902ba095c2428397038a04840918bf69fa73f4c5dc4f8385063e0c1244fdb9a6e08a46a84fd39aa208d46b64fd185520e426ffc0bb04ea05843104cc99f563dbc10345fb845a393a2e2ce9d0bf6397a219cdff1a8202cc02585c517b210cc62c825b0296009c03185e51b923e9c0218107062632ba219ccc91b910aee0d4843305753efe1418055056e121432380071f673e9c0214cc981660c4c6578de3020e3ecc2ea900307c233227d9c0cf1f5b3ddc3674f8b819e041c0b485d50c063e2c09b4f9781de008c1014f9587560e327c6c1d500523e26124901700853dd601581d51edb018c7e882489dcf015412c81d5090937fe0258ee71b9231647b68d81015206041d48313024608a46578bd9004e3dd4045838b061a419c6ff4f75804e02a412d81c50292018c2f28fa720ce010a7b6c0a904b60a0c0a7c02b03aa09247f885e9029d3d3e33d839c9dcf012c7028dc89c4f05d43484e058302092a6ffc0431e9e397a664c3ff1bc1262e15483928497048c03a40838cae192a025c0830496012c6848df31c2e075c14683c7869e0cae18685f88097012c12583c7065637f46fd8c611a8e0e6467f814b02e6262c5f380270c4a3bca4c5cc611a8e0e6467f814b20ee191614285d9815200ac12f8ee6878f020c125832b19fe012c63085d91bfa0c343228be71bf6009c054898b0c46178c6648d89078e0192664c0270152188c2f1825f029f053c031498b804e02a40b98053050a00cc1868207041607440e98d89078e0c1c4c58cc904ae080a664c4db004e02a403185e50bd23e9c324804705720f3c2188dff1d7a3802337c5d70cd7178c03243c782920f1a322c66f01520a1401581d304be081c3118f690bc6190c03182b702920e5c76c45d99bfa0c8c659830d00a605cc2ec8be701520a1482d4629840e189e3138ee301f1176614282290c5236221e3c0d31c4d))) (q (q (ReplayFast.packedGroup 6 0x46e01b805500b23ee4050825708063ec2009ccc90516075c025811b018602f40638ba918062ee45bf8e29069e052c0098fda8237012c08d81f783ee2ea2292c3b91a2107de1178d10823733240eb804b023614940fb8df318061b7c009c013000a17840324df38516049c112822f1b3530361128ca683ef0a2c0eb814902962ee46ac834f049a18c47bf861f01e6328c0698117044a03bc69b82f5005609740fb45258516075c746852518060d3c7fa824d172618c46f990888a4b0a2c093900f0516075c1a786df049a03343188fab181a149483d4e8d8516075c0a48e8d18060d3c12686310c663dfc33680f31a122e4c0bf8ee7822a0712746cee70516075c1a7824d0c6218cc7d5866d181a342476c4c0d845e12068298e9c8237332414581d700aa00cc0258e8d023638a47d48c0316fe2ee41a78ff500b2407c1268b93034a18cc7c980391ee63fa409c8403090230640c6844d0142303414e841518393ea676b804a9f2b08bc65d411b9d1a332414581d70096046c6018b7f069e3fd41268b930c6605fc08a866d02ba34240e2411b9d1a332414581d7023631f41a786df1fea09340668c2d0c6241ec6f9cfab0a49046e6f9815d02353a360258cc90516075c02a80331be63a347148ed718062dfc1a78059049a18c47c98f7f1fd203cc2018b93007202840c68c190812105c60a8f8b983a3dd62a98bea9ee308bc63a4ee7845e38d276bc22f0466393a746cdf30292332414581d700aa00cc08d8c0316fe0d3c0b98059049a18c47c98f7f1fd203cc2018b930072413a08dccc90516075c02a8033009600dc7468c7d069e05cc12686311f263dfc7f480f3080630b40bf811b0e320282746c28b03ae3ee412b82490c623dfc1628ed9045e38d40798cba9cbf05cc0b88cc29c5305cc0b48d589c2318c47bf80f29c0b05243104df380960a7428e4de78ab216926e0c4c709ad36b60528d93804e010a0e5c4b5039534261cb83b91da20c3484490528c07004c2ea8043000a001c36f4013869e0a343018faf1a12004c1264d4b84463602684c34f02e604d2664cdc9009608c46f3406b80d6372265ac29b031e410a636c18f00e92fae29f85fb8996147a2f4c4af087114de29b80a080d708bc025c06b00963842292c30d1d3910ce03282298bc61852025c06b009637ea03ac2a91dad012e0358d110866075c142804b04b609247f885e9015201d40a58068809701ac0258d10829f403421c404b80d631d403a843300d6012c0a78bf7045212160868e4a845305a411480b3050a32ec0c5848501161492242c1d7006612140598f9504ae18840a48e4b07c212bc80185c39f520692114c16901660a14114808b0112149605f8e4920e2392a114ce4b02d202cc11482570c4205247c5900307c212161ff8e48829f02e4664814e8453075c02a8285006609247c186c31f26150426d8fe9080614942fd8e50829f01ac114806b086601d40a782571f72058c14285c302d2033c02580b300aa00cc7258fd71c9a1214348861309560692242c18f017200dc02c840301420aa4728840b090a39222e1c075086601ac0a48fb904ae053c114c0b9009a045c65d414f82d20a140eb82490c623dfc804406b8096053c2e18dc11a1237cc636806b1a9605a4053822917d63a340138e5e845331b46e0828b1a12352c0a580a7024e08a46c9412784ba3dd2035cd0918da01ac5f580a5004e0c4c65a81711b5a042c712406b9be6075c1458c6d0452049c6c98149005609741248ff10bd201aa2e1c14f009610cc1428e050166170c67f8c3d03ae096c12486311f4e0c4c64b905f1752009c08380428b873b9c2e18c611ee2041c7144f71804e052c059866f00853db616e83528b870a140eb85c3004e3db22e1c313185a041c2e18c4f045632227a1c10700863eb42ea4ee79dce3d0c5f34ee79ee2075c05982851dce3f4c5bf4ee783ae02cc1428ee71fa7096c0a582491fe217a40344ee7a0de02cc0f68ee7032e3f4a7b8c0b31ee23f8c11a8313185a052c1148ffe9fc70c4c5c94f7183ae0a147b880b316fe096c0a582bb04913dc605982850452418411a8fe302963dd46d84f6d8166052c12d8f6c9c0b10cc142814f0096381467f8c3d19ce075c12d80a904923fc42f48f710d8a2ea27b8c229024e33bc0a48f749c0b053c025807518c23d0c5f38e0520b238a2702cf4317ce02a47028e29862632ca702c027008617547bb900a886733d42198dbc829f012c7b8814f1a122fac7028d4b1d1a38a27fbc2f70c9a19d41cd4e5f9cbe36b60678dac9d1b041c72f4e29815a05a47148e5f862632d2714c0cf1b5a00a46c9822b1c5136b680c80428c7b15542d2414f9ee2012c0a78cff17ce02bc1898cb302e2033c7028d471b5a18f46c44dad820e36ae80c90008757022c0448390857718c48248f7f061a397a0a7c3ff029d09d61d585a4829f09d405d8f7100963fdc836827501763fdc0518089011640c4019828300aa012c0a7816920ca04142e18dab1d1a36b42ea85db0bba1a4482286190c920e5c15d4dada0060f841158dac9d1b028c044808b1d1e41d48348e029b57170c6d5822b1d1941c670183e120d30e5c80190450ba941961899065021a041c66a50658626170c838806f04ae0c4c044808b20ba329c80d86c6a0bb0c1c7cb4ff780ea339a13ac275020a) (ReplayFast.packedGroup 6 0x31f4111825d1b412f6614581d700660d3c024824d0c623eac5ec8c88874f031c14581c50292057403c828b03ae0d3c36f824d019e18c47d583a7194f30b40938223194d332614581d70cd30ee43348e348bfb033c2fe4caf8dbe39aa03cc22300f13226669840919ad2f661888e9c975338d47248e3f080e0122304c29b05ad17f62fe86088cd30d3c3348d08890308bc5d4407998fa049c6d0406b802601ac5ec8079211a350203cc06b17b2004c082804b00f202c40528de118b203ce7bc815d04e63b1c1df81c880f33724025801300d62f640178cf5020a01e462c8481029232246ea831301e5322614681271a951206063811d01e7419c65740798772031c7bc815d188e09cc1388ec3038a07246ea8ec71b0237940b38de103aa1024024c055051a0d3c7b240138096004c70382311bf5004e00980790146332402581d70b8a02b405880a50092339c6908c3d1ef2057412b82731d8e0efc1249011039218c40c0817f02463eac2408d188093004c2e280a50096012463a82311911012600985c5015a01e40518cc9009603cc651829b075a06047bc815d188e411413982711b3617540149017009103ce00985c5016202b466480790096328c0eb8f7902ba095c13982490c623dfc7d58e9d061a42240798d2520a638d2692c3b90246336e76381c881e739a40798cd2994735441188d6c8be30ce41c543bf877e0edc2d2432b83ae0d3c19585f0989f05747734c47830241aa5fbcd51016a3922301c1811fbd17160258ed717ee08c460d43a79d3a0c3484441219dae2fda009c0131bf6004c090804a86a305240a58d470232031c1dc817f0389089e0e990011e9a081a090c2311c0d046e174830a80eb08bc6fd40139992012c009811b00ea048461e80270516075c02185d51f5e336a090c0751a2202f414d828b074e088c6779001024217540b3904482430a6c145805500663e3480082570baa0b5c34890450242063c6924075844e05a40b3829b00ea0d446238027008617547b4901b1d390d4603a8351044e059c14d828b075a171203ac2271ec602f402c817502d202040b3829b05163eb46b580391ab201d465a84271ade359c6af84e107ba16fc7c74351844e059c14d828b074e41142ea90011945089e113860306a11b0e204869086a30d4482585d70bc631d46a880270d85180e113835105360a2c1d681810b8b41142ea904a86a30a6c1d38fef0b8a088c0eb828b0c06092469480550066313c2ea85db0d22411430c818f1a6e0d446538d271b5d34a6014825d185a311c0678f42989f40040218027189d17167f783a705360a2c0c090450716088c2ea830d2002171465342279ec60a2c11385d503ae3ebc12482570bb618647b48e9d061a34a46a880bd0c4205247b74d598072062c0504d29844e17547b48e9d061a3c5a693c1a5019e4152113d00119460a6c6cd8fcf044e058c2d283af07220e340c5830d0b8a3362651c223046236c208dc11b1946012a66dc24904ba33bc1118d10994734441188d26983b0ecc2d2411b80263324025811b017a031c60e8c7d1ab2052c14581271b42088c71a4c818cde011260ece290516075c1a786030499303608c80ee86a3313c0a58d36823b05fc08e42bb831a040a08ec3b9023a071208dc01319920a2c0eb804b057605cc08d8c7d004e010c2ea85d71f5e178c126812d00c9046e0b98e290516046c7bc42bb8096332400982bb0516075c1a88603049a0d3c63e8027008617542eb8f690bc63a7418690891ab21b0e0a580648c070a2c02a80330c623e4c7d38fab1fd2010c8018f8f0806009c1e784db1d7632021a8c04b1992004c15d86031c6a180c145811b1ef2356407882ab0c42052460686c30516075c80085d51ed23ebc74e8f8f049a16041a883171e260e6a606cef3044600a46d046038516075c02a8033069e180c12681490c623e4c7e78fa71f563fa480090031f1e100c1e784db1d76369215dc28b03ae3034661834f0c0609340a486311f4e40040218ca7004e0aea606c28b1cbe3d441888e35019e36ac361c2231b410aee7e78c2c8237095c1388f8d1b41004e664804b0026046c0fb4121882e102469485531a41046e08d808901860a6c1c883a717ed046e08d812117263fbc5fb412197ee0e9c14d828b03ae01546f98bb902420aec124825705ae40ac1c5818f18323c1c20b8409183a154c60a41219be605345dc411b8242046a0d1cf771ebd0486090828b045e068c0a58d5082430a2c1d6822f02423b640a481a3824e08946cd412183020eb41458121024e37cc6064121829204840e2411b9d1a068c7468f71023605a41198d6c823700dc0c5829b00b20284201828b03ae0154019811b0bde05247d58e051d3a0c340698ffb0205068e7b8822f00b23eb401b829b0516015401986c31ca2328c7028cdb0bde411c7d5861903463a7266dc18f19ae027414d841708123d7466d4e51845e01647d6803705360a2c02a8d511c0a02740c78e4d1e0e105c2048e511ebb3dd47244e058516015401980a108063e541cb8f5c8d8708bc7d6829b0516075c02a80330292381408d8257013a063c12486c30c623e4c26d8f7f1fd2402466b84170812336c72485531d913eb60b4817119453a3636b8e8c9f2b0a2c0eb8055006617bc7d590349d1b3e546f9c181075a0a6c1c5830d0b89)) (q (ReplayFast.packedGroup 6 0x1eb43a581310f96415c1bc848306a1360602f805b08ee356407884790fa635be6b58379109131860138c61008935b600f808f01d2040a0dac361036a05926b5c57b05c60be404183169abf016402d81649ab3007c04781031a9603a43a84d5198f2052c6a94d4b80be016c23b8d4788f61fca6a0c5850b6a167269bc4830fe534a602c8d371a5231cc0a58d4e9a6f016c6878d2986da0dcc4034d2781fa349622a84571a43109c75d4d0983ce07a42b94cff88220f2c27083d699eb0a440bd85ee99df02a40598b7699cf042c07b4cdb830e050266cc57d0b55335e0c080a099a7031c0c180a099931bb436c4cc39d3637b42708e8299671364756859290df00e44374caf8a8e329e2e686e098ab171475141d583aa0f42437c03d08a519f6141828518a904d60b880cf02690fb6015886e849b0a6c1c5400b88220a3c05580650bc23ebc33e83eb07da002c00b838302660932651c02700c9325e7f080629913370c6f780af082221ca642c05d0542028206ec0dd1d5531862eb85e30d8921ce0188f5485970b2c1af807104f521be12f806710bf3e1415c485182d63e0407b4831830e0a841c548199dfe19da3fec3791e691d963b283c88f7310ac764478f9d4e16a227cc1c109f11d9665a84c28e63139c35786b48d0f0d1c769466d84020c2a331c5b50b4913e626184bf079232d41e242638cda21cc131878f0e6216cc2d284f906c6198c3fe86870f711cc6131878f10a21cc42d2836708fa1d92398c85104c61e3c418866d10e6014c02885b50b622064437843508fa1d9403980e90e62067c22e8c49191631040be80c9039918fe039827e8c2316c42d242638cda21cc380804f10be31843dc80ed01ca03ac3b280250e620bac13185b308fa2142131c6110cda21cc028805504c609940f683431de2168440c850f056621ba308c05300a218fc30881530b4a065c1ae881898c3014402a8c4783e2099431d8eff0d6630b617d856909ad306632a82f6982b0fd403c4c038ad213425fbc36f06ad2f9e2c6832697b316e4168855c977316ec25d4ba98b6e16925c9c2db06e60c5a420c35d0b491f7e1fa84768cdb1f7c336884107ea1d9423e88510cda21042388477092221d606a81408fbf03b43dc80e90e621f7c36d864d1dd61ff2336c47908f621443b280ed0f7219b43fe47df90ea15dc2ca8461106119b633686df8cc61a1e77f8eea8cdb21d4029805506b23f041ab82dd0fbe0dac1b787b910320cbc1b285bb0cd706f41e2466987ea11c2314c58d01fa1152312c5a30ab5180e2dc82d1079117f62dc85a48bf30be42b3859489f3014c02a836309f117167e5839c8a9f06ec0d780a08a4b0acc13144fd8bd6199227cc7fd0f72120616e835887a70b141e1435b85c60de41ad43c785423f0a1dcc0330d0e1a0c7a585ef001e41321c1c05708221a421c0c059017602820e5c0c903950d4603a8d1c86570f4c138d039008d08a60c180c9208107de265851883ab40e40224167892e11c2093c18501b20502090c2d70a9e08f208ec06304520692079c0dd028101e6246847080ef03540be8155028101d6238814480d7178c033404b84b207547c140138096004c0358dbd00ea2f9c03b86251a8d01de6fd807517ce04141dc807701620294700816718c101de03a8be719fe01dc630802700f232cc189908906a237f41868291044636240e982070cd6188a03cc07520b22f9a03bc3b9018e3de40ae8c4704e204746fe8d891966397c14881d3019e0c44314406b8026012c035807900ee02b405880a519460484093810501e631d20b3cf7902ba09cc66d412782ce049c61e41678516075c0939027185a0c4c84483c718f9049e7bc815d04e63492090cc851c920484669810b1d150486690828b1e8a0cac7344077809607dc093807900d6004c0258167024201dc14581d7020a08bc5dc819d07022e4c18980d318060d3c12686330cda3b441c1830d0206026c04e818d1832169c7c54381845e0e020b3c12700f2012c5fb8167045e02d460a4127824e0486090804a824f01ac14581d70096120427c9089062608bc1868127180513e603c807700d6012c1dc8fa91726180c067828b03ae300c1a78311049a18c4242cf7f01f1059e1178bb880f3012c00985c500f2059c65143a780e605921c2c4cf0049059e086816704623a3a0b3c4851aa104e627c84fd0ae5049e1a785f880f31714035828b0026041402580790a4a049c0bf8c970216348a093cd11018e07140a4815d044630f40938cee80f3012c03586690c06012c009806b0b8a19a41d380790272059c0bf81831c6a0a2c0eb803300aa0d3c8298e4d0bfa32ea09cc0c703ae04140e281cd0292057425a86df197642241868e35027231d414e85531df6095c16b407980f205fc1c28fa519850e16118900719b101e6063828b03ae00cc08281c5039a05240ae84b50dbe329c844830d00f205cc024813908060a747ba41398516075c019834f02e6012412686310c663eac7b9866d041a04e41c284870a5a3a4236fc0cf021632ba334c28b03ae0eb433443a78096004c0358f63018e041466483a70dbe059c0bf818317b238d236fc105038a052471a81d7006605cc02486df019e39245d48cbb0812113472643a78516075c0198055074e059c0bf818317b239a473684090be63fc412482571ef2) (ReplayFast.packedGroup 6 0x10be22c83e1085e04147a58095010e3c0c83c81cc8df715dc2d4443787ea1462217c45907c2065421784371e261bec39c85970db6193423e870901da1c3c77587148e670c4414888508df700f40918d63007a00ec6ed8039199a025c04a8f150b1a1bec369c3450726398a22cc1951e2600f401b845908b61174257873902462eda22cc195006e00f4608432b88de126a0cac3dd07b600dc5fd843508b21b4c789887707b6165c372867b07ba10bc21b81950e0600ec01c8037005a2e5c5ee8861068a0d04118822b06720cac3dd8bef179a1f840f8828506223cfc0b5839c832b1b4c789843508b221dc1ed85970dc6173c38183dd085e10dc04a8087007600dc399819517ba1444118822b09b62fbc5e6828503a63b840bb816b180e2ef41d481cc832b00ec01c8037171204440ca8511046208ac26d8b8b170e2e660e98ec28fbb00dc612445988b21b4e1ee803707b6309222cc42f07b60f747b885b90a96308c3698459007600dc5ee445988ca00dc22c846f184e3e2c60b4459812e025401e8039006e30a422c84e10b1a16241c98b990fb93e2e1e58cff0d020fba7c2c36f1e5d1b4e21b842f07b60f747b885b9012a025c01d8039006e2e5c5ee8f15175a16343698393180d308e04c8095006e126c6114f8187960fba7bac1711ead3dbe04b80951edd3dc61ee83db085e10dc01b8bfb007600dc5ee8039172e3c4c04b809500363c542c685a5060a3d94077810502462ef437d8c071edf0e841c946fb805a0c4414886fb10a13d96182836101d20d323cac7950f8207c44334f638c9a0bda7afc4c709a13d766f28596901f07c426c432b901e10d440d40178c9e3baa003c017000e0caa7aac35f059a0f227a6c03d006e308c1ee8e809e9700f401c83dd199a041c6b147338e4e10d43994f4585b63fda7a1c03d007600dc1ed83e117ad3cd63f58dc09d2f025401e803919ba39f418884e11ce2262c74b4f17807600e401b8bdd1962041c6a14f15807a00e422b4ef78afa148c77b4f13807a00e42c284568c4f189c01c8037171b2fec0848b8c8c4f00dc5d9420d8c4e08326aac1071aa93c0e04a8087181307341b081c6973300e401b8b990622302277dc3731e363b9e1cd8ed98cf61bda76bc2ab04751d2e04c80870e953b462ed868507ba0f44004804487730a141dc4ec3850a3b822dfc5bf20993ad60b881731e2937fe0e9829320991a5621c8dff0d350fae1f585310d5a1a5207cc171019e03e274ec0d705d603ba748c15710e93a361868311072a3012745c3f102cd39b60cf85c50b2d39ae0ac88749cd30d9c0b28e5f81aa3aaa728c06f080139360e18445098139262db8e3f8886130a71ac6db1c531adc2684e078b1a15ca6d7c587067616726d0c58d08a935b66b686bb09a615942b48fc90b2535b632886e105f6159c2c94c85830232126acc58d08a11ace77f86b31807300c17c4d4b87e61002676c02501c6037c0e24c3786ce01cc13d4c1986e60e722fdc05f00ba17ea42cc3c3107f0aac2a3483d8b0616d42cd47eb98321af23ecc0a5004e1a223c4c05900ba1faa13cc1b500b20174162820104f106d60da87890ff235bc6a587508f1311e43cf87f2836b35b43c485bb036a167402f805d0ada147a0dac789036a35646b7847b0ed91e260da878910b21e7c23c88468fa7097c62e47898b0a16d46b6859c8e9b017c02d84748e97153422441b59ada1e240da8daf0e961d343ec85bb0f3e1f4c098805f00b2017402d8cfb186e097467688411f111d2e3c481b51b5e15ec3cf874b08f620f42dd85a506ba1e7c3d68e07107d1d2e6d0857b0b4a0d743a587611c0f07c46594e0583820f22700cea70b5536be6b787d90af635bc0768f9b0f6906d602c805b08fa36bc70081b508fa1e7c7024e018f3e3804702c4790eb138063cf80ed08f21c943d68de51d693686049809100be01746d04dfb8a4216aa6f9c5350ab91e263cf878508f611e43a28d6f0f11379636d8de18c9a3baa6eac4d31b7b1aec3284db186be016402e82cd04f535be1b0805900b635ba6d5c64d05f135b66d58d6c9b5f1e7c23c87d29b570d8483c8d5e9b4b0de432e4d9b8db619347e24d8980be016422184009adf06f40b24d6d803e0d1419f80ee8fd70b1413c435186a235b400f808f020604643f544eb89d615ca3f5c7eb0eda11ec6acc79f108d208e0988d0e90270d8c40947eb8126024402f805d0c6a16c46c047d190461fac1b787d090470db41bc88229027080413e47558af61d5232cc6610cb1203678186f28eab0c5c2ca85d10dc90d460478091072a1e7c6ac80f106a21d543e9880d06ba35bc3d647559ada204c1a8801f011e040c08c8d6d1ab203c423d87549a53112420047559a521d541ae874b1ad60de43b84d2980be016c1b68d0f08d638d21a8c3511ada422400f808f020604643cf8d5901e20f1440680eb102611ec3a5875506da35aa409c47b0e992036844801f011e040c08c8d6d0fa620343ac435186a2204a406cd291019204e844801f011e040c08c8d6d0126024402f805d1b36204c6c4875e9027024c048805f00ba34a44098da18b723602409c0930122017c02e8d891025366e049809100be01743ec8d898b6e36065f5851c86a3007c047810301d60d423cfc05f00b611da1a8c49d00be023c6b68d590126016c23b8d810f3e)))) (q (q (q (ReplayFast.packedGroup 6 0x19140d0820304da39ac1c541a1803600740d080ee871700dc6778097012a041419c838b0ab219f2134c0d1013221bc1fc83ff09c615547628305088612d404b8095010e006c3118e6b0c8a0b5c134836701de025c04a810506720e2c30e867d807a00ec01c803717222f5c5db8b7d174e2f94600814b1fe9187601d8037005a2f7c5df8c1b17062f3c5d78c0b05221872322c03717e1188e271803b006e3b5a30ec057081a3dea2acc03b007200dc5cd8bdf177e306c5d7828502d6015c2068f568aab12d42ac8555060e006c7628361068a03ba2acc0371d8a0ecc5f84555872e0aac2aa835f04fd15562aa803719de025c01e8039005a007412a86f90ab218743228bc7170e2f345d88bc902d6188c2068f5a8c8b00ac7c380668c4704240b581a88c3b00ec01b828505062f4a2acc03719de00f401d8039005a2df45bb8b7f16ea19f40b5840d1e81155604b8037003a095c12a83eb16f209645bd45038af63e7478644e38132137e22183e287d7096c12f8bc287c714147898510849709745f04099813203441f583dd07be0f8c01d824b1bda37a478a83f90e9615b428c43eb8132034401d803709be2f7412583e38a0a213a125cf1310aa138c27085910db21e3c42d409981a21bfc04a803d007200dc04c842d0772137c7418c111c86333411580b1049608c470f828507c6358c7a5816b0d8e1ba43939023061a102c1a28e6313163a121f1c095010e00f409181c7039a05240ae83970c8a320a04cc0d11e2621541f58099010e112401e84df1c860f8c741868b0d1a18f432686e1060a16443d8856705f1137e0688f1310aa118439380eb1e2a1ec442d858d071e1f54258c6db07df193478643eb90aa025c04a803d007600e47208dd9199639f423087271e2a16341a287d507260c4473043b9807a00ec6ed8f431bb1092e6d483e11b4d07ee73f83e11d05065634286831dc617bc00680f481a307ec24e80d1007a00dc0ca8c1083f73c4c38441959e261c240ca41a186ce080a0cac1a1032a034401b8bcd045630920d0c03701a22fea0cac0d11e261c243ee80d11e2606540d087090132021c01b8c1f17f62ef4224855503f63c0c2d241fb82462ef20d0c1ed01a20264043803b006e07ec224824b0342154c11d41a183f60264043844903da00ec01b83b90ab208f478985a5007600f41f58039006e0ecc18282c90f2a116c6618c27172e2f743808817082a0a4c0b581d303423b821f4c56d08ad0ee601d81ed006e08ea125c099010e03440fd8449032a3c4c01b801b07d218f41dc80ef060a0d745fd845b04950ee6076836707721e521f4c0d1007200dc0c88129032a3c4c074834504960ee622d859707d20c3e34786e284971da40cd881c83f706547898097012a00ec01c803717b62e5460f845b1e2a163474687e481a3140c1dc81950da60f7c06885970db61b8c37286b70c9a1ac433d84b108f211f41158f13007600e426f824b0e96155c38a81fb1b0632ac17e863d0d8e0c141868f650e8d07ee0568191007600e4016802903f637bc6588f1707f20a240b580431bc60e0c2ea41fb83f6338c1fc841509c233546ff83cb07de1a4c31141fb83a60a1401480ad020e1b1c021830f0baa175c17c8f690c3a07ec7af904c8e2b00ec01c8dc31c6232dc6ca83f9082a0a4c71280570dd1092e056803b007233746f48db3020e05ac01481d300863bcc2ea83971ed2092c1cd870f8522408a26fc0ad0132021c01d8039089233746f48db3020e05ac01481d300863bcc2ea83971ed2092c26ec2311c55092e01d8de90072337414286c7209a0c3474b40d18da60f7c28183b9032a3c4c04c8087007603442248de9045636cc01481d3046238ac057828504961ce40218227068a0ce42ea8e971ed24132125c03b1bd20a1401c8cdd012a021c08281071ae2071c0e6814902ba0e5c2ec8c8a81a31b4c28183b9032a3c4c285887101a2219c2638f1510fa15d42d48e290de1034620a85211e261c141ef803b09c2137426f8de90aaa155c1fc85a51b86378c18282890f82034439c8f031e2d034601d8dc3015e00e4658802d020a048c6a1816b10a2322416d80d104960be2369cf130da61c2622d845d0e7203a423e87688da70ee428181951e260264043803d1cfa11243a585571d0a387c38486d31ac6048c781863c8da700f401d8ddb015e0a4c01c8ccd012e0254083816b0d8e1ce4811830d0da51c262cb86e10d1a0f8a281c5030a0b162478a4503832a140c7898099012a00f400d8e7f1d0e141422d845d0e7203a41fc849b028211da282c03d1d05140e1ef83b9032a026404a80871d2a11242818d7902463c0c2fe81cc8a070f7c1dc8099010e065474a83ff191e02941fc8e8f081a015c224803b1bda00e4670802d020e140c27087331d3639e42a885a51e2a16347b745038e5e03a423e876288b3193417e43eb8a0a15b428143b98772065404c8087007a00ec21784591b9a390c72984490e96150472d83f9082a0a4c2708e4b07960faa22cc03d032a026404a83df1c8239141fc807720ad10be72c83d787be391a1dcc0390772117465e81071aa50ee60ca8f130132021c01e803b007200dc094873908b6390c65e8dcd1ca6354c0b58449015a39642a6855707f2396c7098e4b082a13841e583b907ad065601e8037032a10bc5fa83e11c85) (ReplayFast.packedGroup 6 0xe3c7848f6c90373bac793838e902f1f5439ec73d0de51ff62918f368fcb061406c81428fc3032422447dd8c9e3c323eac57d0a4616a23e0ceff05f91eee22c86da8f6311e4522479590320e7a240c4811e1e3f123c7ccc90b291da61b78ae68ec70b1413f474b89623a8a3a3c6551e191cf636e838e8e73148c66c4731859a170a397c36f1f451c9e16283c083330664471471b9e020bf238ac2c704fd1c261bc8fc11fb216aa383c5231b491c162bb857b14211a5605886948e07117c73647018afe1ff208ec0a7023901260b980488dff02c470141a3815a068a068c57d01a11bf60588ed08df300cc67a46e9815a3ff22e4c0b10b911b5e0158f9e8dab030436b4247851a091a369c0b50da90cae0c4832a8d8b062426e46c18b723d52358c3731e35072e0c181ca8d1f029436243498b6618d214fc3491a81078614f81e08d17142c75d467d8c8a1fea003c4e1000d191602980550901189e21582a3014109960f882648b430d2c2d045bf9ab24222003c0070b7d07ee0c7849a803b007461086c11849007600e81fa8087009c0214623831221d230fc0ab08161a2230ec5730be3133401244df8aee137a2e1c5b90ac10c0e27884288087029464b8042834705c408381a30605108e0bf80bb189d0cae211832a8ab303647da41d983b208622aac5230b561bcc32d86b9062a15a427344e5898e3704291873089c715e42638e350b2507e62f2861f03f1137e79285a889bb11bc0a144b382d602cc439443b80a2015c62c443185660e7a217c1610b490f8e0bb870e8327064c15b43cf82d60ece05683b287733ecc30b43b3820e170c021427389b61442035c5d704be01aa113c3bb1839088e2e3843a840f074c10340d18a46139204cc52306e6336200dc01b08fe21ba033c84101dd00b61f08e40803b0f7c1ee8e948037034404c801d00ce0f741ef822700363a541188e5280370f7c0168097010e00f401c8037003616941dc8223085e04a42ab826d05ae0d841ae80ee84db006c1b1836701dd088e04b8095010e00ec01c83b3044608c46dc8d791bda338401480ad020e05ac02185d50bb63da430c81a504da0b5c2a98e9b09c237fa136c2731cd6323c0a58d30844f007403383df07ba02640168227079e394c13684c2879f026400e806707be089c1dc803d007600e4271842f1af237b46708e2f015a041c0b586c7050a408c1868f6f1cf10ee625a826d1cad0e2e0f882fd04d336f426c4227805a1692033c099003a00b401e8067044e0f841e78e40844f00f41e78e4280cf026400e803d00ce137c2174067803a026403384b5005a00f41138d6504d216941c58f6f1ccd0e2e01c803d19a205ac08380ad00761c3c6ef4269807200f4668816b020e02b401d8ddf012e021c00d830d0d8e388c19c82690b4a0c141d980ef06ce0b5a134c03d0072334401d8ddf0aa63a241498f50844f007404c8067096a39241f140818b1a349a033c02d007a39141c584be805b00f40168067044e02042598e2104623a1a040c03d03f608c470e83e11c3d019e1ee83df00ce12cc74a84dd1ca5019e72b8e99046238b2016c03b007200b4057808107ba0f7c13483b91cae3a4c66f8e99045612e46db8d7707fe00a40b5806719190ee62dd8097012a00e425b84b31ae23374363830d06220e4c73842699bd612cc6f44081807a00ec11380811bba12cc1dc42279c8639141f084b31c810206040828504d202bc01e82271d0236a4259822b03f5089e08583e1044e05dc81142278b6616ec04b8095007a15541c982270a0a0ce439c422786721cf2040c28504d202bc2d985bb012e025401e80810862188c08583e1044e0c3418883930aa910c60e98285015e1b1c30e86e90e0a1c1c1c78ea91e3509a601e8039199a333c1f084b31995020614280af0b6616dc2dd808104d217c42ac84308be316ec04b8095007a17c4311810b2046089c81085548c473a0425b8d628be300f401c8ca1096e333a2acc285015e16ec04b8095007a00e41cc855507260c343638227021a33322aace6109663992218c81b103a207c1c785770a523aa42d442698b6616dc2dd803d07c23d342058431096e21e440d88771ac60e6432e401d813200f401c803710de0074134855918220ee46078b91182608ac5e381d3079e16ec2db85b3096e08c45db8be9021202d42aa85f107321874218881a8be300dc01e8097012a17c4600455984d200dc4378559183e3094203822b179a0f3c01d803717ba074c6128039172e025c04a802d0b7616dc2d984b704622ef45f7816b016a0a1430e8c0707260c341038fab0bde1c1438387030a863cda30ec28502d600b41888399040e1bf47a3455984d200dc4378097012a00ec01c83db17b62e5461083cf0b7616cc25b823117762fb408485550c46156430e881c8c47025c04a8037103e18761cc8339072630122acc0b3005a15dc1c786d91d4e16a42d6841507321bf439945558e361cf439c83990a0b33241c743cf89860e2e2d2826d8246006c182815f01dd09a601e803717ea2fec1ed8bf8803b0264437803d007600e401b84b3096a00745fa8bd50252189c31a873d0e7215dc1c786d91d4e14142d484e10e5d068612f8f3e80cf0a140e9825f0d12019c1e785e51f56413200ec09910de12d40688095003a0fe41ff84e31d8a0c142aa82690446)) (q (ReplayFast.packedGroup 6 0x34227ebc02f202513de27b8eba9fa7031401b818f20813f3e20683cb07a107a612a81e90a310ec6253816f0dd10e961d883a50b4920d641a86749957041c65543119b9a0c4471c4fc984ae018a7e1c6df06a93ef61b985049f6b1ac47d9cf111dd53ebe3588d559db23d1265fccbf1aaa2ff241ac661105f0b741aa482b82563f0200dc01b0b0a20d200dc589003620bc00d84e310553eb61a28128994f329c2c94fa985c60db418a4f498b720b342ae44e58afa139237ec4070df9180e1ae86029e0f16ec7a446d781521b5a752c5871d491cce01987329d6b05a475a44f98b7613e2090c29d02411b3e0298f06832b00c40ca41d5820e1bf41ee8ee30d9e005400281d49eeb014c7ba47958f2a3baa336c3630cd93e960648fbc8b8b17142c94fa3853a334a6efcddf1e893e7e2418f1a8e1f2eb468d8cf90e1e32627cac36f19a13e4e07f83e89f1f03fc6924f8d8b46158a7c5c0ff06513e1e23c8b308e9b016c02f808f20ae1d327bdc2dd06de193a160c2c10a72157a7b8c5b91d613dbe1b78a149ed3083c0f5421386520c9c10983909ecb11fc25f4f6386de22f20b3c47108ee059c0c480a09e8f03a46714b1d9e8e2c727adc37313fd3d5e565846111b537d624684729be309641cd4d958a6a146a6c2c1e11cfd1f4e6f887d31b09362e755816498df017c0124c5198a237d4637825d1b293146628825904be318a628cc5104b6362a7aac24317ed3d461b9836f135d3d3e1b783549e9b02547034f4b852e0a7428d4ded852e09520c5c12901fa062c1ca4ce1830a0364081464f8c9e0bda363cd79184a38bc67086c71bd92e4e2bf8b929e8f2bcc1b68ab09e8b0dbc1ce44b3819e12ca041c86701062e4a09ec13d08e53c9e2c580950ae53b0e7618f269e870dbc5354e0d85d60bb61768024812b0bbc706403b8076025c04a4e0d85e200921a7ce0d1cf20d3c6984f318b5216bc2be8aed06de2c62793cabd06f22a0a725ce531c96373471c8e4317f6396c689829309c205cc2e44f25827e11da78bc36f0b5a3f641ab4f138b1a0bc42b94f038b563c0c2d44f0f81c60092784c47f0e793c0e428836f14de120c5364f0180e61002779c0fd06453b9e5fd804318f13ab64288ead0b553b8671c8e130732354a76bc36f06a53b461b688da9d870dcc756c36f14e93a6609e84769d2f0dbc1a98fd90b5d3a4e32d86f29d1f035c2b94e8d811a02740e64e89867a0c9240fcfc506de207a743c2dd05b629ba6cdcd9b071d3a161b78738812b00e404a8391064539a62a780a100da39a26acc593071e356239ec73d0df53a0e216819109853a061b9865c9cff1624280426984d20bda73ec45705761142665c1f119950e4e0458089072527de4fb81f114c139b610783288c070cfc3014e6b88fe1ac2185ce1f061539961b9839a9cc3143c2cc456b93f607c4532446783e215fc2cd8dff05b61954233856a971311fc5c44e5786760d22722c57308ae13b475e4e358de616b2718c2b319a138b676c85aa9c570dcc5bf88509c4b111421f80a09c47162430e478f8aee1e3a5f2c5b917c938861598ea1095a0e7a302c2db0c09387e0ff80249c3b3abc0f68ef09c0718e433a4e019c021b2226bc4c509ad1aae82386ab091137be2da8dee9bbb07c46ee483d868e20f26ffc6b11e22219a302c1f10c0937be1a386349bd340dc2a44dd99bb20e6a6f1cf191bbf206417c4ddd85b63cd26edc45508ae109c24d4dd98b9a19e26e1c19f113536f61598546981f05bc6074db98f82329c7984db7833e0e7a6d9c2b30b95181630282f69b5315fc2d545558afe15526d3c2db0af60c526c1d0891d7d35662bc8a629a53016402f8085012634a2693c5770af615e45554cf588b622b2677c4611469338e042808f039a357a66fc2b30735337616c8cd58aee3caa668cee70b5532be657838e8f83148c2a2463b8f8218ea41ec50d10791a9e28686a6999f07c42bb8cca999b0acc0f88f4499970e3c75786db0ad23d8a664c1f11ad9330e290855c996311f449b4ca188fa275a64bc1970fb932362c584cd0ae5322e5a9847916c9322605e862098b331645a5847b130d316623c847d12f91ec63d88a4e989f290c23c8a4c985330a4496847b148130a623c847d1255309e54f84791529308e4ae847912bd0bee77f82fa98433ab42c84c1f88fa258a60dc2e105f1304e2c48572982311f449a4c0f81662e62605c373181612ac24f839d1db23c6a605c3731d4621bc36c84a31d4e3c6a600c19b18312fc62d88ba68b97172c2c94bed86e63d12357c6af0db12fa626385791d5d2156221885497cb0b441e14be18b160ca25efc09b03892df60f88b7d1d452f4e2d88bd297bb0b442e14bdb888613025ebc2d320752f4e2c3850f1e712f3e2bc85929787070425f459b83e2219a10dc59b043615725d3c50f0ab52e5620b8f3e8fbb0dcc3ee4b89885a12ea5c1c419084a15825bfcf4f0ded209e00d882696fb0b6c7e445bf8b7e114a5bdceeb05f20b6c5384b798336065c480476386be1d8a5bbc13112d51eee3dd8594833306644b04b7593162cac23089009317116c22f88ec90fb0cd4191487986be198a43bc077097d20d600d883490e3066c437c37318a9219e16d82fa90c316cc2d2485b9fca165242ac5b7097521462bf83730b55213e2bd8592903f3c3c7b6481d86de) (ReplayFast.packedGroup 6 0x1b5a01cc029008900de1dc85f7014e00dc01c818b031a01fc12581aa831b2e340868107197901fe03f818b007216ec0c884bf098605440538037093a0e5c015838304ba04142d28c1d06ba03bc311802309f237b40b4818d17c50e0e05387410e8a018c65a85e70c32069c0b6816b171e0434662407f831600e40a880a7006e0e5c24e822700fe06440c581050b76092c1e4835d1f2d092e0c5810520b9089e113810d020e32da113c227171501fe03f81ab83560434655407f814e41442ec85e700fe18640d3422782122fba0d5cbcd02122e1a0c6c027021a0ecc65e418b8322029c01b815100720e5c24e81ab0c2a178c0c5818d04960ee42dd8383044e21042fb84d71f5a21fc7c4806118a20fac5e283df1b210fae12d83eb07be361a26bc5f70b7621040c880a7006e054401c8397093a06ac30a85e303160ee41c182270c5e0d1407788831102008c7e282550ca20a8c28c86bb09ae222a317c129078203bc011862e973f008c07742278b762104113812911062204445826985ba09a21dcc5bb1d61092e12580a702a20e5c24e81ab004e0ee2125c19102a2029c01c8037049635bc7d6870a849716ec0c884bf0986123424a841d07b20e5c24e8151014e06ac30a85e30c2e3dfc01c80371cbe092c06680d7173e05ac07a4b9f9c8a2e6a125c19100c2325420e83d9007a029c012824b02d62e7a125c03d004a3af420e83d90c3a3f6c0ef8e9d170e04a460e824a973f03d400280cf00c63f6c0ef8ba104ba2e7a0c6c0a70072064401b8fad02a216ec7588886831716ec0c883f90985046674780ee80cf14f4129851a807316ec0c884bf09860544053803700c20e5c24e80670356185c30a86831f4e178c08c83f9007104660c680d302320aec197848d01de051c64a40398b76130c25f80d303160f141b0835d01de0f040c6803901fa0d4415f9042831716ec25f80d3089a00e4760836106ba0d7c1d180ef089e30ac659818b05520a9401281df1b26092c5e08bc8849700ac828824b00c52f065e08bd119fe2f1a659c0fd0369019e2dd8191097e041424680d3031a01840c8814700ce32561b0816498db342412a4c358c361a7c21c43cf804e0f3a615cd090c5d13e627c8bad020e3262606c1e30e1d2ebe69883df175d2e160698c0c9353009c02244f9821a04245c2435585c60d52235c9a91dd6271a0a0c189028100de0c885bb006e031426140f780aa014c61a4037806e06442dd8c85097e0d1407b805b09f20d8431140f78b760644642810501ee130c1a2811707fe30ac2dd8191190a04141cb849d18da05a40d486150bc63d9c26183f9022e03dc1a2814b00ca001409b846b19751fae3f5880e98db06442dd8c85022e041407b834519290e0e015806481ef06440b58397093a06a430b86131efe03dc2dd8c85098603a41a284bf006e0c3465983c907820d7c0da86231fa631b414083f9006203d40678d110706345a659c30d083a00dc16282bf036a12540504c859d6e130a4c3c36710c121664b989690906259a413c5b3098517a61ed85e88ebf3fac11b475b88be3152398c56f08a91aa624481371ece1aa236ac5231b823fbc35b836b0d962162364c6c90a8919b610a858b06fb132c280437b84863db2176c36b040a0c92175c6bf0de90a861ae8fe2853f257c14f86db0dc21b6435b85cd1d4e0a8441e83470b6a260c4c082ed1da6261429187391b82151c1b582ab07860d7c17542ed853e1b6c4c0883d13061adc0f68dc0854326044af89870aee0bb448c8ccb125a0d74150894f1b4a25047f181ed19650a864c385770542261448c8ccb125a0dec19f829f0db6198429085231306132c28d894f048607841a9836b06f22504174858b06490dee2b482d91c390bb64af82a1130a261c14f86db0cc219343af882704ae0d7c162873104ee090c128894f06f63db4496833f05da19b21bdc95f0eba1d6c1b5837906f60df44a08335078232142918983042a08dc36a8322990b1b6475386e10b9a151437d8f410a8d1cc60f682011ff5180e0bd837f1e810a8614f86db0c9a38a448c82a1125a180c0f68ff08c070a7c36d89871c522464150892d06be0b4433088270ec609dc03882430c060cd44a08ff71eda253a301c35f0b721b041e1836b190a197422085210e610a861af82d10b720cfc100860320e60f0c08d818105420e52714c9870b7215dc665884112590a7e7f28985071e261c41e89831302131c291829f0556151c364ce290d950a7e7f28985071e261c41e89830a46260426385b5068e0a7c48c8ff50d92151c1758fa509a60d7435e894f125a19547e242eb923207c412f8259125a0d7477883c307920bac7bc862f18b91b2636586c90d6e3a9c6e0873903e20dac496835d07853fd67fa89851fcb3f94769c3470a1e3b4a7facff5130607b4291838f130e0d1c2da89811b823fbc35e86b706d61954365854705560f0c1ae8ffb929e3f144964ff786f2253a7fac83d1fc93fc67e2894e853f0d7c1628981053e07b47f28fa58ebe209c41e83470b6a260c1e183c906d606047f789850a1e158c2ae82a91f493fbe39c8f991b810a7e162835f04fe0e3c4c383470b6a0f0c1e480bb03020a7c0e34fe5871e261a7f1c32f02353d0605b84091e813f7e7d08354810715fc041480d8afe203478d42298452106c2284fdb8896))) (q (q (ReplayFast.packedGroup 6 0x21de6fa848d10ed41961b7882ea0c30de478d505f81be0092665c16919950aa606482a8a0b3067c82c4d958a1e3652008c0b500212aee02a8aba9f0310347c04f5181963d425e1c5bb17852f362dd8bcc9e6316e477445a18a1e168278ec34b0d4d26a62848f1c8aa7032c2a94067899a019a1f5c0a513510b361669084830b009c1f5414382aa050a07bc05101ed051e0c281468df71bec79843ed8b623982054c0a907d91bfe08686fe991b0bbc6464e4d8b76393264ecc9d047d332e0538cca90bf0d2c1a443af824a3ada0d0c0a903410e8e1d183af0b49018e054885f00c5417607185f0a0b33d147e59010a0ab0cec353505388ee056c200504f86ce1842826c50d1df11d962dd83610eca19aa825c5230cb941260cb8f449c03148c2be8e00a08b0d2c77642a9883e0aa2820c6291b0540ee153823ea0733f2c7a24bdb8b6e2f6a81bc50f20c53f4e1af85b91fa540d60f88f34a0632d7c09889969b2336445f94f51883e3d421fbc58908ad059e7378102827b059c1fb80a1093204f2175c4c70faa0bac068502b8a3e1464151853ea04f16ec4204e019c021512811c5230d91156e2ad85629f6301547d85021891a37d403c81270dcd360e25d8d83097d39f622b80d31cf9407e19b89cc866734fc656810717a9046e199811a9943328448a501b88fe11ca80cc13106a9405e2918cae93930de44e44c2d83e21adc3268c2c9bf713142b28dfb0a350446018802f0221403e1b78f210f1e1b94251900ea02712ac6c3501188be3c82807c67b1e8920d623f84a308e604ac41a500988b63c82803c33d0c69400608381091701075620381d49fff05ac0d24d958b6236527fec3f517190186030825b0fa52f7e0458bde9ff714345c54be38826129c1e88be308c53846560819f156521f61b68379160109c61388fce848f075c7088246801f003c43e4ff7892612f420d845282fb16c431a414381aa05f40a14f338b12085479985711e4d3fd67618ab09fe7147c1fe827c9fe3308426c4fe7899e335a6a2c28f052a35122d0c5b10b413f961b6819717893c464338f1110a13f8e2dc82cd0ac514de29c85369fb7065c3ca4fd586723bca5e3c5a3178d376616484430ac531c62bb8c71149615945aa8ad709a21af46c6c6551dd531c62bd8577153a0ba42bc8b5918cf132c703462f9bb2151a100c363040218ba629cd8d18e2314c12c8c66853f11e423d829e8cd716ec1b0866a9fa70b341e14fad899614424eac9d708f22752364c4c70d912ece0658ece831b06345d94fa58486207a6fbc0b31e7d365e43f8fc104923f5409b483f972209dc290883e99af0fd428f48e7817e188200dc01b1e2905ee204817b0d210aa61548cd6917f22fc473837306f2232a6c6cd8d1bee09746cb4d8d84be096c6c64553853a154c16b46c3816a1b0a7d1c53f084a147a7cec0ad03a93e5e1f981f6891712a42454ef18d3610e20cac3dd008d0046203816b02120f6c0ca80111de1065608483db02d6065227fc4cb0ae513ee27d84ff0ae517be0b785ee8bd3101c2f44f67815a04340224195832a0f427a8c5530891087626585150a0108360588fd6801f08741e0400d801a003c10645ef88123f9a277c16d050e1a42146c055051a17ba023c0b1008d001e05b829307ba001a09ac6df105d03e607c8ff3026913ae27784ea9da30b4c2b180c50481263e4c7847b16a932d623d896495df0b2465a47698ed22c5226bc4d715de0db45554b17954e2c5c1b68ae894e729cc53f8379157129ce1b9836f14e1274e26b837306de29ca4d8ced1136226f41bc89d29da33d444dd836d1395239e45f8ed111cd32760ec8240917f22fc4644bb39aa62ecc0858c9c9207138c4814b1d9d862c727b1cea3154d3d0e53e8379156d3d061b485a497cf02545f34da18202368279cc0b3009531860528c609c5338a413e4f1d8b060df629a837c9de321cc0ca801507a106c60d884bc917f3d8c45f4ed986de0dcc5374ed389361d340504e9d86e63d0a08ec14b0239397e2d8902c9c8b28d47758ac09027016402e88129c5b016402d8c949c530084714438387061ac2714c2c904051d36049874c9c3b168c6714ddf80b201742d1827c9b2b0b242ae4d9380b2017413d4d919a9e041c65c4d8785ba377a68ec3671abd345e048808f072133fe02f805d0a3d332e0a581a487a70d7c1e94cbb9b122faa65bcedb1d7a10020a0c477028211c2566ccb7159a11f44a64cb788f611e44a7497f92fe11f45a64c23984611f423d8b02996b0d8c100827699670dbc7168f44906b0dbc41a8f4499573f843474ca788fe19a2628c3f30a3130766d881b4830306045f34bef8af63e744334be38cfe1a825e8d0391f9d2f360de84be853f0a7c4c441d383a60a148264bc9880e10e25e3c1b1092a12fa5e2c57b0b892f0645c81f1120d156e215855a9743162c1964b918996146a5c6c4770c4611c2215c42b1f452e2e2c38f38963700bc58d4b8785be0be258dc031006a2e420d3c4a9034d2aee01780af0506411a540c58d01fa115a43fc37905c60d4a3ccc4cb1b291d0606a84728c5f0cc408d46158a6a07da2ecc16902de05b468e44d796362aec1bc8a80800f105400343eb814a011a1d9ce9f06da3c721c1ced91831092e25d80c9097d07e66538548831721ac3cc81f10f8901fe015825f03f2) (ReplayFast.packedGroup 6 0x30bc6438b8118fe320c80580ad081a3dfc1f1828d18b6047c6314021807a112c75e84ff0252037c08283190042417c0f18d0902390086010805d05e60c6c08ec11d185e31fc631824718b50476329812d172e3294013811c825b402c7bf86171996356c6a482471a85025e09483ff0c46037c0828c9919d6348c6208bad02d6029c013809708963af401e812d063204e401082f306361c3a09cc105181a417a096c6ed1a61025e02b8bad020a2a0468f838d081a346c399827119f2087c5d7400781e20d9c1b1835f0b46095c04b80ef04da008c00f80d301ae03540038c99025a0ffc1968c4102a233aa096c0310976130c695849509262f7c67683810722334c05180c11882346c6858bad050e05dc01386890c3e101c6998d1f02723aea003c36706c603bc06b80d3003e008c136812d012e03c41af85a304ae092c5ef832d097611fc24a849319a633b41c880c109f21bb475d800720de115c290858d09be0d347618e388ddb304c27683f6800f12ec24980ef01a6008c75d906f08ae16341a682191ca62fec7218e5b1b9a001c70944f986be0d9c12b836301e2025c136824b17be168c07780d3065a12ec249849507020e443298023003e33b40608cd301ae156c27c86c71d762c6c73c8e951c5e323c6128e9b050e009c30f46c78996304a27cc53f09f20fda329c17302e2331227cc1390a7d0cb675c8ebe849703bc06b80d3019a007c2d184bf098612541fc8eb707fe092c75e81391c4a0a041968ca51ad22ef4624803102e21b1c3ec432d80a6052c0b48c2f190e32445c09001082202b4439424b89860ffc07780d320de115c2c6834d1aa104be23d8a26825b0d9c1af85a31282025c078836706c60d7c2d18495028a092c261832d025a04bc113c47b11fd04be0cb8b0d02623adc07780d309f104b619685a30496130c0788367092a0514113809706c60d7c6758053026204bc0968b0d11fe3bac6a98653170a173c1fc83ff01de32940898d691892035c05286c71fb61bb47be830d06da20aa196c0f1065a025a415c38d1ab51bb614082870722356a363c40d0822358c6bd81391d79092e04b80f10b460d7c1b18367044e092c196c47b15ad092e24a8bdf07220514249824b08f62c32125c19101de3bbc06b824b1a3604c42108b5f0b0a418c8378b110ae5092e16e836d08f62a742c6832d08ae13dc8168b5f18e23caa113c09701e20d8c0d1c47b1495025e1b3836306be025c49b85a3124a249c0d188351269068e2d186ec81f3092c0e284be812f168c442849506ce0d7c1b180f9075607142618391054a0a6c04b8091071a16341868493012a3adc077857301a63e4c58886c681f303c41b38885092a0514249847f0b460d7c1b189831056127443784c31d6e09b4077801f01a6035c07c8eeb0c9619543268ea71f421b9433a8f210346258c2c2906320de2c4474741a386de1ac48328f45180e068c66240f99292089c6ad8ceb01f23292113c227180e041c662422787320dcc11389392086163414c832c90df0d9c44284950b460d7c1b189832102021404384b50322124c2d180ef1dde035c437906f08ae16345b6834d127225241b98e3890df064423f85a3089615cc588902d0ab62db44a4895712aa21bc26f8523127213ec4a94b6d85ba361c66a8962910b168c1b384bb049612fc442908081f30dcc07c498392b20b744a0849301de0be406980d70caa1b944c1857308ae2c448168597132d2c462768eba930715d42c28595132d250625d824b097e0714442c17f1d7d20ae441888f105620d62c2906306922e14837845501de109c06b86ea9057221444686eda0722c5c2fcc1911ec910861ce86750cee193436e85f881e3168c43b835f06ce41c41b1907f0b1a20d458880f108421bb423e882b181624e2415d013201d1bb683d845b08fa24a2210c0f116220d7c1b1836720e241fc2c688352106108423e893a88432e3441540f196220d7c1b1836720e241fc2c688350b1225040788ab714fa20ac21086ec92830d7c1b1836720e241fc2c688350b12293c2718a4c81e33a1c5b6894f13062504383898501e20be25b6ce871db22db456d84e315b12db67758d870c9605347ef4b1186be0d8c1b3907120fe163441a8575162229547438f2896230d7c1b1836720e241fc2ba858d106a32c423e895912e6116c796483596da3b0c41a8a5315be2c445508e871f6a11fc239812b1f8520d66088c1f08fa421441a8956a117284c7e08a00a10f05341ce508592ae24d47da8944a10711f44a44b8d88b6238623e895a8ddb2adc239847f0dda2bdc5c6846111c11bb651482dd14fa0be41bc86ed0c9541fe3ef83670c460d9c093845496db265c23e8b6ca0fb0db41aa507b88fa24948078926a0f332c452a507786de0db44a350718b4641c4816507583363d12839c571042541c61b390709c7b38dc70785431c7941c62868e8b0b0a3aec22b81270fbd13ee27d832ca07340e4790482b8afe0de43c7859508fe1b6c23986611055108609583791f82199c37b8ca71e3503c61b9857f0b46192c3268ea70cae19d435885ab17260e6c23f852101e20aac238855d0e621084229506d8a1a3b6a5c6d06d15022e346468edaa0df161431a8b8508ad41b63cf906b8036417a18cc319071941a67d98f84a0cf07b43974b1786de1e3a539ca73162d)) (q (ReplayFast.packedGroup 6 0xe6c12182ab186d29a60f6895293072f4c4d9496597a629aa331c3610cc52566121851a92ab11f458f4953858a18fa130c5eb0d7609842698243098a146a4a4c07304f9250623f8f0692773d2c49ac0bd05ad223e3658dbc910b15cc1c2c01b07090c2e00d830a90e70d9c4df486f8b763c1241ac5bb06c23e42415c0270d291f761b68df11d3d1f66155863f86ce18fa188c31119791d4623f85048e67146428f82a318d91cc67478f1e8827397472384131c8e355c72a8cc11f3a2ffa12cc25918991c3e028805718790f5620a83d48ddb102c2a1843c8d13130c0c184ba8d0300f4815465f95fa2cfc5a08a3b103a2b1a124c1d705160922329c4cf04a2146a313c10b2039187e02e86268ab7014c71341398112027422440438272010c4ac44ff899e417a27dcea31d522142097c12f1da913e64d88e3a89ef144472c44ed9f021a047e744df96fe1ce2193c6210801092e12884cf1ed107ae1fa81f681e3094404bc4cf03d5001e1b380f1000e025c62c83670b460d8c1258326896711ec523440f88f6290a1fbc13120f90c9e8378d21064d0fa6121835687c7289c493813114250c9e2c28326869f11e4457424b812e001c0788367049631621a4c50b1be50c9e31a8b8508a90c6e1b6865f20f9092e2d1850d2059025e125809705ba03c418d8f2908f631c218dc24b012e001c1b3831b1036262218dc24b012e3bac32a86e50636001c0788367201211e44bf431b81e20d9c18d847d08f2259a18dc24b012e0b7400380f106ce3ca4638847b12d10c6623d8b1e84db3a74565424b800e03c41b383631851072e04a8025099e381a0c0c36f0075025e0788367000e2b32010c5a30976130c23f81ca800f09b404b831906da0b8c0038021049603c41b383630636060417c864b0c9a3a9c32b8fa10cea3a7c1aa8645206215fc6c38ead0d622e4c7ee8417051e0424259431b84da025c18c80f10b460d9c1b182130af60db45e2859303221b6c36c84bf0cc23a9c23f83551f0a24dc0988a4a842715ec109431984da03c42d180210496025c1b3836306320a346c1847f1f790c665798a2104e31f7478681910c9612fc7538e6a84db025c1b1802106ce03c4125826d04e10bae23d8a6c84db09b4175847f044e41a44a2847b15350bae2d184bf0322361c113424b80420d24831858506ce0d8c2d18d83170a115c249850d1d75089e502847b1245084e1718f28839706441c140f9892a3682010c5a30042410454084931d76008406f858d1e2a2f1c1af8c8d004a02441c882151fa900ee1ce8fcb071d00860108097000e03c41b38363007603e20c0ca4908f624d207cc58d0b4603bc0698f1308ae115423f8493162203e40c09069037e361c0c8810d0212130c75b8b9a837f23f40d1c47b111906060c0888108f622ba0c0c36f0302141449a418186de065c23d8a491aaa3cba07cc0f90247068c49b40f981f2089c44740f99dd603e44cb846112e503e632a86e508f62d7c63885928077168c6d740218b4636bc07883670042351c3a8402180760ce40104087849e1472010c00701f2021c2d18021098611fc01d858d01e20d9c1b18b8508ae025475e84fb06d6048c2828f5682472b5423d8956810f163478a402182460d9c1af8181010e00840e2418183020d7c07c83ab06ce072c078849308fe00ec2c683630b462e1422b8f4d16220f3404a855b09f606fc1258213051b2b5c23d895884972bac2718ae484271cf4291895308f62b420dfcaf315e22bb41758ae68303048c1b3835f038a0ce401d40f986ce048c01d835f0b460ce407c41238b4612540808ebf097500ee2d1803b092a040425f8731030100ee091858d06ce0d8c1af803b01de0254069821282470d7c5e380fd0b1a3c548398f4c812f048c2d1835f06c60d9c0788097037e091e4a4847b156906fe16e8247103632d40df424792c611ec58541bf961631c4794412f9a420fa2091c36306be0d9c49380f1025d025e2c29063069241bc5c284551a4213b43768e8f01de401c09182f3098634241fc851e807b14f40fb402181fa163401e8456800f092c0038bc70b46008425d84c30926091c1af80f106ce051407e858d037e3c545408123012e0e440508ef300ba13dc1a7424b800e091c07e85a3200e163401084c3037e12ec2498bc706c60d7c091803b012e0e4405083270f4a200c66e8806812f024404a8096848f001c2d18021098603c41b3836306be091c0918348848f168c5e3838d0986064425d847f028a091c1258a6914261d2c55e424b849609c6536847b1271092e1c18a230e962bca123c191048e092c1b68c551a363ebc818424b848e092c136ca9d08f6251a125cb1706de251454d81311a35091e1238a85150628042bb8f2c848f048c6898e3900860de40988b0c8273010c81f412d80a611b420786aa824b07f40124043a0ee010c4b240978b1a3dac5f34021800e04141b3836306be168c12b90410c4612d41ff8021170a045c6898d5318f2052c773402187f2168c82084b50c46127401081251a2612742d19041096a0fe4010812507fe025c63c411d81220e4204bc5a3024a410425a8105093a32f48058f7f0c2e332c6a9404386f224ea010c3ff020a025c01083f715020e3408e812d20162e5c652814b008504b67bf8ee30c2e176c6658dad177904763298b1b1892) (ReplayFast.packedGroup 6 0x360c23e88e890b32b0c6128f31190e2df242acf210db216e44a5870108fe360c19688588eab0c6418d821312e61d544b985b910ee11ec594478f891a1152359c319063632f43268a6b0b72210463f431b84260c6443e8871063621543598c25189215ec3c7803b032e066c475893d08fe16b4378864d01d6391249ec03b033623a47e08661197923a6095813108e62c7a3c7c9690076129c28246b39e421e3c35986db0db21b94330832d0cf60d5442c813115ea41d458f485590fa16dc42a895b08f621dc57a48558b6e00ec0c88751097d1d6e3ad885507050c6e565897306361d5623e8b3286372c044b9875b0eaa0c6a438ca9114d624f453c8c2f101b20343ad8f44901b19cc75388551f091d6e0c88e488eab04ac0988df516511ace559894b10e22b02109c2131ee20c622e9c5b909f706f471f421390fa1acc10987550ba613ec57b80e911ba117c80887010db2120c1968af489f713ec07480ed0eb623ac4569069094e361a3add059146a35ac0848d8689f73a8c27d86db20b219340768e448ba71acc3aa82e3063221f4109857b0b6e03a43ad80ed144a174c6c1475b8b6e0b8c47480ed1b0611fc406838320d204244564755863221f4359821315661d5456080e9119a38443ad47558af616dc0768a151b060b6c2e9c2f908fe174c3254213959603b41098a3e895712ac1c146cf8106042432744fb85c63a8c38084fb20721d5436d86e5082e198433d887f1e9e3f7414186ce90ab11fc42a48e98e0240e40c884ba8fe30d9c1d346b386322a445358a790d662a1c82c80e911811ace5488a6b14f216dc0768a031b0611fc83444bb88fe2f6a18cc31916862b2425d897108f62c9c23e8b31196218765478aff065a192c1718353032e23cc17c80eb147912ee18c8b39151e2d0c07684bb147a2b2430e8b27065a192c7e281ed12a62db2196c3791d4e3e8478d847f065a0d5230ecac906f215fc23c8b31179a1acc29ec47f1c6912ee07480ed06320e345648a8f16860de41a68e3b0a22162418c80ed147a2ce441b80e30c3a0e2c17981dd181a277a1a9c383063611fc196c12b08e50c66196831906a623a425d82e30a7a0de464885050db611fc3308355025611cc65a83790a0a11fc64886db0cc20d5409584730c9a0b8c3f8847b05f228ca25dc4bb06a523a659d8a89146e0de476e85050256406c5bb435394d6140c50a432d82920c64196835311d22f1453487f1103628ea3f8c37905c615ec6488da50a0a1b6c36c852b08fe198432b887f1f820c5c18a812b02ea033c0eb87f094d328fc6648d6d14d227825e2ca911406333c6b68a69136523a659d87fd903628da1a9cac3142a2b2c6678d6d14d226fa196c149063221f45f38c910db61b643308657065a12ec2bd82e306aa0d4c18b831502560a2c0b880cf03ae14f4282847f0fe311cc3f846cf81661b3a3f8c50506aa11a45198ccf1b2d14f62bd8f29147d12ee548881b14050cb664886d90cae3a9c43e8ac70fe229ac50a8acb156619742bd8d6d1b4e141439c8bc50b9614a460743198a7a03b43fe88e906ba0c641bc897308fa3b045994319994a0c6407283f502810c6666283190b76141423f84bf097642241964cc58af616443c786db08fe19841aa812b08d211cc4b3847d204e2c7a652c97308fa11ec5998cb1165123a629e80ed0ffa21f4652887d01d60e3c28286db08fe19841aa812b08d211cc4b38af51fca23a218cc505093e0c6442c4ca5994a32f636d8c90996b25bc0988b24994b19841aa8973160205345e2453d81da14f48138c3c8a7b24f443e8a7901d623040cb853c8ffb03b43fe8ca501d6233422f8ac1157e32c62dd8876994b2b2c43e8505194e2afa3fecac715962afc61287fd204e21f264dc5bb1c091ff679b87fd0a4207ac5624c9988d21c023b2c1bd1ade1d945e64b7796ee2c82648c593071e15ec5484c8f8566399229eca91151e00ec53c453b8a7614f4050487d84da29e4136887d156509b6136836d1d3a2a424aaccc5180e041c6ad460188f6255216ac2d50c01321e1ae8ba8990711f451a4c7f9dd6280a63cc971110e117c4b44c6f9672262c59547418e8203ba636c1970861318e23e8b2e98b711f45984c4d92d611f45954c4992b611f457b4c3d927a30be23e8a86984b252c23e8ac0957f252c23d8abe858f0af416380a0983f022c153804d04752ec64b5847b164106ae0d58bb11a76042c64d4bb183562ec2609c47915e930460f8826896fb29ac4df8b7d14293036684894898172cb423c8b2297f7078c11b4b6d96da28f24a4c36712912f9e5618b391512084c51b4239847a08e4061804c97af0a7481d4bc795e2130a5d7cbe914712db60f889de859f0b3c5b6473188fa25c200dc01b0e61187e00d861e89ff006c27f41cb8036072a5d6c01b1e3d049600d81249737006c82e413d803604f2154c01b05511d9600d8764972f006c5eb45f1803617c25c9c01b1c452e3600d8f328a6f006c29b4b8180363c9a5bfc01b1da52db600d903c8453006c114442b803610aa58dc01b18dd2c5e00d8f4c9623006c7874af380363832578c01b1c49025600d809495d7006c7344ad18036387a30ec01b0c392af600d8cd28703006c1c0454f8036153a161c01b0585028600d80a0804b006c01244759ff623ba00bc197002d01d603a8474950b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c1178ee5075e01340428089072614fc7a9831901ca0e1425e85730896208c70d8d5d1cce331c73a872b1cf20a24008411f82fa0d0c14c826b023e144418c80e5051a00741fc85130a3d0a3676d84290a3909ae0be830706860a64288823b051a0164644826b057a30942678750851b05f41a182990a220c1c11d830504f20c04409828c8603144418c80e50a2632dc2ce80cb00390b4e29d8518848f091c021428d84fa09443a8424788f6091c586828d06da2a72123c2d306e60de412342d39ff229ea14cc17d05fe1b1a11cc17d060a09e40be83431989079629b8b0e82fb03ac25f817d06160794642830b0b4612fc18081e506c60d9413c8353071a208c2218b97196e201a0f2c30b060212fc1b285a301ca079475b804d0112023416988751ea63aec2b0845320ae126c58d85151fcd079613c830b06a60c2418084bf06c60d942d1870b1da20a6412082390c42047c0f28cb7003a3d4428d470b84f20c2c1b2836306020c2425f870b17be15342ab8841046d2f7e1a9882317be3b6c62d8eba97bf0e34403470b8e161d42411c4d7163a22fc5398f5f1a4e11846104513899e144a2cecf4b05ad12fe1858309180e208c180830b06c60d942d1827901d632142ce856d097e2f7c6128ecd19a512fe2d184c3097e10741fc902a90470c042888301180e0c2c1b1827901d6321411c82991046210608f8840990b168c0758ee51909301e185830906020c2c2d180eb0c6a03942888239023e326c60782a718490c0618583010d8d144e1c2851300ba303a5ebce591aae0424660430b81da0c2a589cae116260db4551453f8116023429f4513870a144c0488cb4927b0a7416b482397ae14fc49e8c9c8e57144473d46c18d82090214cc241053208f2151c51f05461462185c0eb061515762ae8e388e170e34395430b8e160134042830a8e170c2c13c808f010a07141c6879f06a2016c0c688bf0e321c2c4118724900f00b43e8ce71180e0f74731472b8f3e0d44049808f0392126c3958d91197e1f443fc8d37100d1cae39584790e492236446847d1209337675d84291db6027c40c498b8a161e6426585351b092406483898b120113ce279851a99ab090411b84f30a7d334e0f08236998b16f42d24cbd821a355a65acc0f1dbe14fa658cb65194b11f44c64af19e760f021aec49315e23c1a13cd02706ba17f413c82e91c0e039464dcd29070931de63b84549923062429d4c8799c20592641c3ff0272362a63fcd7507ba359263cc98d08f62d4a63bc09d1ea5316e04683268d8313cc11b42a985521b02617cc2f17a931266e6810b195908361068fd7014a31da617cdc707ba372a612cfa30a350a8e1518254981f146c28e805f07090aa66d882a897cf029c7ac4bd99afe315c12e8dba979b022c04d81c687af0f5c5ff402d805a2fe41ed8bf4805b0f7c016478f8b1a03f43c746af8d5e164a5e2cb3b08c224225cbcf790c4211142614b8d86f21ce25bec05d00b238a413d44b3896624ca5bcc92508f6285a587cb970ac12a3e64189289303021404882d692c32c6c78048e991d22952445c11f046d0a6614c82188ebf11ec46746ed83da09dc13f811f0ebd06664458b7903322c3a114c09f045101f605b86ec801b01f4006448b8812122a2f4c0b50bd1069e05a81a683ab02b40ea470f81f22a3a0d8c49503611aa6029870e8453024c114407b82ea1aa2030c2ab00c1003e19a800e801b01ec00644ef816613ba361c16f0d85122e0b7848a834f05bc0d344c989921342445c9611116067c4c0440f881e24ba38ac0710e29068602881a096ef26c43814b6d8f3e2e4a4c4c04d046d0cfe23d8a9c84f30d7419f827906170394185497f92fe11e423d89889287250c23d8a94963f0acc7ee4af5920211f4445430b95e60c2a4e9c5bb1f9918761af82c50c3926164c2847b1691157665c810b17e5135e4e984d687c70f8c84541d985a2090411f81d9054e1572260c1b309812a7e2468d828427163c1094a8f892a360a534ca7f153e2a9c462905914e1259e4a1847d153d254e0b78df68957127c255493d811a0b5a18ec241063a08ea1d0c3a104e924561b28ba88983124426048e994320dbc51448718b1a3e3a0c3c1871fa10aa67a48fe305523f4a220c4470882028242cc5b71bb1215623e892e878b06b41e24841899e146a2aec5b90ab920660f4851c8fb3001c13e44cd899a41aa3aac33917191d4607280248e03258423d8b048d9f168c26146b39f8a20647ee4345868a1d9230ec345193518060f687d886330c6410983530c0225c462d89710b7211ec43b8b268c030c647b88353842618045988731042618045988b4315fe2b245478b3901da28f423c8b2706a6128c77d8dff055607b431f8b6c8c03084c5a1861d12e21804564461d8c3a084c51e83190b6e2d0c57f8ac9151e0b8c59c83790d6603a44798eb316da1b3a359c21316862a3c5648379071a1874074834d1c7118761098b43159203b44b8860188f61874593431b8a6a2f62109c21306320c6c2dc86b30eaa1c043a88c250c020cb4325847d108239123a8c31904260c6c35987550ea216e443b8abe8e030c64109831b0d661d54380896b12961d444b48c7901d624a479889150b3611e4325832d12cd1d461bc85b90ea2360a380c5b91e421b6c330885510b20de4380835508fe) (ReplayFast.packedGroup 6 0x1f7451341ad8dca19ec36d86611452281c3ee8a188037010c0da8f710bee010c0da8073044e1b6c35b801b035a06e469483bf186e18fc12781ed014213546a583f3098a107c28c401b808606d403980e91c5a32540718ce1004a3acc1c282510ca630dc16589490a3e10947a88ec90776013400d81dd065613ac1ec8412836b010c16981bd036a06b4071815521120e143ef82a31bb616fc2c48cdc85a70b4c2dd8eb100850b4e02182270db61adc10980e91c5a163c26884c505c61624363873301ae0fd41fe82d3192a0624670845485c70d842fe80e919ba144414680e306c2320c00e804d01123aac77e42d386c23aac0b28efd07fa0b4a113c38f0b2e164c2bd82268547126c7dd8c50844f2a8c22d8a908087039402141c39d3e19647d4414185fe10dc333852109c9010e1138503044e0f8c0a080430d961b6c1c78bcf155e2aac0038d6d03da1b1c41f81e701ae0bca021c2a300860bac40d833e80870a8c33081c3008624e44a3893f0a0a11a441742a38c9a3bac35b83af14ed089e1f182570386050438285930db61b6437286611d4e195c33d822705460c245bc8e9f20fa0db47d482e31d6a0e741cd803303ae0a2c0598fb1029a24dc499852910a10c261fa82ff143e288c740857306110a8e518908b05320a8a113c1c30e0a164c36c8ea7140228444ff8f8508fe19a411343e385aa164c36d864d07c633242818eeb135d0f8e0a081c305aa164c372867b0db6198436c82b907c60a8c22083f720fa0db484344418386010c4998db3121d0f8e33083e305fe0fde50f899b191e288a1f1ca31065a284a15cca01142228344ff8b1f133105060e1814107c611041fb854112fe070c12b8577071e1b6475382b90ac23c0c290865308fa010c2828703090622243ac906a8ac3070c61142b9871e1b9433d86db0c9a070c15e8e870a0a197417b84170ac20e6c1ce80b3051205bc02582b9103a190c3fb87f50d21158655b8a7d12be2c0c0988edc87ef1c142c986e50cf61b6475386db0cc20a8c31085611496288c49b83f7142115862fa90751eb61582310ca41057a281c4969019143117d602189231f3e24aa220c3e30282021e00385a507ea1d3474584770cd20624220840100e22dfc29b80868883154404384408977329c35843e3828216dc1c9c0070b490a8e1f18a3082830b542fa84bb0726164c36d86b702820a8a25dc1c305aa17d42c986db0c4212ec334847f13621412310c6b7199e050461442d58aee15ec16a87048beb070c2e1c5b71e810a8e6648122838703940e182a30bee0d7c83c85a50b8635b40f68ddf12fe11f41fa87df0cd20624271871516d614ec0fb45c38ee2251c5f781ed09c61c544c9897f09961f7c3348c91086d0a8e15181c31992140c4dd42a383861c142c986db02461adc0a0c3f50282008c15184d0872727cc23e89208683110c1a08e4885ab33244dd42c388860e4c6c482d50b860c9c1f882c28ae714840fb41c381ca070a25dc4bb08f211ec48c44bb93c611f448b41c38976070c1c786db0c9a30a47758acc89770e3c36d86b7075f03fc2f741c38bee070c1c786db204e19341d784cb097611ec2b984b31e1a17bc50b45738ae633242f789b48ae717bc50244bb8ae612cc25d45ef886e19a42908f088977244c667892489670e3c36d86611b4a21fc2908958875f0e3c36d90270b76193425d847b0bde3c341c786d909660ebc522832d14390ebe1c786d91d4e1b842e683ae8967287c19684b28bdf0e3c36c8ea70bde332427189b68bdf28345028a0b194e1f5225dd0270ae617bc5f78cc90bea12ec38389128bdf24c44928707126515ce4888ccf1245070e6c481c2897724743a281c388862f7429081c309761cf22b0c19b0075070e0d981c28853090c21444e58dee2142260c78f091a1d0225fc00706d110a62908b90876f132c5c043b384863b5a0fdc42703f50c6e285831a875f1f045c487d4872716ec26042d58b720b5214ec29d183d0d8e0728fbe825b05d40964353816a17ba1a1c5211b490d061db830680f7105c03d43318f3e2e02194c081064b21c4077430b81d233d445843099446287404c8a12860f16ec2e184c30d12070e0e18536860b32ac6d6424784a23fca120c7e508a908064c2847d08f225ea0ffc76916e1047e12183b281cb0394100811e832b00a40ca40ff898a1342072c24103fe0c1408f824701fe078418480e50ea21694607805900be154420040ff85d209e42c68329064a03fc68b8ad084830c1408f824704f203ac07281cb00ba016402f8085181e1004026854d0aa60902182c11f05d2319c08f80e505d20c12176cfef05da1392182c5131c0d0a8e26282a28603148c6de42ff853241f2123c331023d05f61558cc2823f05f408f8247060a2ea2123c11f048e2bbc12882c906c6364c3a842bd96263b647a1407b819e01ea09ec3f51ca204f214cc12b0fbd091e0768ffd02fa0d0c62c817d060a3ff413c817d06860d4c15e83410532091c22d84611205091e15e8cdd04f20e341238e7904f20e3408f817d046a18f43e8429983320a645398a6918aa1c0215ec98b023d0a66637846112010a3674583f5205509ae2968f3e8473022c29f88188217042c0868109171d042e5da810b193d047e076811e845f3b6c2148518823f05f41a182990a2208e41a0827905fe)) (q (ReplayFast.packedGroup 6 0xcd433580f8888b1bb436a444188962cfc222896f01ca1102222c445166e112c59f8b41071e1b64753847d165e117c797847f08f619a4592445f88962cfc5a08cc913ba17dc248444b888a12dc59784cf11e2117c57e844b158d117e56384cf11e209e451d84b7165e0d1c22f44cf899e03a44b744cf98c612de25b8def15f912de2d984b71b5e2a3225bc4b712de217c4788b41192e111225bc5b320c6161472b80e90e1e360c7a9845709671434690449195fa0dbc563448f8afe0c547498f1a88df0b6c1b98de288bf112c6a08afc88972d040cf8d86888b039451d4441966e2d0451d8ccf13ba11040f68d9b158d1106039858f1292090c3b1865e851f0dbc0c0881d1992197428285cb016605bc147852317290aa61a3850f05511096616888e8827280c0f889b282bf057c1b443f796862bfc1b78ac887e73dbc51243f198fe2efa1e7c9c91371081e14282068793034c5d6435d9656067c57c42fb80de00b215dcbfd08da2e8a0edc1db01ca080a0dec1bd14ea05241fa82bb155a18545548ab10afa2a941ae85b915063fd41e489b901ca0f0c50782dd08e20bec29e435d87ea0aec556861515522a94558857d14ea3c8c50782dd072626e41e184711d620bec23f8ff51c690aee1ae89b901ca0aec507435d95620d7455283cf128a0fd4780842d0d922aa42658cd704a21f9c58843e383761f521e7c149037b06f47fe8a9a876715a41d98dfa8793251455880e50592283c31f8c3703da3e9453a43c583223d121e1c1f107850df60f88dc0837b11e40de8aa086bb148429181eb155106f623d81bd12890aee1c58aa4837b0aec0de80e5141e2a0c0c88ab11b0e29d215dc0e9078a1b3c1ae80ed141e038c0b280e9078a231c3f38aa506fa12f415d8189009a0e2c200808b011a26e42378aea878b0bac1ae88c71d6e03b45078aa507720d340c6838b19c226e4003816486bb0ffc1ae80e9118d0f0e0728a0e86bb04147f5810506ba03941dc834c86fb21bc076834c86bb01cc3f38b1100463de415dc105097a0aec0c6433f8e8e1af2188c44b03bd042e0858954861703bc04a8f8a8613034c0c642e39782228a0ebc1d705170a2c7d842538b1a094a15fc5bb106a08ac15f835d059d0b563e084a10fa90b4e3aa80808583132c0f084f285472cec2418b20844f3a94049808f00be016c82b8628837308ac1b083c9078606e41c3822684a70bc47c5424f9dee2352113c0a10a6e2e0c40c416185de058203ac48f07e201d207cc0e5044e03e4077424b991a2c42115c36107120f1204bc2ef041e077c6848096844f1d94192413f851a1f7c09f851281f30bc406980f880df162c10a806e83cb27840f88a3e83773e647af41b587ea1cca0d7c53f127905860fe824a827b148437d411d8f6a11e43d640ff8616117c67740f9842a2f82070c0e3039501be285837c80cf03844b04063842a3bcc07c811d0ea900b6021806f00e60d9c12b80670a82006c0a4858f01ca0b241c6802d088e18f4074834d009a2ffc70a8c7b1c760a1c0138062805b01bc0338043059218fc0f68c371e020fcc28a855f0a161a2c115822d0426349c0168ff080df019c0378447008603fc0da806700de110c00d898b01ca163c1a68227088e05842a68557009a0fe428e82e3111503fe3cf83f501fe3a6429b40ff87ea1e7c21b8477027e0e12037c06701fe010c5d48e49035e06ec03740ff81ca0a8c021801b01ca019c2c781b5027a262c1a682c1044e03fc0b0c01b071a058471d413d80ce010c0f2879f07ea04f423b8539027e0e1421b41e580ce142c00d858f036a089c072834d071a058471c41ada01a400a0b0c01b1362094c66481ac81ff1e7c09e406f8b460584200805f07e60792033c24f00860c240728067049e127400d80430292163c0da834d00de084c23080ff0b461c3c1c688bf1d6e0ffc7a98c7319722fcc0af83cf1a9d03fe12780431d8e3b1475f83ff190d01be072824f008601bc2d1815f098501be12780430b4a0b542c986db0d6e01bc844815d096e1b9c200406f897a357c58882d30046125403783fd1b1501be07f806e80cf093c021806706130d9c15c8ec71e02017c58881fd05ff133c12342b99a3a038c588812504a22522033c24f0086019c15c82eb82be3b1a15cc01b0b1e093c0da82eb0996019c222859d01ca0d341c682d51c723b842ca89b10dca332433d82b9142612cc51840678036163c021824f036a0bac2fd80e51622008c033821105fe06bc0dd854f0a763e5a17fc01b0b1e0d3412784bd0576006c16a85950dca19ec1c68e39062226c466482b885d703941a684f685c7080c0ed8f8880df100428c851f00de187a169c3f5091e1244200806f01421a041c282cb827e1f7a127c0e50086006c127858f0b7a3aca129cbe91ada1ec2127c2a30036163c0da834d0086093c3cf83f50fbe19a42de813f0b4a009464d90531fce094c21b8eb7083a2ecc3168cd4854706d4021821308c2116c185838b1139093e00d858f0b2e06d41a6824f05460e342c48363059606b46cc82bd08f2285c513900f14950b2e448899d16ee268a151c01b0db61adc2c781b5069a14441c68e3b09ae26c40d68dc0849f006c2c785970db619340da834d1992093c36382d905f1093e288838d09f106d60748042835b1b9433d86db0cc206b423c8a05142e) (ReplayFast.packedGroup 6 0x30c1e08dcd000a2f540618dbf07320a1c0b6800918ae000c06480bf1b96022404284af005204140848cad012a3d4a014c05110122f9a002c16d0012315c02880c9017e372c051802f004e3734257810d000a3d9c2ea85db1eee1a4430c837119961ba46738cf30292049c6564009817e372c05c80bd01762f546df8d3f073205b437f8dcc800b12bc08690251ecd000e05f8dcb0326315c0018405039d000e0c98c571b9a00245ea80bb1a7e02fc6e584af0192028c001814f1ecd000e0c98c57017634fc0048bd5000602fc6e58085000a00a46bf825b1b8e0754656844f0791096e0c98c57017634fc0048bd51b9a000c06480a3089a32b40b586268327021404680030116064c69f8abd1b7e00245ea80c906a6318412b825f04b635fc0ed8dba87ab10146e44353810a0234001808b032634fc55e800917aa02fc6e58c4901a6113c2268195975a06546e3419380122f540138dcd0006032405f8dcb095e3d9c2eb85df0bc61a7c06480bf1b96028c0448065087210140c940098012371c04686eb1ba1002605f8dcb080e030469f8dcd000603242f4869b0d321a0c34985e306a600241e843538172315c0608d3f0146022403283530292052c2328395828a33ca0cacdbf1afe06547f086d686a7028c04480651f02064a0e7c3fd1b91000e05f8dcb1b9e000c022c4a51b99000e6e780031b8e105462b80451a7e03660608394808b014401a80bf1b96102406480a306a6036405f8dcb081203240e78bd5018636fc1418dbb008a1a6c34185151f9e37220e7c0bf1b96102406480a31de2009c0648fa709b903666e980d91b7e031c69f8035019202fc6e5843d0a3a1b4c34d869707aa073c297848a8a3b02fc6e584090192028c2938ef107ab032434183d4887b34fc02880bf1b96102406480a306a71b0c81440d980a200d405f8dcb0812032405182890a8601f41a986990d2e34fc2f1869102f6156c06081791b8a33cc5ea8cad004e036220ac0031b8e00d46e780c9017e372c05e80bb1b7e34fc1fe8dc900ae10546e982890a860d4a20acdcf1b92015c05d8d3f02de02f46df80b917aa00d405f8dcb019210f46dd82830b9210541a9443d9b9202e45ea80bf1b9610f40ca826f84de076a0cacbd5032a35fa21ec0bf1b96102406480a30baa177c33f869f202a10f420ac4db0a8214fa001cdcf000602fc6e584090192011434d8fa7082a36fc05e80c70186315c69f8bd5004e13767b38dcc882b0a2411fcdd10606374a001c0bf1b96373c204823f18ae02e405d804517aa34fc05f8dcb0192028c1208002808b032405f8dcb014610e2001c02f0d361a5c7d386c30006011211fc0bf1b96373c20480c9047e34fc060882b17a90e565ea8027017e372c20480c90d2908fe6e7816f00a202fc6e584090192028c7658191019202fc25e8824819302fc6e5808d1b9a0f6c6e38dd1047e0324375423f817e372c6e683e117aa030c6df83db1b8e37441818dd30512102c0608d3f095e02e462b80510a86028c2268cad006205ac1114193882a3722064c0bf1b9637341f08bd5010a02540608d3f095e030c25e80c507820af46e240c58112022c0428095072902fe05f80c518ae2f540648dad0326374c0628bd5047e13746e644f199b633ca26ec3df1ba20c0c6e3423f8192064c6e980c517aa02fc62b80cb1b7e104411f44158292052c67980d509b91046630825b0a2a36ea11fcdc917a2371c0c98dd3018a032c11f854d09e214fa064c0c517aa032469f8241821a373206cc0d900ca052466d4193819636fc14480c517aa00bc05f8c57004e01440648d3f014609046e384151b9a0f7c7b385d50bae177434885e30c9205bc0b4816b1b9e33cc65684111afe414412f819288230364042844f1759090604683d9019636fc14480c517aa02fc62b802700a2032469f8dcd021a09042268cad0a3a10441fc8dc88a3b05ac0518f3c848303145ea80c91a7e373408680cb1b7e0a2401780bf18ae01440518dcf094e105c0b7905b0d5605240a58465048233ca272cf5306650fa61fa837909ca1484334851d08fe090c78d8fd910fd05f65f6817d1e210e9e1b3838f03020dbc36d86e50322198433d83a707360aac09583e9186d0d66775864b1f420b741b389490c7e090c15583590f2a04ac0c883a68a6f0db425b44f99e4a0092279c5871d1113ae1b784b689cb15fc1bc85ab0de2198414c8fc089af025473744d3870a0a320a6c14d15d912de775864b0c9a3e8433a8a851ed905365b984b7027e2c641b7814d1f8a207c328864b04861aec7538dfb09a62dba0a6c2f5029a135c4fb8b6e89af180426b414d85ea053226bc13f16320dbc26b839a829b04fc58c836f14c226447758d870c963e840a6882e89ab135426bcde10ce913567a28fdd03220aac1d3863f0256419a267c5b91d6504fe09f8991099e30545ab84d5027f0ee45b4847916ae3dc409f44d588f62642267c47d16d112de0728a6089232c740168a7288bf22cc45d9023116d112e5148a510566268a1c4c461147d0afe15f838917760f6c5de438987ba0f7c6b842bf9ac22edc1f08d6281f3009404a8e6c801f0cd40078389057e03e21c4c00f01ca007c6b780ee801f003c1c3861d0712024c02f805d197620621c4c00f071207042dd8387178d003e225833501fa070400781288897))) (q (q (ReplayFast.packedGroup 6 0x10e2008c02b1b9500160a4804717aa001469f80271b9600ac0084027806233cc0ac80051a7e011c5ea80091b9a052401380a500ca3b142f38dcf0c320ec2018c0051a7e011c5ea8027014a00240a4849d000610cc6654005808e2f5401381490012000c0aa8cf31bea001401880451b9500160db80a5005e127400184b507f2373c6e68dc9000a04b42368dc705021c9420d854e808f000401c401582d63ffc00a8612807303a4026403187d6029433740158cfe3ddc1e8801501e9004605a8003004e3202004c003008e372c6e680111b8e0024656806900622f54058806b11d603ac0748129146a25a40c884630d421a947bb85db20160fac01c871b02a501ae0088dc7008e372c0188bd5016237340048cad00d2000c00084af094a34fc6e78183017a33cc8058ee30bb60fac01c8c571afe01640ae831120d6071a018c0471b9637340088dc7001232b403480311dca34fc05a84af02d620a46e88233060636fc6e9807d08160a242e3406980620f846e88bd5045a08cc1818ee51afe36fc6e98d3f016e102c1448543095e05ac0d08c5707fa088c02b8dc8801337340238dcb000200241f08bd5022e0132004cdcd008e372c0088dc7089a373c252800311d6045c5ea8dcd008e372c1f080111b8e000c2268dcf094a23ac23181150d4a002469f40119b9a011c6e58003079a0f6c00880d3014612bc2528d3f1b9e3b9403681152112113c5ea8c570e4600146e4806b00d1004605d8dcd008e372c1ed83cd000232b4229845708fe163405f8bd51dca013469f80eb095e004451a8b33150e0dfc16d848e817f000c37e81d51dc634fc805814319e502ee6e680471b96101c1e6800300021e7c05d8cad08a6126424b80a10502004469f8ee517aa02c47ba8cf3017b055431140bb8f3e37340238dcb0002028c25784a51a7e373c0c181152112125c0e680a1070e135a051cdcd008e372c1ed800311d6118c08b86a50dfa2f52023c001008e371c20d8ebd0892142c6e840479b9a000c1ff83f918ae3724023800b010b045c75b404787f2372420683ff0876315c0238d3f006a37340008cad010a374404583df009a2f52045cd3f195a000c06f80e9025208b41198d7f1b7e1b5c2f285e11efe13bc80584f11b8902161e5800317c63f3c2768dcf0d0a119420e849b1dc6062403bd00b19e5011e6e6800307fe0fe462b8dc91dca002e5ea800587be0f2c20683eb0baa19fc1e84003800204140028d3f0016372c0018bd5189205fc844858d00ee07346048229008d01de0028d3f0016372c0018bd518920004082817f01a60bac0e2827901dd011e2fe87e08017002c0828feb008d01b60ae842304f23bba023c00b000a34fc7bc815d020a0004023817f084617dc0e3400b8016000c023cc4917a9000e08280028017001469f817f020a3d4c12980051a7e05fc0238c57020a00046e8804d00d6016c02e805f19e636ec6e4800b0292071407783ad05d2059a005cbd5004e02ac2168ca3001617946e986830606371c6178fce80d705fc7b084d680d3017c0ca4047820a0004026806901ca315c05580051a7e2f5411b8027008e175c2f18c4921123bbc2c681491f920d8a034c10500020134022cbd500570f846e64029881610246e9842b1b9d0016082824117aa000e0268001810a0224001856f00d6000462b80b900520524002810509ca0ba418540058002315c05c8bd5005e02f46df80051b9e01ac69f816f017e372c25480450812000c06480a3011240142ea85db0bbe186434f80dd03521b4c67982af0ab500a60008c57017a36fc05c8bd5000a373c0358d3f02de02fc6e584090192028c01586170c323e9c55d8dbb005200e41378d7e8053000c0008c5701722f5405e8dbf017e372c0028dcf081201ac69f816f0056186455d8dbb03ce00a406d80890116041427282e904aa01b4077402b8002315c01480bd1b7e02e40028dcf00d634fc0b780bf1b9612a400180a30112069c0d28399020a371419084e4800300146e7806b1a7e02fc6e584a908120324051805108721a6434b869d0bc6186403b81a700ca000401580270d8635fc5ea82251b7e0ab4034407780d634fc02280890292052c1ca406b808a00146e7814319e605d4001806b03ba0224045808d0702315c02880c117aa009c0638dbf017e372c0028dcf081203240c2820d0bae0a0c2f18dbb04aa095c347406b8112022c046838118ae03045ea8027018e36fc06480a31afe01ac0c24045800a119423980450292000c04480f2808b02fc6e580051b9e011403b8d3f0176315c00280d91b9d01de05f8dcb000a373c204800301460224254816f0186371403b8cad091219c430d81a502123732061c0051b9e02fc6e580c5034e0e646df80c317aa0ec46e640c5800a373c05f8dcb0952102406480a3186902ee05f8dcb000a373c20480030146022405c80bd01762f546df8d3f005e12a401480771b8a0f041cc8287034e184c0bd84bd102101de06d816f0642040c24481050ce2186c0d24029817e372c0028dcf017634fc25480b9014632b41998fff0c2e3e9c5ea80c92009001605f8dcb000a101c6e3840b047d001600280c5000500262ed9004800b023404580851b8a002462b80051a7e030455e8dbf050e00a40b9807719e500a65ea802700a203240518fd6800b37140c8800517aa) (ReplayFast.packedGroup 6 0x148415586cd10a1029e52a80c3149e23a405380c3149e132c282865d071e11fc29086db0cd2146c3308a410046090c2348356818b030c527820914a6132c29a843714821e6412180b1004628a452a88e9074e0e3c49686db026219841ab400990a21bc4330907d02ea3a7c379865b06e600247d48cb3062e02cc12480cf03ae18c431984871efe3dcc09b819701e9030e05880c309b603145298d590dca19ec36c8ea714aa28a412b87af0f6623a432e8f2f0a5a14bc0118f4512a63f72061c4db018a294c6ac86d91d4e29540618a28818b293403a8a5114aa28a40dd80c39d0a008a055c5810a4602aa058c0bf145202f452880b1149e268c52a857d0a4623a471840bf814637bc52940bd8146294c28780a31cbe294a058c0a314a602f405885830b6226a4284821a816302c45148a55017a132c0518a530a1a19b450383730afe160c280820508960e6c33b865b062a0b6436340bd816228a452a89a30a4214d4528844b1b7a1b4433d8fdd004502ee29080088163028c41e8a5281570dcc71840a7a0aa294a051ca4d005a028c526407d8b7201f2051c58f0145029652680a3814a028c52740a58f6a0eda051c4e314a5021604281f10566099c17e864d0cea0544218408583e218ea03ec33505a206e2011c7f915b201f456f802d010a2344835802305de020407e8a810c522db410b81fb174102160728ad900fa2b7c5608a1908c2165c041c6db0d6e1934601407d81ca286456c807d01062b7443c89c303e220f41a38adb1e6a0b64743858705da2b82041cad917a6021203ecad901ca2864041905515b2039450c8ab701062f4c56e8adb15c2148c21289c30b0e1fe40408007064a21c403e408381463c7441e80828147029456e8adb14de039450c85851e162adc0518ae0814b2b6456d850f01ca1a1c5708ab7143229bc051808515b9028e04c83ef0de1022e7af86b70d961ad475385230e72408c3ea80990c06151a042c0850a1e1a1c55b850f0b62039450c8a6f15c20af41c6808b138607c40be408b8a1e2b840728a190b623acc4a78c971c760d2c4684085805a2b7a041cab711a2160c53787f904122b7457082bd199a325c4e1894f000e038c03ecb1100e60494684827c808b16d415e403f807e26e2015c0e5005322b401488b700fa22c421a802b008901f60228585008a00a42d980791b5e229c45a88b711763c2c455837309be3a0c70040798b064132014c0291165011602288b8805300a445c80758b6216147304045805222ca015c02b008a22c2015c02b069d01162a0906308be143445a402b8b0a150422f88b50e22132c7fe83f519ae2c441288732805322ec01680290e2211f423c8881007222ba014c8bb116200a4457800f115601144544029805216ec23d8eb1110100a62c788ab117600a445483a7005500a645c8029115601d427188b480ef05643ef4075899617bc457847b08f222041dc88b08053224445c839700ea22d4265838f0db23a9c37085cd0db6198401485210a3607ac4548243115e3e142348bf680eb22e41c786e50cf61b6475386e10b9a224445580290a4622a445b8f851e8a203425188b0805300a46de88b680d711ec4b8406981ca28f2023ce391c660f7c5f9404586de329c282403f87862a92018c03114b21efc070802c80730b2c1c285ee806f0edc19440318f7e29642718043076e297a015c47b110100a645c8029115600ac4538da5115100ae388865d0e7a0dac23f802b08862f6c7268f070366220423d88af00ea3b04798847301420ed41618127054e0c8a015c8b108fa3dc444040299172002c45440158af21abc273401185561484668400b86de1972004c37319a100162cd864d0cea0b6c325865708ce3c445f680831bfe3bd460c8293056205e420b84a30d55000e58e8d4e8003373400180011b8e00446e583ff18ae00a46e4800b005600046e380291b92103400280111b960ffc62b8009093a000c0428ee5195a34fc0538015029601e42298495072900ae0008dc70052372420680111b960ffc62b8051006a37341ef8bd51ba2021475b8ee5011500a600883f91b9500460008dc71b9a0f6c2038009093a000c23186a10d4619fc34d8fcf00223722013c5bf097900461fe8c57015610e2000cdcd000a002424e8003000200445ea804d1dca045c65680271b9612f403484630d4206c42468f77028a01da013c01117aa00040268117000a00240138c571dca34fc01b80eb1d7e12fc7624011804e315c0088003007e00a46e58ebd0b120c1412b8363047a2f6427a805d03ce0092014c02718ae00440018dcd07c20fac2ef869f0bb6186405280050012127421c8409081610146e78dd31b921b1402f841119e636fc66580291a7d009e6e6800307fe372c0158bd501620f840d6802680570ffc6e5801100b200046e68009009a3b9408b84bd104e32b469080690be22e0418c401180060004011801f019a034c06a8cad19e605c40088c5701ea17fc34f802717aa41ac026402787fe372c6e68009093a02c41f080268023034c65680d519e605c406b80cd1b9a002424e800301ea3dfc77186170bb6332c69f8ee517aa0fac1f08dcb1ba2106c3754005800a315c1ff8001002200e45ea4011800a315c0ae8d3f02ae33cc0b48009093a000c0a48dcb016a069430b8fa700224012013c3fd07aa)) (q (ReplayFast.packedGroup 6 0x9e0a7804700b201c40138493092a0284340803d00db15b427f8144804f0ffc25e802700da115476a8589045d011e00384011d8a10040a78ebf01a603241a8851f04a20092001c161000e16940a780e902d203b405c8003021a011c1de87f0821b03b4071810c808f053c074816102d2001c05c804701c60324117831909ee14441eb410d829e001c2c486c702f60bca001c00309220e340818bf31c7205442ae810d2112353a0a8c02901ea206c28188c88007040c58e80030052239425b80f480070e3458e8e3917e6157408690890005011e00380e902c202e407680e302d2053c2678ba90206001c1c681510fe2011c74683d902f502e6772804d017205920b4c0e90b0a038c6f780ed000e0e4c2d98e1d02a22eb4606416180b6038c0ab81610b0a00945d6817482c305f40ab80e300b6001c2d2838502d216f40bf83bb02f205820b4c0e300b60e140b4825102c105a6074814f19c205547fb80e300b60e14003815704f6147c7a586e7092a05a20bfc0e300b60e14074814f19c205fc28f832b0dcd05fe00385a502fa16f40aa814f078e1c9a0bec2c901c6055c00381791636055c00380e300b609ec798814f106216942d880e90206055467083850a32152c71d8bd7117d05ee0ef82fe82f33fb413f4003871a000a0bacd090fb1052e0a580ee829f053c2b882ef05e205820b9caff07ee28f4598816b833e193a0b4c48d15d5058658d851f00ba00920a8c02519c603ba0a7c58d1c0e052c0a782c90191053e0038d931109052e00f83b710e1051673e8ebb1a4231da0a1c2850151050619f8f5e82630b6c0f887ea808f0c642488046825f3bac011412d81ca0292094cebb057d049e7e28022824b30b433a86cb1c41042607a812511960424011847d0cc6220a092c0f50b0a04942cf833b024a0e5c084802311b622f445f838d095639e2092c0f50b0a042401188db024a11fc24188cf08a241b42384125800a049446b81090046236c07a84350a1a093a092c0f50b6240b428780f48213234c084800901e904260728029101e1af432a80f50b36395c45e40778b66169403b8ffc820703941a640f591a6039446c80f50086220c3af847d0982008a07ac8db11b200a46678895005a1c64079c1611621036e5e988c2805706ec39c4009801200860038860801340dc45085b30b0a418c7858daf0a1a225c449889f1ebe1ad475380991149001600880091132001446e8279005207c413488cc8013001446e8279005223d406d8441001223cc00d838f119a1b6c6cd866103da0082004c00511ba036c1548440800b0394004802b11e623d406d84410e421c7c01480f31132082447784c7000a03d2079c00911ea095c07988cc81eb2f4c46040f38052036c22087210e3e0b741b786b31f8a207c397864f0c96090c141816901663a9c3cc88ef04d63362004c02b11e60e5c47a80db08821c7c072802903e207bc44c8d9517a6233445f852111820b742bf8cb3001233440598f831d2d00ae06d80f3005623d41c786e50cf623340c08fdd1e722072079c0e51ada00a206dc02b01b623cc47a881b1199036e06d85b51dd2226407988c1119a09e401482dd002240d423a40f391ea0c3406d85b5068e20f447780f311320d7c1628445002103ce06d883d11de09e401482db01d740d400840db91ba036c44c82b301ca00a446688f51132237406ec6b303e2004206dc8dd01ca23d4466800700522184475847d1b0e221c0c882b881b30de46d440458b66011206bc4cb025d03360188a648193132c28940c786de0eca03ecaff0566277a01dc47d12950046561801101b500862dc82cd04863db41b580c880232cec008881b1671004659d807d15f20dbc17a803b00422f4c544857f019a031c28785b10c22110c00840c780762f4c54480c71655004631280110ac5033601d85b11e81008601d85b1167601f457c836f019a25ac23e8017165623b42d284431d4a008454440cd967601f42758af880fb00ec03e82a900fa00ec2dc8b3b167215dc2c98d9b019a1b6c0f6866106f60b3203ec0d7063200ec416800f00fa313206bc0d715122cec1f486631761035e5e9803b80762be413c8a371676035c59c881b1585035e06b8a8900760cdc57c40d780762be41868213167216d406b847f01b200ec57c80d708fe09e451b8b3b08e62b0c0958379026903661518d831655035e186803b15f209e451b8b3b15864184378864d16f5031e0728a37167603a423788ec8077110459d8ac306de03640638b390cba148c01d8b34818f036456180d70b66031c5c540d781ae0366561831901b203741cb8b3b01da03a451b88ed06ba361a06ecac30632031c83140d992d6036459a858308fa2cac0638ef881b7039451b403b96760dbc06d8b390a0a197401d852109462cac063866c81b7033c06b40d99676110474286f701ca363451b40d7965620b423e896b08f22c8406ac2cb0395033e2d98ffa819b0dac59d83791512032619a83d2818f110459d836f018e27641598fdd0c5e19dc29186dd166a0e3c2868b38818f2cec0638b3901ca1ff2063c98712d611ec7fe8b20814b030c0538a53014a006c52640c3816221e4053ca55014e281c063892d0046030c52784cb145211ec0a08a40818f030c52780c514a2029c5038a55145202c43da80c704a22c42063cb91186e) (ReplayFast.packedGroup 6 0x31b439440b180ae02c405c80c901ee04b472b8712825b015c02880b100aa02e4064852501ee01e413186371d4e026439f40f780a2015429286410da23a941a586a704c636f429187e9025a21b2064c0f7025a0324396412d80a2015430240f781ee1f8c2d0871281ef2f4c7528734817302c4050805700a6014402a81970172311c0a9860f1dfe3c344318bd30fb502c624e80e50142008402b80f717a602c43de8197017103de07280a100ae1e7407b8029032e02e481b87bc81ef03941a586a70b421f2413180ab0f7902c60588ea50051028600680f7001a024c3a980210e86015c02880550ede04b42d887670a4a18dc7d080a0825b003404982f51e82008608e80c5025a008423d883a825b003408e875d0043008402b411d818a003423e84790ead043607287c881ef03943a440c5801a3ff205ec0e501890286006809300a601543a78bf70ea5015e02b800d0ed611f4810885680af0034050876a801b0034400800d01ca028c3e1400d8126043405e800d0676014c02b805118ea055c68840bd801a05a4029805700a201541c680bd01ee1de440287cd06e634646fe8c7d02b618443ff82b31c2e0a5c49a40f782d2003405e838d00a6015c028805501ee1e6c3f4836d06aa346463e866502b617ac292861110f503de00680bd071a014c02b805106de34640ab8c7c817b014c3f6882110221f3c1bc8fc10cce1bdc23c8f1b101611fc238400d80a602f423f80f7001a04743f687cf1f823f64830411d81ca003407b80bd08fe014c02a812d0f4604743ce412d82d202f423f80f7001a04b41c6832b00a604bc01187cd06e60e0c687819f06961c5a097c05300aa3c5c240857f03e21f6a096c05300aa04b43bc400d82d20394097800d0ef2028c3b9412f8fda046e05187a6801b05a40068bd302c5003607b8169001a078405e832b08fe014c08d867517a604bc3ff82b3073636dc1b58717067a13cc68381e71bd904be02980551e2e0dbc2be812f04c5046e029805100aa18e4330852517ee2f4c3ff40f782d2003405e832b10ba20843cd880501ee051433a86610c8a1f240ed83650235051642e805100aa2f4c43d82b30a4a36dc31b873f1f42039c32287c881ef20143cd882100a6014402a838d0fd20db41aa8c390cca17ac292887b0b6210bc672819f0e7e014c1a58d0e801b02f4195805300aa0034410880502c20e343f4836d19f9003605e832b00a6015400681590fda014c02a838d0f9e0de467e400d817a0cac0298055001a05841c687cd06e633f2006c47f00a6015478b836f0afa15fc67e838d031e0e441528cfb19e20c7c0068c92817b01540a280f7017a01440ab8c64825f014c02a83570cc219d47a2839b033e3c740974145817a055c05e80f7028e1614028805502a2317c1c6814518ba156422a415182ea05440ae417586e60de43f6415d8f9e0dbc3e6415180a201540a8414780a201540ab815d02ea317c0a8814682eb014402a815107190576402882100a20154634818718be0db40a887e8828f169c410880506da1fa2097c70d0e3a0acc39a40f7817a161428b8515086e051c22a40bd81ee145407b816900a6014428b815d188634d405e83fb1a5a2fc449d8d0d0a8604ba0aec0f702d207840ae805300a205d41fd8c311882129c05e417580a601440ba85b1041210bc1318edb186631142708c3a82eb10643f0415d80a601440ba8c3f017a05e40ae8ce882f3014c2538d2a817b05a40b185b1017905d607b851702d205e405e8175174e04ba0bcc5b102c605d4097c473025d05d62548175017220842418437101505d63cd843709061e0a05cc05100aa02e20b1c05300a201540ba40f782d2014c028805501ee34141fd8d0102c6340c252817590222174011878710a62fdc27e852482c705a42d884a1017b014c028805510222174011878710962fdc33285eb0a4a09944298f230179058602a805302b30cec67d4151867631720a2c05100aa0cf462e412f88f2210a086c98701260394086886081930324822412d8eea04762bf8f16821b16cc0af816302b2130c1fc86a88193143c43140b98a4a380c21840939bde024a050c47b1089024e05080930f2e014402a88010c8a19942f5826510d1024e2fb809281471b7c32240939bde21a407287c301261dac02880551002191433285eb04ca000c3cb40a181ca1f0a049c47d10ad0246049809101da00b466487cb09c6092c53140918126024466480e5126d024e072838f0db61adc1d78ccf18520284049801b199e03b40518361071e1b6475386e10b9a11e408e85fd00620b541db8a4481431d3401c40938142024c66780e5014e1ea423c8039144d024e07285770b261b647538ccf0142029423c80930f4a00e450b40a18122333c1c786d91d4e039449380a5124a024e807849f1f090246664847d025901c60828f7100e20c6c1924071820a3dc404882d1012630740388b9f06120092049c04d01822bc2048c31b05a216e42b18eb703b101c61d2850b05a216e45f28fd306c22e7c101823704320a9c7e38bcc80db11f43a4404780523bac084403d825e0292013c05d00be02440498d80803b001c5d4802700be053c003801d0b12132c363817b1d1e2bcc179401d804e0fe41fe805f029e001c76d8511071a0c6400e806d007a41ac0bc8225048d00f608184911c75)))) (q (q (q (ReplayFast.packedGroup 6 0x285406e8337144903761598f94818b021c02880e517a6280c06282dd14d503160288bd301ca095c00884131406031417b4087810e004407280511bba37bc51240c58ca21aec1be408780a202ac03a844080df3ecc742406b8a461092034cdef00a30144034821301ca048c36d806b0c9a01bc7758aca80df084c008809102461b6c35b83af029e2752035c7ab147e02945478479007228ca034c0510426003c028806b0426048c372867b08820394034806f147e28941f98a1519be0e9c4cf406f80a2084c0088083024501a6028806b04260394220801100d225cc494895b1296005440e800b085225b2034c0e508f601a409186e51ffa363455f406b80220144016805100d601bc043814f1941021e02880c5002101be028806b1ee2014400882fb01ca01bc1b3807d96fa03ca037c0e5002201443bf899f13c2276c09789cd0aee0032035c011018a0242034cffd146501460348ac9168601bc4b8805100d62bfc220836f096e277c03e80dc80df01442208ac9168601ac57f8d8d0dee3a140a683f7002e008441b847b164e1334198831880d701ac4b8847b164e09e451e8ac905ba01bc4ef8011063240d40a6858b099606d2037c06f0bee2cc2037c73100d72b2413c8a3d0772000c4ef82dd166220dc0088319206a053423c8b27191a0b2c012405180a22c9c7c38ac901ca28f403789df00a22c9c0438aff07ee12dc035408780de17dc4ef406f80de16e40288b2708f211ec59884fb12e101be0728a3d159201445938aff063200445a181f10e5e1acc7e282ab0c9611e4234806f1d4e2cc437d85b70a423f1a028c069010e277c00881f102820bd441b8ac906320b740288f7102e60b4c0104051810e277c00881f115922d0c0a085d300a22bfa0a0c97105ea021c0a0847d0b862cc20a0c9710b7211f443b8b30810f3054043412d95ce07c451040618fa6018412c8c6a824f049c052411d90a21ac420b837305b619ec32a85d107360e744338ef5016605bc09640b78afa148c26386bb0d7e370410384e6802b148c263830d0246005440b901717d2197437082070d7e17347d580d10f82101c05b811c8247053c2c985670aca0e3c09189f509a21af432a80e5029e0be44d641238282165c1c780e5028a1e3c07481231992263a0a2c14519922f120a2c389005105060a7838f0266053c2cb838f08b60502031c33900c50506008809113c104ce5b3809113e504be4df80e5159200445658ccf14290036006828e825b00345cc411d801a1be208dc00d0b810436006904681ef00347f440f5801a17ca00cc00d0031032600686ee818b031407280c9029e0792064cba9018a03240f8806f001e16dc0728329001a15dc75988730efe276c14789cc819301bc07284e3147103166b680e501920bec06240c981ca053c4cf40c599922eba05ccb91029902c62468bc28143273c6e189e28117291c4f48cc916a101b65948b550142022c03640a1814201b60588b5f00da03945258f5d15ad02c60728a4b16aa02c42d990631b5e143454e8b5905b640d41c989ec816323fc2c28b4d1bde2c340cf83ed16ba10d46f482b313da000c4bf406d96aa01b447f846108ba2d7c5a685b3014701e42c28daf1cfa34846c1406d80da2a74050c30d01420394525834b0d4e05045ac40a1805a2d7a045ca9d00db212416940618fa6018412e8d8e80a715fc3844021920e0084072802904d20422010c0530042239407282e30bee2232029c0530042239439d83b9120a11e447e805787ea0b2c64d828d172613e40f38cd680ab00340454053804223942dc80531d622232029c02111ca1cec22182d1060d013e26a810880430424010890b121a0394014836f00a612dc0274021921a008447e81a3001a04241b780e500520b7401088fd0e6e052425b88a305c61cbc7e2881f0c9e1acc23481330c96090c12280b308f23a9c3cc905b0b5e14b40a64053837e008648680f501ca00a401082e300a30a64397404f9146039401482b305c61aca010c39700420074446402186de039425b8028801b013c00680210db60e3c4368cc90219013e00680210db60e3c3cd814f009e1fa400680210db6213a027c0210db60e3c0064021809e1984010805300aa03943d18bf70f91013e17a866100ae003435b804f005a0edc7af8262804300340108593001a15dc08680a3001a15dc40240218042014436d800d003619843ed886d0ff6014c02a835a80a30034010806d00a2024e007809080a3008436d8661029e014c02880550ef219143b9832f0542076c62e8cfb1d22055c7db406d8db6198407280578cfa1eda010c7ed01ca046a006c00d0142024c062847b10150036010800d00ae03943b94057801a0084050805708fa1e1a02bc00d0042015c03687930162168438640b1801a008403687930142015c0298051032e054c3078eff1e1a2f4c3ba406d801a0284010805700a60144036870d032e054c3078eff1e1a395c3ba406d801a008402b8ea50eea0d2c353879b04c60dcc015878a801b028402b805100aa02c4006806d0a4a1904368847d1e3a098c180885c80db015c00680b1023a1684429400d8162028405c800d08fa1ca2006c0b101ca0034064806d0149032605081970162015c029805102a6183c77f8f0d08fa214c5e987d6817302c4050805100aa14942f5867908fa) (ReplayFast.packedGroup 6 0x411435380868013006447c8019001223ec02a8017206e0082004c0e500ae006401488df00aa005c0108889010a002202ac0a300aa010c02b81230db601fc61680170b1e00744e040a380fe0154059804281331b9433d86db0cc23d147ee8f391dad01fe00b80e500ae289c03f8a471c9206440368181142d01fe02a804301ca1eb400c802920d60bbc04c81ed016e29142c58217014601fa05bc0550086005403640a385de085c078409980aa010c07287ad003200a483582ef00ae289c09186d91d4e1b6c35b8c711b823abc522858b042e01b403f8251142e0dbc6fd407f81ca00640148057144e010c09186e50cf6268466f836b206501560728a4300aa048c3728d8d159d006600280a30132015c00c8b0b032e02dc56a8d8700d9006605180b718e2118400c80c5032e1eec210885b0b2a1d2c7968f2b0db61b8c16f82e10c1a173c087807f02ee054c09d84850c0d031602b8b048033118463880a3016e015c02181231e5a1b6c37186b70c1a193461684590b9e306c5c381f50032065c55a40198222044c08780c509920062062c5e50c0e1a3c0a98171027502de0728a1701ca028c02b8a270132292463884610b2a1b9433d904900d9028e04c897d18e2039423085950db61934495810502963c3449f4099802e16cc08280a2810f015c58380170b66143c6d78b0900da2c1453d81bb171a2ad203bca470a1a290c522806d0376026200bc07700ea005a03bc07716960394052805502463794011407798b211f402a89770122053c48b40178402015c61180e51852005c23e894d00da0dbc043897d00ee24fc05b846f111102de78e8979005625da03bc01708fa2534036836f0eb2053c48b80770a460edc4bc4087802e11f44a6806d201e116c002401780ae039458180a512ea008c0438017169602ce6f28122802f2d24036836f00de005c5a38f1d11ed021e07280a500ae008c4ba8b49168a2c0c549804306da2d2c00b806d11ee01bc78e8b4680ef0394495805712ba0acc1cd8cd10cea159c6d540579bde02cc0368057016e01dc04389e3199e2d1203bc05700ee039400780a4818726840488a42817b206c4e040b7829e01da02bcdef016601b424e805710362b3202bc49d00ad02ce62c8087801e01de03b8def00aa17dc62c40779bde01545a989eb01ca29240f8826915a9015e0728c2880ab010c0728a430a062a5201dc30d0076010c7fe87008077140c186803b01ca010c52e403b861a010c2bd803b01ca164c36c86e51d4e0474497847b0976290a01dc30d007603941b9904b0af614142e2847f03222f6c2c78503019900ee02183730af6164c28286d90dca3a9c33d803b1802120c25d897680770dcc82585030075014623e803b817a2d8a019cb61012227ba008c123061e0f9a002c0e500a237bc002803b00a100160198afb00ae015402880050b6600cc00885750b0e2a2c1b98f0d0c96193475386750b5a01a62fc839c8023015c02a803300d22b141b78011010e276a008c0770021021e01984b7158901de02b805100aa07c435983ed05661102034c03312da11ec7fe8b2280af0144002807900662cf202ac051006628e401dc079000b0014072803b0f560b4c01d800501ca00cc51c8c8d0f562c440a5403b80660154028803b1bde2bea01dc03300760154562403b800a014419d86a7007600440f8806900662cf44ed836f08fa12dc4b6403b80663f14326867500aa20cc01d8069167a41d4605805712d901a60198b2d00ab001482a805080770154002c05100d220f40028af711c2004400280e5144a29e457b8b011566304c196864b0b36000c4e6400581ca00ec51f8a91166611f44b9807710ce193433a80e9000a09b478c407780762ccc51f847d12e6004454881e50a6e2b2a01dc06900a201dc01d808712d203940618c971e3a0012043c03b00ee0dcc028806901ca030c0b4820913ae1104666801080770144059816900ee021c002819f00d20dcc1ce86731d4e214429086750cc2132c28d824310fe00ea059c077010e00140cf837300d20e743398ea710a2148402884cb172214346c2407780ee000c61e407780ee11044d982b301ca004450184130d6629aa043c0691e3a014203bc051041201a60198b3d15162cb4008806915f601dc23e800312d901de1b9803313b611f44b680e5147203a416d81f102d6001202acbd300a100ce019805100aa01dc036847b08f225cc4c38b3280ef014403b883900a22ccc23e8973209e015a02ac033159600cc4f080e5147e0b740754033806602dc043805101ca267c5018bd30882004443c8a2507e602ca019c0b70066039450a4033802203141bc8087088215540198054818b01d402840b780a201d405b80c508823ecc5c640c5810e26fc05b8087018a11043f7805500210316028850f0b420aa46ca80051566148471588591c2102de02880b70882259404380b7088203140288bd30552365443e85211f663362062c98300a102de0438051016e26cc80f8087016e26fc1b780b3002102de0628eb3016e0344535806f0bee29e2068cdaf00a1031602885b3000602de0a78c3c8167131c2918cd909be18bc70086f30dea02cc05b84ad0d7218ac068869f1791021e07980c50882021c0288011206a07c416c82dd14d6161c19d82ec81e7039406284410a46021c2be80511406)) (q (ReplayFast.packedGroup 6 0xd65b88035154a21ac06a403587d22b9a015c3b9162900a60728a5a803311e401e400d805a003400c800514fe00ec2c7838d14e603a4081803511c5006600680e5000a006401d802914ba1d2c23080e9121100a600c8373001a00ec072858f000a03a4081838d005600a401ac4611c7100ae258838e80330394553857714123e6c538400d8032003400d80050056118428188c4805700d4006802b0e9616ec00d8eb1128500d600d802b184e006c00c802b00122dd401a86db08f219845b3802319323f02015c01b003200340158b75006a1b6c3268eeb0e9629c201acf211ec500ae2dd8a9e803300640748ffc8033006c074800d0a06250a006c01b04f228242bd8005001a296400c85910dc2173452e802b014a10d46dc854514ae14840f58c4e805716ec7588279003628242bd80050032164436c8a5d125e11ec004832d14350066230845b005202941a280b1081d003613c801b05a216e452e8a09001a02947b88854802f11e4004400d9f8e0d0c50d40098032005c5828019002e003400480ed02d2289c1c589ce803337bc006401781ca005c52180e5002e0064502800d00564154522402b802e0064502800d17a6291c036802b002e0dbc50b401981ca005c00c8a4700da00d44d082b30afe02ec00b8019148e01b401a89a1015629141598a17023e2e4201ac019001a01b42bf8017001203945238a17006a14842918a450b0614345c881f7043a090c10281c2806b214402986f7025619ec1e287f0803301d40064017801203a400b804f006a00640cf806d03e23dec02a806f15a600345e98a6c80ab006400b8125006b013c00c806d08de015a00cc01900aa2a5400c806d001a2d142d982708033006400685b3002e07c40368069006a2f4c0068209152e131c6ea82fc806b01b400b800d0b6601a401a807900d501a6034859a80d7005c0368a9900d62a5a00cc01703e201b400c8b4905661acc0114019802e01b40f882f5001a00240a48023024e0b743258ea70cae3e845e980191525015e02a8a94802f015c00b406f85b60dcc327406788ba001200bc017072e02840368d871381005e0068067002e40dc4f4401780da019c00b89b506e62794006802b00f2279a00bc06713ca01b403789e7002e27a4015836f138101be067800c80cf00342d98eb30011013e036804f113600340338861021223e40f886b305560acc47d84430a1e3e32033c8f711f2013c44d800d03e204241b782dd0d66193c15984a311f637fc06d404f80120d9c027806c80ab01544f280578006002202ac06d00aa015c5a7857d0a4603745674057a0aa003202ac01716a100d672b800c802f2f4c006c06d002e0034037838e801b005c016807300ce015c02a8017001200344e78ccf01222454513400d80ae005c004807305f6019c2bb8055006a1e044e089e7030200344d080e7122a028201ac057002e002403982fb02461b9433d86d91d4e1b8435f86db0cc20c342bb85410292333c048891501d2285c522802903023f740058f850a5a2fa40ce804b02de0ab401a4073802e048c037c6db0c9a015c2a08055160a03945678a431f8a0b7404c40678012015c1b380e500f900d61b78ed706ae15a417382e5026e182c7b986ad01920434298803509d1015e00b80e500ae022c0728057148e015458480170012019c09186db15a6193416e82f703da0d62033c05716a200b400b405780ae005c036806701060e3a033c06d00de039402a8a27002e019c004406f80aa03945138017071e1b9433d89a105663f7450b4067874e285a02ac05500af03945218acf002e206c0364055802e01b4004801b066a015402b85bb106a19ac11582cf06d610fc4a0850480af005c072806d0122015c05e80c280af005c0a7801a80ab005c072806d001235bc3d687f30122366c3c281ed0f1100662bf837920c23f042d5807b062d005e5a9801716b600247b88ad5002e2d6c0368b0b06de00642db805513d6039452482dd03e2193c3598fc503220aac3258bdb1f8e0d24753847f0279015656a806d06de0154004401995aa01b4585836f001200644f58055896e015200ccb4b00aa2b540368b0b06de002416e81f10c9e067c0748020802f2d4c56a80170cc21adc00c89eb01ca30b4524401989b201540f682dd001201cc03689490ec6090c76b8b0a802f2b5400b89eb1822015200bc01704861b2c00c8ad500da002412880570a460534033863f01ca292416283591615019e004806d108e07b426c86b51f420edc54d83791eda019c5244057802e002403686cb00323c0428b8ad50de2211c06c8b171535005e00b81ed15aa03941348a48802f2b5437886cb00da00244a489eb002e015c06c8dbd0a8e0ff454d8b0b05560cd4030405795aa1bc4365806d002e147c06c85451b7a132c54d8b0b027e003c3ea84a1169501560728a48803301b421683f90a8a408c29081f70299005e290852301710026004805516a6002402a807f16b625f403b8019010a27ac004801700ae0072004c06d0032002400b8ea500fe021c54c807706961a9c54b806f14d9021e00b85b300ee0064138806c80d30dcc325864d1d4e19d403486b080ef0394004801700aa29247528a0500fe006403b904480ff015400485a1108e0b4c00485a1003201b400b80550eb62a6a00cc0570012005c02a8b0b0696) (ReplayFast.packedGroup 6 0x104002403187c2001200fc4650935002623b800880370fd4004401981ca01c200bc03b014a014400784790012009c00d8052801f00c4810800908f6016400c800f0b12132c39985f70039003e0189021001211ec00b804f00b216241fc83fd076e1b1c2658e8f175a003c57980250afe03bc68489d30f32303c3ec801f008e148406e804280b3016402e80312042002c004847b009e010c00b8069008e2ea41a080e5097d01a67af86b70d9600c41f19023060211fc2168bb9003d01660188ffd001211ec003801900b22ea40234059801211ec00b805d001606ec5c6814f001d014e1f4805880633ff4029402d826200c2014c2dd05b600b2005c00b00510196005812c8043002c010403f801600fa031c00b079d0176005814c80b3002c0de4057801615aa02ac00b0315014e0058c5880a3002c3e2404f80161db2023c00b1329010e005891e807b002c517403b8016288201bc00b13f500d600589f08067002c4fe403180162a82016c00b14e900ae0058802804f002c533402380162ab200fc00b12c500660058956802f002c4cb4011801626aa007c00b128900361d1860880170044011800d0032392416980110046007c00b800f00161d8440a819b1099008e0158010803f003419c80191aae142c0404011802e003c005802316ea06640e480111aa500060a180008023005c00780230392002c0cc8b75000a00441fc801f1db6009c11a82be804f005c00781c91af1007e00b800f0392007c00c4011802e003c01181c9001606645ba80190022007e2858d788023005c00780230392002c0cc8011004e00b44738eb71896005c00f800d1a7a00642a08011001e03941b485a51bce154411d831d1a9a35f40f08d45015100b600b8005002210041938fb9011a3aec1f84027802e003c01181c90016066400280190022039411a83690c7a0c9c0468128803f007c011c0e50022006400b800f0b85007e00b800f001600ec4b381ed02461b6c326800f001600642a0801701ca0bf4028892e8033003409186d91d4e1b6c3308017001e0394005801900121c0423d840f12a2013c4c74019801e002c09186e50cf6004407280191bca28ac4d28031163e297200cc00f0016048c37085cd0022271455c8ae515d236f4180852103d62b8a00bc00d0b1a00340078097002e0d9c00c8f47162100661b38ba9004e2c4200bc00d012e03941018b11001a048c37085cd001e002c02e801f00b220543c6902f181e10b42a98ea118a61534432400f81ca003409186db0c9a003c01e800d00320d842fe801708f2002400dc2cb076e134a00cc0e5001e003419a800b0036002400c80710636020457a401b801e0e5c14f40198022005c007800d0cd20fd41db82391d9e0c9a00bc79f0012003c072800d02461b6c3268018801f003c0064011829e0032005c02d029e005c008800b0036048c36d80e5066a01c43268046802f002c00d801106360202008c03700160044072801b02461b6c326846a802b11c400440118022002c00d81230db6003c27180151bc200e401140158016006c09186e10b9a151429080370a920a240078015006627e43c8847d002e00d200ac00b00360cd401b81230dc21a3418683970b16085426580010a0e082c1e680051f56191c15b80af07c90046005801b066a039401b81230dc217341868397135a00544d3858b042a000400784cb017e010c2a285490a4214ac283820b079a3eac002864708b60adc05780108087039400780bf007310d400240378016024c00d400b81ca010c0058037029200e4016812319921b6c37086e5006218e42e6867b1d420acc6de8cdf08621484205829502da02d402983011fba1e8450e80f7172209842f1824303e601942924053852a102c66487c701ea1ab42718532809f41947c2812b08fe11a423980088087010c016803901ca00c43d48a31002a0edc51640439992002e072800b137a2674059802c8017039401c802d02461b6c36c86611d4e010c4cd89ad0062002c7c280150a42269c0f584cb0012146c2348f54808700b409186db008637844e54043807200b46b681ef03ea048c372867b0db6193435b85771dd6271c3bb804f0b960e7c65781f906ee0dd429480b50085013e01c802d02461b6c32686d91d4e35b477581ef138e1ddc2bb81f50d6e0ad4157804f1e5e16a41bb85290085013e01c802d02461b6c32686e50cf635b477589c7055e0ad40f7877703ea1adc027865d073a14a40b78042809f00e401681230db619346b68eeb138e0abc15a877703de07d437085cd0d6e0ddc2d385450812010e07b82f905c2132408d4039806e013c0488039026611e400483f50c2a138c4fc4039809e024401c80230ef6005a01cc0e5009e024401c80a7133a03fc8074039809e02440168123008619342a082dd1f8a02644e8877d002f00e400b404f805a362417d8cdd012a381c7c981ca80871b6c091802c806f039402181230db61adc26884c519fe00da01ac0431242246c00a891c8057003401581c100c60202015c00d01fa163431481831bb61e7c1694029806a00a4015898d00522c5401a85bb08f621dc004402980520e5c0ff8ae7009e00245b8886b00a6038c77581350c9611a475381cb20c22a92029c04f18f100d664580351961013e1cb81ff15ce013c5b28df5025604d4014404f994a))) (q (q (ReplayFast.packedGroup 5 0x34085401b81d2002475b802b01d2001408180090006005c00d40279ea6364200dc491071a38ec288801b046e032c09082d7052e2e4200dc2c11c75005e0108541088e01347b8810309220e3471d8d9917e6155c0208e0f046e07840258df88013004c002800f000a0394001801b06c200ac00480530042002c0138db5046a17f45e5802d1b4600cc00b80290fd500b61d48d390626041c654402786c200340168e75004e17f4139402d86c209d2013c36100a60e5c010800b1cea087c2fe82350462375c6028e1903a60a140208fab0c8e00b415b400d807e002c01981f100ca0de4013400980360394002800b005639546ce80530012000c1b085fd0a2216240068e37005a00ca006ce551e7630ac0268fad0a360034360402d83e2005a00dc02b000a040c00d4025814a00b401a401f8006003a00dc38d092238da009c0e90013003c002c02b0b0a001473e80e507da37bc004845501a63d4c077808f0136022404e800316220b5c0268ebb06c60844286823a801300240158585000a39f41f684271a42015428685990b46004c0018b1117360d8c1088d091cfe0a745f5832b07fa006c0b28183003d004e2c2802b000a39f422680e501ae0462004c02b0b0a001473e85b31df212cc6c1400590be16141f68f1d00b2001c12b80df01d203942c28def005634946948b8501f6045408b80250c6a07440fe8d0904fa09dc0f183fd07fe0b1c126840310ea0024002844d00860124009802f1a56346c6758d2f09520112017c02f08da35dc73b8e0b1bd6176405682911f61012615d8c168087010c0248ba517562e742578044809300bc018805119ee34042ec80ad0515010e021802f00620144056801308da39cc0248e0880870aec00940058b0a11443dc8e4b000a39040188bf4800b00140218bf880b301642c283631e3a217c1f6834b01be34a46928025022e2fea02cc5851e3a0fb46f780df130206bc0128d09181d015602d805f011e415a028cd731ace11b4674403d81d2003a015c0e5005600f40a580511cae37bc70e8dae80a300ac01e814b029e038c6f7858d06c60cec012809501f2083c080816707560e4414d8988807b089c169403b806a0e2c052402b829e003c070800b0056015413480508023002c01d80cd0022016401e82b3004e0dbc1cd86750ce61adc3308ea7018e134202cc00f0772005a029cdef0772003a019c0630065013e7768021009e3adc5ff8e59197a12d425c8d831cba03940a583f902aa393c00a846d1a29013e72a804f17fe00c472c404f9caa3bb4010804d0182396425e8bd7000a1134723400587b60012023c3dd0009010e1ef80048083) (ReplayFast.packedGroup 3 0x332003c005007a00040028009000e007466240098056001408180010042000c216800b001200ec0278491071a14446cc8e390b12015c0188e7d17e608cc1818e3c801300e403380571b3d0006002803d000a00047b8800e800300ac002810300421504001842d09220e3471d8d990a1600042db870f09863d4c772855c8003040c71d8021001a00247f58233044231cc0008e0e80132fcc0138047013a0022006ce8d1dca2fcc02380099d7638ca001c0e5000a003c00480050056000c074801700360ee41ff83f91d6e04e400687e10bda027c20f801503d23ac41df83bd08f2018401a400d80423d4c0c681ab0742)) (q (ReplayFast.packedGroup 2 0x14440728e4902be2ea2001c005007a001400780050056001c0018f710205001e07280050006008400c800b005612441c6802500ce38e2001c0e5000200140f6800b09b21af432a82fd00210006002801f000a000c000802b01ca001c029800b001a002401281310072008a006c037007200d2004c0a50072) (ReplayFast.packedGroup 0 0x1400f8001000a00ac001801300a6040c02783630b12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28833 : (runProg 6 (evenMask 217) (s28833,get4 s28833 0) p28833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h102 h106 h107 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have good : Claims4 f s28833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4415 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z901 84),Z5314,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6849,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z3437,Z7673,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z315 7),Z4735,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5438,Z1129,Z1129⟩,⟨Z2403,Z7016,Z2403,Z2403⟩,⟨Z3644,(R Z7827 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u107 Z538 107),(R Z4883 u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u74 Z1320 74),(R (R Z5597 u100 100) u127 127),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2661,Z7338,Z2661,Z2661⟩,Z3955⟩,⟨⟨(R u71 Z739 71),(R Z5036 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1574,(R Z6727 u108 108),Z1574,Z1574⟩,⟨(R u57 Z3033 57),Z7495,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4221⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4467 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1006 84),(R Z5338 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2016 71),(R Z6876 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3498,Z7715,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z333 71),Z4781,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z5492,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2456 46),Z7195,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3725⟩,⟨⟨(R u74 Z583 74),(R Z4936 u127 127),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1379,(R (R Z5681 u100 100) u114 114),Z1379,Z1379⟩,⟨Z2825,Z7383,Z2825,Z2825⟩,(R Z4003 u100 100)⟩,⟨⟨Z778,Z5200,Z778,Z778⟩,⟨Z1633,Z6767,Z1633,Z1633⟩,⟨(R (R Z3123 u108 108) u122 122),Z7533,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,(R Z4257 u93 93)⟩⟩,⟨⟨⟨Z159,Z4631,Z159,Z159⟩,⟨(R u84 Z1022 84),Z5390,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 Z2059 102),(R Z6928 u108 108),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3534,(R Z7749 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z365 71),(R Z4801 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1215 84),(R (R Z5525 u93 93) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2504 u110 110),(R (R Z7255 u28 28) u52 52),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3787⟩,⟨⟨(R Z646 u93 93),Z4959,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1434 84),(R (R Z5706 u100 100) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2878,Z7417,Z2878,Z2878⟩,Z4054⟩,⟨⟨Z803,(R Z5227 u93 93),Z803,Z803⟩,⟨Z1653,Z6793,Z1653,Z1653⟩,⟨Z3319,Z7582,Z3319,Z3319⟩,Z4306⟩⟩,⟨⟨⟨Z247,(R Z4682 u114 114),Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),Z5410,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2262,Z6976,Z2262,Z2262⟩,⟨Z3591,Z7777,Z3591,Z3591⟩⟩,⟨⟨(R u74 Z472 74),Z4831,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u57 Z1245 57),(R (R Z5571 u93 93) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2632,(R (R Z7288 u52 52) u108 108),Z2632,Z2632⟩,Z3862⟩,⟨⟨Z692,(R Z4985 u114 114),Z692,Z692⟩,⟨(R u126 Z1542 126),(R Z5838 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2928 u118 118),Z7469,(R Z2928 u118 118),(R Z2928 u118 118)⟩,(R Z4100 u114 114)⟩,⟨⟨(R u65 Z849 65),(R (R Z5257 u100 100) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z6818,Z1836,Z1836⟩,⟨Z3372,Z7618,Z3372,Z3372⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4421 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),(R Z5321 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1986 7),Z6853,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3446,Z7679,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z320 71),Z4743,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5448 u100 100) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2423 u43 43),(R Z7025 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3651,(R Z7832 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z553,(R (R Z4893 u114 114) u127 127),Z553,Z553⟩,⟨(R u74 Z1331 74),Z5629,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2697,Z7347,Z2697,Z2697⟩,Z3974⟩,⟨⟨(R u71 Z746 71),(R Z5041 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,Z6751,Z1585,Z1585⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7506,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4487 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z5345,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2022 71),Z6882,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3505,(R Z7721 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z337 7),(R Z4785 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5501,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2463,Z7210,Z2463,Z2463⟩,Z3752⟩,⟨⟨(R Z597 u108 108),(R Z4940 u100 100),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1391,(R (R Z5686 u100 100) u127 127),Z1391,Z1391⟩,⟨Z2833,Z7387,Z2833,Z2833⟩,Z4023⟩,⟨⟨Z783,Z5205,Z783,Z783⟩,⟨Z1638,Z6773,Z1638,Z1638⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7548 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4264⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4648 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1046 u53 53),Z5395,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2081 u100 100),(R Z6942 u108 108),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3550,(R Z7754 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z369 71),(R Z4812 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1221 84),(R (R Z5530 u93 93) u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2515 57),Z7272,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3826⟩,⟨⟨Z652,(R Z4966 u93 93),Z652,Z652⟩,⟨Z1439,Z5820,Z1439,Z1439⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7430 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4059⟩,⟨⟨Z807,(R Z5233 u93 93),Z807,Z807⟩,⟨Z1658,Z6800,Z1658,Z1658⟩,⟨Z3328,(R Z7591 u28 28),Z3328,Z3328⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4687 u114 114),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1104,(R Z5418 u93 93),Z1104,Z1104⟩,⟨(R u46 Z2299 46),Z6981,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3608,Z7782,Z3608,Z3608⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4841 u100 100),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u121 Z1265 121),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2637 u52 52),Z7302,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3868⟩,⟨⟨(R u7 Z707 7),(R Z4995 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1547 u93 93),Z5845,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2946 57),(R Z7475 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4114⟩,⟨⟨(R u65 Z856 65),Z5289,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6832,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z3378,(R Z7623 u108 108),Z3378,Z3378⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4443,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z947 84),(R Z5326 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1993 7),(R Z6865 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3456,(R Z7691 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z325 71),Z4768,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5453 u100 100) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2431,(R Z7033 u108 108),Z2431,Z2431⟩,⟨Z3661,Z7841,Z3661,Z3661⟩⟩,⟨⟨(R Z571 u28 28),Z4922,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1358,Z5636,Z1358,Z1358⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7356 u28 28),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3988⟩,⟨⟨Z758,Z5049,Z758,Z758⟩,⟨(R (R Z1603 u93 93) u127 127),Z6757,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7515,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4236⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4495 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5351 u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2036,Z6917,Z2036,Z2036⟩,⟨Z3521,(R Z7729 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z341 7),Z4792,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R Z5508 u127 127),Z1196,Z1196⟩,⟨(R Z2479 u64 64),(R Z7223 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3762⟩,⟨⟨Z609,Z4947,Z609,Z609⟩,⟨(R u84 Z1422 84),(R Z5691 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2848 u53 53),(R (R Z7393 u52 52) u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4031⟩,⟨⟨Z791,Z5209,Z791,Z791⟩,⟨Z1642,Z6779,Z1642,Z1642⟩,⟨(R u126 Z3301 126),(R Z7555 u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4286⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4655,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1056 117),Z5400,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z6955 u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨Z3568,(R Z7758 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z402 1),(R Z4819 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1226 84),(R Z5561 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7276 u52 52),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3832⟩,⟨⟨(R u46 Z667 46),(R (R Z4973 u93 93) u114 114),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1464,(R Z5825 u114 114),Z1464,Z1464⟩,⟨Z2912,(R Z7447 u28 28),Z2912,Z2912⟩,(R Z4068 u93 93)⟩,⟨⟨Z811,Z5240,Z811,Z811⟩,⟨(R Z1787 u43 43),Z6805,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z3339,(R (R Z7595 u28 28) u52 52),Z3339,Z3339⟩,Z4320⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4702,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1114,(R (R Z5425 u93 93) u114 114),Z1114,Z1114⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z6990 u52 52),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3613,(R Z7787 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z493,(R Z4846 u100 100),Z493,Z493⟩,⟨(R u121 Z1277 121),(R Z5584 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2645,Z7320,Z2645,Z2645⟩,Z3882⟩,⟨⟨(R u7 Z716 7),(R Z5000 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1558,(R (R Z5862 u114 114) u127 127),Z1558,Z1558⟩,⟨(R u121 Z2962 121),(R Z7479 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4120 u127 127)⟩,⟨⟨Z882,Z5296,Z882,Z882⟩,⟨(R u102 Z1899 102),(R Z6837 u52 52),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z3386,(R Z7633 u28 28),Z3386,Z3386⟩,(R (R Z4375 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4451,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z5333 u93 93),Z969,Z969⟩,⟨(R u71 Z2007 71),Z6871,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3472,Z7700,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z329 71),(R Z4772 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5485,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2440 107),(R Z7184 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3690,(R (R Z7849 u52 52) u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u74 Z575 74),Z4930,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1368,Z5645,Z1368,Z1368⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7364,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R Z3996 u93 93)⟩,⟨⟨Z771,Z5193,Z771,Z771⟩,⟨Z1614,Z6761,Z1614,Z1614⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7522 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4512 u100 100) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1018 84),(R Z5358 u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2052 u38 38),Z6923,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3528,(R (R Z7737 u28 28) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z361 71),Z4797,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R (R Z5515 u93 93) u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2500,(R Z7248 u28 28),Z2500,Z2500⟩,Z3778⟩,⟨⟨Z623,(R Z4952 u93 93),Z623,Z623⟩,⟨(R u84 Z1428 84),(R (R Z5696 u100 100) u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u117 Z2855 117),Z7406,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4042⟩,⟨⟨Z798,Z5220,Z798,Z798⟩,⟨Z1649,Z6787,Z1649,Z1649⟩,⟨(R u126 Z3305 126),(R (R Z7562 u52 52) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4295⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4668,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5405 u114 114),Z1077,Z1077⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6965,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3574,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z424 65),(R Z4824 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R (R Z5566 u93 93) u114 114),Z1235,Z1235⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z7281 u52 52),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3858⟩,⟨⟨(R u74 Z684 74),(R (R Z4978 u93 93) u127 127),(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5831 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2924,Z7455,Z2924,Z2924⟩,Z4092⟩,⟨⟨(R u65 Z840 65),(R (R Z5252 u100 100) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6812,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z3353,Z7613,Z3353,Z3353⟩,Z4344⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4726 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1125 u118 118),(R Z5431 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6997 u28 28) u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3617,(R (R Z7792 u52 52) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R Z519 u43 43),(R Z4877 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R Z5592 u100 100) u114 114),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2651,(R Z7328 u108 108),Z2651,Z2651⟩,Z3907⟩,⟨⟨(R u7 Z723 7),Z5031,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1566,Z6717,Z1566,Z1566⟩,⟨(R u57 Z3020 57),(R (R Z7484 u52 52) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4199 u93 93)⟩,⟨⟨(R Z887 u20 20),(R Z5306 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z6843 u28 28),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨Z3425,(R Z7643 u28 28),Z3425,Z3425⟩,(R Z4396 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4416 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z915 u66 66) u114 114),(R Z5315 u100 100),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨Z1977,Z6850,Z1977,Z1977⟩,⟨Z3441,(R Z7674 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z317 7),(R Z4737 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5441,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2404,(R Z7018 u108 108),Z2404,Z2404⟩,⟨Z3645,(R (R Z7828 u52 52) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z540,Z4884,Z540,Z540⟩,⟨(R u74 Z1322 74),Z5625,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2662,(R Z7339 u108 108),Z2662,Z2662⟩,Z3963⟩,⟨⟨(R u71 Z740 71),Z5037,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1577,(R Z6729 u52 52),Z1577,Z1577⟩,⟨(R u121 Z3046 121),(R Z7497 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4468 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1007 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2018 71),(R Z6878 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3500,(R Z7716 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z334,Z4782,Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5493 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2458 46),Z7196,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3727⟩,⟨⟨(R u74 Z584 74),Z4937,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1388,(R Z5682 u100 100),Z1388,Z1388⟩,⟨Z2830,(R Z7384 u108 108),Z2830,Z2830⟩,(R Z4004 u100 100)⟩,⟨⟨Z779,Z5201,Z779,Z779⟩,⟨Z1634,(R Z6769 u28 28),Z1634,Z1634⟩,⟨(R u126 Z3203 126),Z7534,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4639,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1023,(R Z5391 u114 114),Z1023,Z1023⟩,⟨(R u102 Z2070 102),Z6929,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3545,(R (R Z7750 u28 28) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z366 71),Z4805,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1217,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1217,Z1217⟩,⟨(R (R Z2506 u108 108) u110 110),Z7259,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3789⟩,⟨⟨Z647,(R Z4960 u114 114),Z647,Z647⟩,⟨(R u84 Z1435 84),(R (R Z5707 u100 100) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2888,(R Z7419 u108 108),Z2888,Z2888⟩,Z4055⟩,⟨⟨Z804,(R Z5228 u93 93),Z804,Z804⟩,⟨Z1654,Z6794,Z1654,Z1654⟩,⟨Z3321,(R Z7584 u108 108),Z3321,Z3321⟩,Z4307⟩⟩,⟨⟨⟨Z268,(R Z4683 u114 114),Z268,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5411 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z6978 u108 108),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨Z3593,(R Z7778 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z4832 u114 114),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R u57 Z1248 57),(R (R Z5572 u93 93) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2633,(R Z7289 u108 108),Z2633,Z2633⟩,Z3863⟩,⟨⟨(R u74 Z695 74),Z4989,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u126 Z1544 126),(R Z5840 u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2930 u118 118),(R Z7470 u108 108),(R Z2930 u118 118),(R Z2930 u118 118)⟩,Z4102⟩,⟨⟨(R u65 Z851 65),Z5285,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z6819 u28 28),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z3373,(R Z7619 u108 108),Z3373,Z3373⟩,Z4359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4439,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z942 u20 20),Z5322,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1987 7),(R Z6854 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3447,(R Z7682 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z321 71),(R Z4745 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5449 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2426 u43 43),(R Z7027 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3653,(R Z7833 u108 108),Z3653,Z3653⟩⟩,⟨⟨Z555,Z4901,Z555,Z555⟩,⟨(R Z1336 u122 122),Z5630,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u84 Z2699 84),(R Z7349 u108 108),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3976⟩,⟨⟨(R u71 Z748 71),(R Z5042 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u93 93),Z6753,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z3059 121),(R Z7508 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4490 u100 100) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1011 84),(R Z5346 u114 114),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2023 71),(R Z6907 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3506,(R Z7723 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z338 7),Z4786,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5502 u127 127),Z1182,Z1182⟩,⟨(R u46 Z2467 46),(R Z7211 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3754⟩,⟨⟨Z599,Z4944,Z599,Z599⟩,⟨Z1392,(R (R Z5687 u100 100) u114 114),Z1392,Z1392⟩,⟨Z2834,(R Z7388 u108 108),Z2834,Z2834⟩,Z4024⟩,⟨⟨Z784,Z5206,Z784,Z784⟩,⟨Z1639,Z6774,Z1639,Z1639⟩,⟨(R (R Z3233 u61 61) u64 64),Z7552,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4651 u114 114),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1047 u53 53),(R Z5396 u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u107 Z2232 107),(R Z6944 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3563,(R (R Z7755 u28 28) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z370 71),(R Z4813 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1222,Z1222⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7273,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3827⟩,⟨⟨Z654,(R (R Z4967 u93 93) u100 100),Z654,Z654⟩,⟨(R u84 Z1440 84),Z5821,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2909,Z7438,Z2909,Z2909⟩,Z4060⟩,⟨⟨Z808,(R (R Z5234 u93 93) u127 127),Z808,Z808⟩,⟨(R u1 Z1672 1),Z6801,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z3333,(R Z7592 u28 28),Z3333,Z3333⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4688 u114 114),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1105,(R (R Z5419 u93 93) u100 100),Z1105,Z1105⟩,⟨(R u46 Z2304 46),(R Z6982 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3609,(R Z7783 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z4842 u100 100),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u121 Z1270 121),(R Z5578 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2640,(R Z7303 u108 108),Z2640,Z2640⟩,Z3875⟩,⟨⟨(R u7 Z710 7),(R (R Z4996 u100 100) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R Z5846 u127 127),Z1553,Z1553⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7476,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4115⟩,⟨⟨Z859,Z5290,Z859,Z859⟩,⟨(R (R Z1894 u38 38) u53 53),Z6833,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z3382,(R Z7627 u108 108),Z3382,Z3382⟩,(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4444,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),(R Z5327 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1995 7),(R Z6867 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3469,(R (R Z7693 u28 28) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z326 71),Z4769,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z5481,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2432 107),Z7176,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3663,(R Z7843 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4923 u93 93),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1359,(R Z5637 u127 127),Z1359,Z1359⟩,⟨(R u117 Z2758 117),(R (R Z7358 u28 28) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3991⟩,⟨⟨Z761,(R Z5050 u127 127),Z761,Z761⟩,⟨(R Z1604 u127 127),Z6758,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7516,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4496 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5355 u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2038,Z6919,Z2038,Z2038⟩,⟨Z3522,(R Z7734 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z342 7),(R Z4793 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R (R Z5509 u93 93) u100 100),Z1197,Z1197⟩,⟨Z2488,Z7232,Z2488,Z2488⟩,Z3763⟩,⟨⟨Z615,Z4949,Z615,Z615⟩,⟨Z1424,(R (R Z5692 u100 100) u127 127),Z1424,Z1424⟩,⟨(R Z2851 u53 53),(R Z7394 u108 108),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4038⟩,⟨⟨Z794,(R Z5210 u100 100),Z794,Z794⟩,⟨Z1643,(R Z6783 u28 28),Z1643,Z1643⟩,⟨(R u126 Z3302 126),(R Z7557 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4287⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4663,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1062 117),Z5401,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z6957 u52 52),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,⟨Z3569,(R (R Z7759 u28 28) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4820 u93 93) u114 114),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1227 84),(R Z5563 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7278,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4974 u93 93),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5826 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2914,(R (R Z7449 u28 28) u108 108),Z2914,Z2914⟩,Z4071⟩,⟨⟨(R u1 Z814 1),(R Z5246 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z6806,Z1788,Z1788⟩,⟨Z3341,(R Z7596 u28 28),Z3341,Z3341⟩,Z4340⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4703,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1116,(R Z5426 u93 93),Z1116,Z1116⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z6992 u28 28),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3614,Z7788,Z3614,Z3614⟩⟩,⟨⟨Z514,(R Z4847 u100 100),Z514,Z514⟩,⟨(R Z1282 u93 93),(R (R Z5586 u93 93) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2646,(R Z7322 u28 28),Z2646,Z2646⟩,Z3883⟩,⟨⟨(R u7 Z719 7),(R (R Z5001 u100 100) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1560,(R Z5868 u127 127),Z1560,Z1560⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7480,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,Z4191⟩,⟨⟨Z883,(R Z5297 u127 127),Z883,Z883⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6839 u28 28),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z3388,Z7637,Z3388,Z3388⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1001 84),(R (R Z5334 u93 93) u114 114),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2010 71),(R Z6872 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3475,(R Z7703 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z330 71),Z4776,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z5486,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2451 u127 127),Z7188,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3691,(R (R Z7851 u52 52) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z577,Z4932,Z577,Z577⟩,⟨Z1369,(R Z5646 u127 127),Z1369,Z1369⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7366 u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3998⟩,⟨⟨Z774,(R Z5194 u93 93),Z774,Z774⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6762 u52 52),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z3119 u122 122),(R Z7525 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4623,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1019 84),(R Z5360 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2054 u38 38),Z6925,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3530,(R (R Z7739 u28 28) u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z362 71),(R Z4798 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),(R Z5516 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7251 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3780⟩,⟨⟨Z625,Z4953,Z625,Z625⟩,⟨(R u84 Z1429 84),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u117 Z2863 117),(R Z7407 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4044⟩,⟨⟨Z799,(R Z5221 u127 127),Z799,Z799⟩,⟨Z1650,Z6788,Z1650,Z1650⟩,⟨(R u126 Z3306 126),(R Z7568 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4302⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5406 u114 114),Z1079,Z1079⟩,⟨Z2259,(R Z6967 u108 108),Z2259,Z2259⟩,⟨Z3575,(R (R Z7765 u28 28) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4825 u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5567 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2613,Z7282,Z2613,Z2613⟩,Z3859⟩,⟨⟨Z686,(R Z4979 u100 100),Z686,Z686⟩,⟨(R Z1473 u61 61),Z5835,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2925 u118 118),(R Z7457 u108 108),(R Z2925 u118 118),(R Z2925 u118 118)⟩,Z4093⟩,⟨⟨(R u65 Z843 65),(R Z5253 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,Z6813,Z1823,Z1823⟩,⟨Z3355,(R Z7614 u108 108),Z3355,Z3355⟩,(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4727 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1126 u118 118),Z5435,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3619,(R Z7796 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u107 Z526 107),Z4880,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5593 u100 100),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2655,(R Z7333 u28 28),Z2655,Z2655⟩,Z3915⟩,⟨⟨(R u7 Z725 7),Z5033,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1568,Z6719,Z1568,Z1568⟩,⟨(R u57 Z3022 57),(R Z7485 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4200 u93 93)⟩,⟨⟨(R Z888 u20 20),Z5310,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1954 102),(R (R Z6844 u28 28) u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3427,(R Z7646 u28 28),Z3427,Z3427⟩,(R (R Z4399 u93 93) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4419 u93 93) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z5319,Z917,Z917⟩,⟨(R u7 Z1981 7),Z6851,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3443,Z7675,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z318 71),Z4738,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5442 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2409,Z7022,Z2409,Z2409⟩,⟨Z3647,(R Z7829 u108 108),Z3647,Z3647⟩⟩,⟨⟨Z546,Z4887,Z546,Z546⟩,⟨(R u74 Z1326 74),(R Z5626 u114 114),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2664,Z7340,Z2664,Z2664⟩,Z3967⟩,⟨⟨(R u71 Z742 71),Z5039,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1579,Z6748,Z1579,Z1579⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7502 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4224⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4485 u100 100),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u84 Z1008 84),(R Z5340 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),(R (R Z6879 u52 52) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3501,(R Z7719 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z335 7),(R Z4783 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5497 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2459,(R Z7198 u108 108),Z2459,Z2459⟩,Z3729⟩,⟨⟨(R u74 Z586 74),(R Z4938 u93 93),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1389,(R Z5684 u100 100),Z1389,Z1389⟩,⟨Z2831,Z7385,Z2831,Z2831⟩,Z4020⟩,⟨⟨Z780,(R Z5202 u114 114),Z780,Z780⟩,⟨Z1635,Z6770,Z1635,Z1635⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z7546,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨Z163,Z4643,Z163,Z163⟩,⟨Z1025,Z5392,Z1025,Z1025⟩,⟨(R u102 Z2071 102),Z6931,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3546,(R Z7751 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z367 71),(R Z4807 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1219 84),(R (R Z5527 u93 93) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2507,(R Z7261 u108 108),Z2507,Z2507⟩,Z3823⟩,⟨⟨(R Z649 u93 93),Z4964,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u84 Z1437 84),(R Z5817 u114 114),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7425,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4056⟩,⟨⟨Z805,(R (R Z5229 u93 93) u114 114),Z805,Z805⟩,⟨Z1655,Z6795,Z1655,Z1655⟩,⟨Z3322,(R Z7588 u28 28),Z3322,Z3322⟩,Z4308⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4684 u114 114),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5415,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2295,Z6979,Z2295,Z2295⟩,⟨Z3594,Z7779,Z3594,Z3594⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4836,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u57 Z1253 57),(R (R Z5574 u93 93) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2634 u52 52),Z7298,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3864⟩,⟨⟨(R Z702 u110 110),(R Z4990 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1545 126),(R Z5841 u114 114),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2939 57),(R Z7472 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4103⟩,⟨⟨(R u65 Z853 65),(R Z5286 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1841 u34 34) u52 52),Z6822,(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨Z3375,Z7620,Z3375,Z3375⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4440,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,Z5324,Z943,Z943⟩,⟨(R u7 Z1990 7),Z6863,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3452,(R (R Z7683 u52 52) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z322 71),Z4749,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5451 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2428 107),(R Z7031 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3656,(R Z7835 u52 52),Z3656,Z3656⟩⟩,⟨⟨Z564,(R Z4903 u127 127),Z564,Z564⟩,⟨Z1341,(R Z5631 u127 127),Z1341,Z1341⟩,⟨(R u84 Z2701 84),Z7350,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3983⟩,⟨⟨(R u71 Z749 71),(R Z5045 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6754 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7510 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z4492 u100 100) u114 114),Z88,Z88⟩,⟨(R u84 Z1012 84),Z5347,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2030,Z6911,Z2030,Z2030⟩,⟨Z3517,(R Z7727 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z339 7),(R Z4787 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,Z5506,Z1184,Z1184⟩,⟨(R u46 Z2469 46),(R Z7217 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3756⟩,⟨⟨Z602,Z4945,Z602,Z602⟩,⟨Z1393,(R Z5688 u100 100),Z1393,Z1393⟩,⟨Z2842,Z7389,Z2842,Z2842⟩,(R Z4027 u114 114)⟩,⟨⟨Z787,(R Z5207 u127 127),Z787,Z787⟩,⟨Z1640,(R Z6775 u108 108),Z1640,Z1640⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7553 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4284⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4652 u114 114),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R Z1049 u53 53),(R Z5397 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u107 Z2233 107),(R Z6949 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3564,(R Z7756 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z387,(R (R Z4814 u93 93) u100 100),Z387,Z387⟩,⟨Z1223,(R Z5559 u93 93),Z1223,Z1223⟩,⟨(R u121 Z2548 121),(R Z7274 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3829⟩,⟨⟨(R u46 Z656 46),(R Z4971 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1443,(R Z5822 u127 127),Z1443,Z1443⟩,⟨Z2910,(R Z7442 u52 52),Z2910,Z2910⟩,Z4064⟩,⟨⟨Z809,(R Z5235 u100 100),Z809,Z809⟩,⟨Z1765,(R Z6802 u108 108),Z1765,Z1765⟩,⟨Z3335,(R (R Z7593 u28 28) u108 108),Z3335,Z3335⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨Z287,(R (R Z4691 u114 114) u127 127),Z287,Z287⟩,⟨Z1107,(R Z5423 u93 93),Z1107,Z1107⟩,⟨Z2310,Z6986,Z2310,Z2310⟩,⟨Z3610,Z7784,Z3610,Z3610⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R (R Z4843 u100 100) u114 114),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R u121 Z1271 121),(R Z5579 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2642,(R Z7310 u28 28),Z2642,Z2642⟩,Z3880⟩,⟨⟨(R u7 Z713 7),(R Z4997 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,(R Z5852 u127 127),Z1554,Z1554⟩,⟨(R u121 Z2955 121),(R Z7477 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4116⟩,⟨⟨Z864,(R Z5291 u127 127),Z864,Z864⟩,⟨(R (R Z1895 u38 38) u53 53),Z6834,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z3384,(R (R Z7628 u52 52) u108 108),Z3384,Z3384⟩,(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4448 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),(R (R Z5328 u93 93) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1996 7),Z6869,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3470,(R (R Z7695 u28 28) u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z327 71),(R Z4770 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z5482 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2434 107),(R Z7178 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3668,(R (R Z7844 u52 52) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u74 Z573 74),(R Z4925 u100 100),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R Z1363 u28 28),(R Z5641 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u117 Z2761 117),(R (R Z7360 u28 28) u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z3994 u93 93)⟩,⟨⟨Z765,Z5054,Z765,Z765⟩,⟨(R (R Z1605 u93 93) u127 127),Z6759,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7518 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4506 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5356 u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2047,Z6920,Z2047,Z2047⟩,⟨Z3524,(R Z7735 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z343 7),Z4794,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,(R Z5513 u93 93),Z1202,Z1202⟩,⟨Z2489,Z7242,Z2489,Z2489⟩,Z3775⟩,⟨⟨Z620,Z4950,Z620,Z620⟩,⟨(R u84 Z1425 84),(R (R Z5693 u100 100) u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u117 Z2852 117),Z7396,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4039⟩,⟨⟨Z796,Z5214,Z796,Z796⟩,⟨Z1644,Z6784,Z1644,Z1644⟩,⟨(R u126 Z3303 126),(R Z7559 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4288⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4666,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5402 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),Z6959,(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨Z3570,(R (R Z7761 u28 28) u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4821 u93 93),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1228,(R Z5564 u93 93),Z1228,Z1228⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),(R Z7279 u108 108),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,Z3841⟩,⟨⟨(R u74 Z679 74),(R Z4976 u93 93),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5827 u114 114) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2921,(R Z7450 u28 28),Z2921,Z2921⟩,Z4072⟩,⟨⟨(R u1 Z817 1),(R Z5250 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),(R Z6808 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z3351,Z7599,Z3351,Z3351⟩,Z4342⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4707 u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1119,(R Z5429 u93 93),Z1119,Z1119⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6995 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3615,(R Z7789 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4848 u100 100) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1288,(R Z5590 u100 100),Z1288,Z1288⟩,⟨Z2647,Z7326,Z2647,Z2647⟩,Z3884⟩,⟨⟨(R u7 Z720 7),Z5029,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1562,Z6714,Z1562,Z1562⟩,⟨Z3018,(R Z7481 u52 52),Z3018,Z3018⟩,Z4195⟩,⟨⟨Z884,(R (R Z5302 u114 114) u127 127),Z884,Z884⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6841 u28 28),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z3390,(R Z7639 u108 108),Z3390,Z3390⟩,(R Z4393 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1002 84),(R Z5335 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2012 71),Z6873,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3489,Z7713,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z331 71),Z4777,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5487 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2454,(R Z7192 u28 28),Z2454,Z2454⟩,Z3692⟩,⟨⟨Z578,Z4934,Z578,Z578⟩,⟨Z1372,(R Z5652 u127 127),Z1372,Z1372⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7367,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3999⟩,⟨⟨Z775,Z5195,Z775,Z775⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6764,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7526 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,Z4255⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4624,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1020 84),(R Z5361 u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2055,Z6926,Z2055,Z2055⟩,⟨Z3531,(R Z7740 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z363 71),(R Z4799 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),(R Z5519 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z7253 u28 28) u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3783⟩,⟨⟨Z629,(R Z4954 u100 100),Z629,Z629⟩,⟨Z1430,(R (R Z5701 u100 100) u127 127),Z1430,Z1430⟩,⟨(R u117 Z2864 117),(R Z7409 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4046 u127 127)⟩,⟨⟨Z800,(R Z5222 u93 93),Z800,Z800⟩,⟨Z1651,(R Z6789 u108 108),Z1651,Z1651⟩,⟨(R Z3315 u127 127),Z7572,(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z4303⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R Z5407 u114 114) u127 127),Z1082,Z1082⟩,⟨Z2260,(R Z6972 u28 28),Z2260,Z2260⟩,⟨Z3579,(R (R Z7766 u28 28) u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z430 65),(R Z4826 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5569 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2625,(R Z7283 u108 108),Z2625,Z2625⟩,Z3860⟩,⟨⟨(R u74 Z689 74),Z4983,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u126 Z1539 126),(R Z5836 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2926 u118 118),(R Z7459 u52 52),(R Z2926 u118 118),(R Z2926 u118 118)⟩,Z4095⟩,⟨⟨(R u65 Z845 65),(R Z5255 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z6814 u108 108),Z1825,Z1825⟩,⟨Z3357,Z7615,Z3357,Z3357⟩,Z4350⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4730 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u118 118),Z5436,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7003,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3620,(R Z7823 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u107 Z529 107),Z4881,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z5595 u100 100),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2656,Z7334,Z2656,Z2656⟩,Z3923⟩,⟨⟨(R u71 Z733 71),Z5034,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1569,Z6724,Z1569,Z1569⟩,⟨(R u57 Z3029 57),(R Z7488 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4204⟩,⟨⟨(R u84 Z891 84),(R Z5312 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6845 u28 28),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨Z3428,Z7654,Z3428,Z3428⟩,(R Z4403 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4420 u93 93) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),Z5320,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6852 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3445,(R Z7676 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z319 71),(R Z4739 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5447 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2415,(R Z7023 u108 108),Z2415,Z2415⟩,⟨Z3649,(R Z7830 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z551,(R Z4892 u114 114),Z551,Z551⟩,⟨(R u74 Z1328 74),Z5627,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2665,(R Z7343 u28 28),Z2665,Z2665⟩,(R Z3971 u127 127)⟩,⟨⟨(R u71 Z745 71),Z5040,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1584,Z6750,Z1584,Z1584⟩,⟨(R u121 Z3048 121),Z7505,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4486 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1009 84),Z5344,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2021 71),(R Z6880 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3503,Z7720,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z336 7),Z4784,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5498 u114 114) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2461,Z7209,Z2461,Z2461⟩,Z3750⟩,⟨⟨Z589,Z4939,Z589,Z589⟩,⟨Z1390,(R Z5685 u100 100),Z1390,Z1390⟩,⟨Z2832,(R Z7386 u52 52),Z2832,Z2832⟩,Z4022⟩,⟨⟨Z782,Z5203,Z782,Z782⟩,⟨Z1637,Z6772,Z1637,Z1637⟩,⟨Z3231,Z7547,Z3231,Z3231⟩,Z4263⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4644,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1044,Z5394,Z1044,Z1044⟩,⟨(R u102 Z2072 102),Z6940,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3547,(R (R Z7752 u28 28) u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z368 71),Z4811,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),(R (R Z5529 u93 93) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2509 57),(R Z7263 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3824⟩,⟨⟨(R Z651 u93 93),(R Z4965 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1438 84),Z5818,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7428,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4058⟩,⟨⟨Z806,(R Z5232 u93 93),Z806,Z806⟩,⟨Z1657,Z6799,Z1657,Z1657⟩,⟨Z3326,(R Z7590 u28 28),Z3326,Z3326⟩,(R Z4309 u127 127)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4686 u114 114),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5417 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z2296 46),(R Z6980 u52 52),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3596,(R Z7780 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u74 Z478 74),(R Z4837 u127 127),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u57 Z1254 57),(R (R Z5575 u93 93) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2635 u52 52),Z7301,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3866⟩,⟨⟨Z705,(R Z4994 u100 100),Z705,Z705⟩,⟨(R u126 Z1546 126),(R (R Z5842 u114 114) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2941 57),Z7474,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4111⟩,⟨⟨(R u65 Z854 65),Z5287,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1843 u52 52),Z6823,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3376,(R Z7621 u52 52),Z3376,Z3376⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4442,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),Z5325,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1992 7),Z6864,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3454,(R Z7688 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z324 71),(R Z4750 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5452 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2429,(R (R Z7032 u52 52) u108 108),Z2429,Z2429⟩,⟨Z3658,(R (R Z7838 u52 52) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4921,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1355,(R Z5632 u114 114),Z1355,Z1355⟩,⟨(R u84 Z2710 84),(R Z7353 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3986⟩,⟨⟨(R u71 Z751 71),(R (R Z5046 u114 114) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6755,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z3071,(R Z7512 u28 28),Z3071,Z3071⟩,Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1013 84),Z5350,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2035,(R Z6913 u108 108),Z2035,Z2035⟩,⟨Z3519,(R (R Z7728 u52 52) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z340 7),Z4791,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,(R Z5507 u127 127),Z1191,Z1191⟩,⟨Z2472,Z7221,Z2472,Z2472⟩,Z3757⟩,⟨⟨Z605,(R Z4946 u114 114),Z605,Z605⟩,⟨Z1421,(R Z5690 u100 100),Z1421,Z1421⟩,⟨Z2843,(R Z7392 u108 108),Z2843,Z2843⟩,Z4030⟩,⟨⟨Z788,(R Z5208 u93 93),Z788,Z788⟩,⟨Z1641,(R Z6777 u52 52),Z1641,Z1641⟩,⟨(R (R Z3235 u61 61) u64 64),Z7554,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4285⟩⟩,⟨⟨⟨Z194,Z4654,Z194,Z194⟩,⟨(R u117 Z1053 117),Z5398,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u107 Z2234 107),Z6953,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3566,(R (R Z7757 u28 28) u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z398 1),(R Z4818 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),(R (R Z5560 u93 93) u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7275,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3830⟩,⟨⟨(R u46 Z661 46),(R Z4972 u93 93),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1461,(R Z5823 u114 114),Z1461,Z1461⟩,⟨Z2911,(R Z7444 u28 28),Z2911,Z2911⟩,(R Z4067 u93 93)⟩,⟨⟨Z810,Z5239,Z810,Z810⟩,⟨Z1771,(R Z6804 u52 52),Z1771,Z1771⟩,⟨Z3337,(R Z7594 u28 28),Z3337,Z3337⟩,Z4319⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4699,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1108,(R Z5424 u93 93),Z1108,Z1108⟩,⟨Z2336,(R Z6988 u108 108),Z2336,Z2336⟩,⟨Z3611,(R Z7785 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u74 (R Z487 u66 66) 74),(R Z4844 u100 100),(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨(R u121 Z1276 121),(R (R Z5580 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2644,Z7314,Z2644,Z2644⟩,Z3881⟩,⟨⟨(R u7 Z714 7),(R Z4999 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1557,(R Z5855 u114 114),Z1557,Z1557⟩,⟨(R u121 Z2957 121),Z7478,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4119 u127 127)⟩,⟨⟨Z873,Z5293,Z873,Z873⟩,⟨(R Z1897 u53 53),(R Z6835 u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3385,(R Z7629 u108 108),Z3385,Z3385⟩,(R (R Z4373 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4450,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5332 u93 93),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z6870 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3471,Z7699,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z328 71),Z4771,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z5483,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2438 107),Z7182,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3689,(R Z7845 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u74 Z574 74),Z4929,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1364 u28 28),(R (R Z5642 u114 114) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u117 Z2764 117),(R Z7361 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z3995 u93 93)⟩,⟨⟨Z770,(R Z5056 u127 127),Z770,Z770⟩,⟨Z1606,(R Z6760 u108 108),Z1606,Z1606⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7520 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4508 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5357 u100 100) u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2048,(R Z6922 u28 28),Z2048,Z2048⟩,⟨Z3527,(R Z7736 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z344 7),Z4796,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R Z5514 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2490,(R Z7244 u108 108),Z2490,Z2490⟩,Z3776⟩,⟨⟨Z621,(R Z4951 u127 127),Z621,Z621⟩,⟨Z1427,(R (R Z5695 u100 100) u114 114),Z1427,Z1427⟩,⟨(R u117 Z2854 117),Z7405,(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4041⟩,⟨⟨Z797,Z5217,Z797,Z797⟩,⟨Z1646,Z6786,Z1646,Z1646⟩,⟨(R u126 Z3304 126),(R Z7561 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4667,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5403 u114 114),Z1076,Z1076⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R Z6961 u28 28),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,⟨Z3572,(R (R Z7763 u28 28) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4823 u93 93),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1232,(R (R Z5565 u93 93) u127 127),Z1232,Z1232⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z7280,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3854⟩,⟨⟨(R u74 Z683 74),(R Z4977 u93 93),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5830,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2923,(R (R Z7451 u28 28) u52 52),Z2923,Z2923⟩,Z4091⟩,⟨⟨(R u1 Z823 1),(R Z5251 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),Z6811,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z3352,Z7600,Z3352,Z3352⟩,Z4343⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4722,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1124 u118 118),(R (R Z5430 u93 93) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z6996 u28 28),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3616,(R Z7791 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z518 u43 43),Z4876,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5591 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2649,Z7327,Z2649,Z2649⟩,Z3886⟩,⟨⟨(R u7 Z722 7),(R Z5030 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1563,Z6716,Z1563,Z1563⟩,⟨(R u57 Z3019 57),(R Z7483 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4197 u93 93)⟩,⟨⟨(R Z885 u20 20),Z5305,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1911 117),(R Z6842 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3422,(R Z7641 u52 52),Z3422,Z3422⟩,(R Z4395 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4466 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1005 84),(R Z5337 u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2013 71),(R Z6874 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3491,(R Z7714 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z332 71),Z4779,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5488 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2455 46),Z7193,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3696⟩,⟨⟨Z580,Z4935,Z580,Z580⟩,⟨Z1373,(R Z5680 u100 100),Z1373,Z1373⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7379 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4001 u100 100)⟩,⟨⟨Z777,(R Z5196 u100 100),Z777,Z777⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6765,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7527 u28 28) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,Z4256⟩⟩,⟨⟨⟨Z141,(R Z4628 u114 114),Z141,Z141⟩,⟨(R u84 Z1021 84),(R (R Z5362 u100 100) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z2058 102),Z6927,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3533,(R Z7748 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z364 71),Z4800,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),(R (R Z5524 u93 93) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7254 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3784⟩,⟨⟨Z632,Z4958,Z632,Z632⟩,⟨(R u84 Z1431 84),(R Z5705 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2876 u127 127),(R Z7413 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4047 u127 127)⟩,⟨⟨Z802,(R (R Z5223 u93 93) u100 100),Z802,Z802⟩,⟨Z1652,(R Z6791 u52 52),Z1652,Z1652⟩,⟨Z3318,(R Z7578 u28 28),Z3318,Z3318⟩,Z4304⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4675 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z5409,Z1088,Z1088⟩,⟨Z2261,Z6973,Z2261,Z2261⟩,⟨Z3589,Z7776,Z3589,Z3589⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4830,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u57 Z1244 57),(R Z5570 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2630,(R Z7287 u108 108),Z2630,Z2630⟩,Z3861⟩,⟨⟨(R u74 Z690 74),Z4984,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R u126 Z1541 126),(R Z5837 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2927 u118 118),Z7468,(R Z2927 u118 118),(R Z2927 u118 118)⟩,Z4096⟩,⟨⟨(R u65 Z847 65),(R Z5256 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R Z6816 u52 52),Z1827,Z1827⟩,⟨Z3359,(R Z7616 u52 52),Z3359,Z3359⟩,Z4351⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4734,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1128 u118 118),(R Z5437 u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2401,(R Z7005 u108 108),Z2401,Z2401⟩,⟨Z3642,(R Z7825 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u107 Z535 107),(R Z4882 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u74 Z1317 74),(R Z5596 u100 100),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2659,Z7337,Z2659,Z2659⟩,Z3947⟩,⟨⟨(R u71 Z736 71),(R Z5035 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1571,Z6725,Z1571,Z1571⟩,⟨(R u57 Z3031 57),(R Z7491 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4205 u100 100)⟩,⟨⟨(R u84 Z892 84),(R Z5313 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 (R u98 Z1963 98) 102),(R (R Z6846 u28 28) u52 52),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨Z3430,Z7667,Z3430,Z3430⟩,(R Z4411 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28833 ok28833)
