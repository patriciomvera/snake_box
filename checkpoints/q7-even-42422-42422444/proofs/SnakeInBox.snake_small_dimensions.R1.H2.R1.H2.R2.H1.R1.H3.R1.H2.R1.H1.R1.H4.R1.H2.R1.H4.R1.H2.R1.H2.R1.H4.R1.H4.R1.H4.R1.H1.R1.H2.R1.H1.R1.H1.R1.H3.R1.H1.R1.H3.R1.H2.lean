import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s39352 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 7305766419586253045782) (lf 90117)) (node (lf 15100780697) (lf 123154363039840) (lf 15100780697) (lf 15100780697)) (node (lf 13758931139) (lf 13691240524) (lf 13758931139) (lf 13758931139)) (node (lf 193520556769360) (lf 8486466149786613104704) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 352267) (lf 3506557) (lf 7231979457584931782704) (lf 352267)) (node (lf 12550758563) (lf 918817891968155672) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 8486421102795223040044) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194605) (lf 9150666041026793046100) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 1105992) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 774704906270769180) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9150539922645040398388) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7674521149379438624776) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677893641) (lf 102259413696523) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 131952938975276) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865689) (lf 100064014581814) (lf 66526426865689) (lf 66526426865689)) (node (lf 3440925) (lf 7969669056758351577100) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335431) (lf 3342681) (lf 8560226081394077073430) (lf 1335431)) (node (lf 2885984291) (lf 94568200896536) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 16107044954) (lf 127008023044291) (lf 127008023044291)) (node (lf 15570862244) (lf 1080980466318344264) (lf 15570862244) (lf 15570862244))) (node (node (lf 6346382602072256233604) (lf 810731504870522904) (lf 8781532989073698357310) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 918817895323631640) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 7822239241346715402292) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 1080987063388209242) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 16644137080) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 7822239228152575868956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 8855473082258443518004) (lf 1761367) (lf 1761367)) (node (lf 136905708339416) (lf 7969786148149640167432) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 85232590831888008332066826) (lf 1008911876090232839) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 102266795671606) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570708) (lf 8486367067296275890234) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3457325) (lf 7674611223571009454092) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 7969759141945038684196) (lf 10000343173)) (node (lf 12148056227) (lf 6715389545532692463640) (lf 12148056227) (lf 12148056227)) (node (lf 57729259986953) (lf 810742495758942252) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805324288167) (lf 8486457149184428113996) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187979) (lf 10469212171) (lf 8191291225207982391364) (lf 1187979)) (node (lf 7449600047) (lf 83571340165144) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 9150422829054728552500) (lf 14966972615) (lf 14966972615)) (node (lf 132507192074417) (lf 1117019159881777254) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6641530511650192507012) (lf 98960878764043) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 1008892084880998428) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 7822284278442500816950) (lf 135804250415303) (lf 135804250415303)) (node (lf 3318163) (lf 8560181037701221892104) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 954875276826345483) (lf 10537361557) (lf 10537361557)) (node (lf 106115691372703) (lf 12482986042) (lf 106115691372703) (lf 106115691372703)) (node (lf 1745101) (lf 8486457139288823463994) (lf 1745101) (lf 1745101)) (node (lf 3473723) (lf 8781541968785162420236) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3424627) (lf 7969876236634862157862) (lf 1630343)) (node (lf 819750800901554310) (lf 819738699897421848) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175202411205714526218) (lf 7896044227642150830124) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1621357445551800392) (lf 1117004866230616140) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1140957193) (lf 1116978478555529244) (lf 8560262138778398425162) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 10469720092) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 1008905279020531764) (lf 132506252353681) (lf 132506252353681)) (node (lf 111830139851395718072385586) (lf 5460866824533992112136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118207768879251) (lf 864791188308672523) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120705077) (lf 8855473069064303984668) (lf 8120705077) (lf 8120705077)) (node (lf 1777753) (lf 918834387998048310) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 6272559594774731063308) (lf 3260687) (lf 3260687))) (node (node (lf 1564831) (lf 117653784674315) (lf 1564831) (lf 1564831)) (node (lf 1597507) (lf 13690830920) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424395685918) (lf 963875879145504832) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162439) (lf 7674737328758622568468) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 8781505945485701529622) (lf 155659)) (node (lf 12953264273) (lf 1117024658312331376) (lf 12953264273) (lf 12953264273)) (node (lf 14295801989) (lf 126458065109076) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179345) (lf 105561572720704) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1400971) (lf 3408255) (lf 7969876242132420296752) (lf 1400971)) (node (lf 26941055131661) (lf 1008889885857742872) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 963864884297777196) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291535) (lf 1117010363385856086) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 14227767307) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 810733699665920028) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 8486466143189543338036) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130775) (lf 7305649318299359805448) (lf 16712130775) (lf 16712130775))) (node (node (lf 119307280507029) (lf 963872580610506763) (lf 119307280507029) (lf 119307280507029)) (node (lf 102816283967642) (lf 102266661453876) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426767385) (lf 1008906380545622070) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195173) (lf 6272586616372495335436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3473755) (lf 8781623039076013375510) (lf 1597579)) (node (lf 3422904355) (lf 105563317338136) (lf 3422904355) (lf 3422904355)) (node (lf 1035945575395639430) (lf 131956428636256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61029942616103) (lf 1008923970718318664) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980775231620) (lf 918817891967762443) (lf 7969930293024530235454) (lf 7527046286980775231620)) (node (lf 95119165653132) (lf 8486457120597125791768) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375989323) (lf 8855256909476329340980) (lf 6375989323) (lf 6375989323)) (node (lf 62129856946257) (lf 1117019159478976602) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190675) (lf 864785690750451723) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517749035156) (lf 8855256896282189807644) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232641470535) (lf 1080962875072053300) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 7969849198544423469064) (lf 1007675) (lf 1007675))) (node (node (lf 6862900449933387776138) (lf 1116998269764829248) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823350956063) (lf 116560447045686) (lf 69823350956063) (lf 69823350956063)) (node (lf 1117015867454570648) (lf 963872580610621498) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3244337) (lf 7010555458514021908492) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 7674737337554715590692) (lf 11074117765)) (node (lf 12148056197) (lf 774702704831594520) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745221) (lf 9150395803058917769260) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143297191) (lf 8486466156383682871372) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 837755296490422283) (lf 7969930297422576746566) (lf 1695889)) (node (lf 16040468655) (lf 1008889887871205400) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 7822284277342989189172) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124957360) (lf 792710508083281932) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 7822230220957683957892) (lf 963869285364187188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855784546461073558) (lf 8486457122796149047324) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631447) (lf 8855301946572114755638) (lf 122609976631447) (lf 122609976631447)) (node (lf 3383707) (lf 8191291192222633558024) (lf 3383707) (lf 3383707))) (node (node (lf 10537312397) (lf 1117004867103031372) (lf 10537312397) (lf 10537312397)) (node (lf 864796144299327662) (lf 136351925076026) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1826911) (lf 9150548933142830039098) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 8191327223218675843084) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 7969930279830390702118) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 819738701105381400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893214411) (lf 837764097147093036) (lf 13893214411) (lf 13893214411)) (node (lf 16175145191) (lf 8855401042256591503444) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957257) (lf 11543085067) (lf 8560289163674697580624) (lf 5435957257)) (node (lf 132504104607919) (lf 136349911810076) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898670224) (lf 98964502806580) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16510501042) (lf 7674476113383164837896) (lf 16510501042) (lf 16510501042))) (node (node (lf 118209782145171) (lf 963870384875814966) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405189058732671000) (lf 1116978477951549468) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 48934106603545) (lf 8855392018564662329398) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 1117010364392734806) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 15033172040) (lf 5570617411) (lf 5570617411)) (node (lf 123160269340878) (lf 7896125303430559924288) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293511) (lf 7969930269934786052116) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 7969876227838769135638) (lf 548883)) (node (lf 864778000343957648) (lf 6715317487938654404632) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 56630687883331) (lf 14362034262) (lf 56630687883331) (lf 56630687883331)) (node (lf 1843417) (lf 1035933475868033088) (lf 1843417) (lf 1843417))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 8191291214212866113584) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 83571340017688) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 9150620983040286703660) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332299202606) (lf 9150593984532266614870) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 810733700873879580) (lf 12282388643) (lf 12282388643)) (node (lf 14295916741) (lf 1008905279020679220) (lf 14295916741) (lf 14295916741)) (node (lf 16577650871) (lf 7231871349203642138632) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876937) (lf 102263642112058) (lf 10268876937) (lf 10268876937)) (node (lf 4094124077) (lf 116560312827956) (lf 4094124077) (lf 4094124077)) (node (lf 119311441764505) (lf 1080963974583681078) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260711) (lf 8191048000041778364428) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3293535) (lf 7969849208440028119066) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 117657945423896) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 136354877866086) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808365607) (lf 126450683035720) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 647185) (lf 83571944144920) (lf 8560262132181328658494) (lf 647185)) (node (lf 3288719399) (lf 8265105198911463276568) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 837768491569725492) (lf 7449862223) (lf 7449862223)) (node (lf 62129722695761) (lf 136347898544218) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339658901) (lf 1008900880973791243) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228309031) (lf 7822257242551085383708) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038939215151126) (lf 7822257256844736544822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711434936395595836) (lf 7674728314962298044424) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 837756402512576650) (lf 117656804573256) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96111964126363120197550110) (lf 126456051843126) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12765696389844703002698) (lf 1116994970222919738) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3506485) (lf 7453340366678639755276) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 8781623046772594769956) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 6862999526919656341528) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 7822239236948668891180) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071984270166769830) (lf 1080976068271882316) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1302663) (lf 85766739034123) (lf 8191327255104513048646) (lf 1302663)) (node (lf 12819226791) (lf 98966515908636) (lf 12819226791) (lf 12819226791)) (node (lf 62127843385361) (lf 8486367063997741006900) (lf 62127843385361) (lf 62127843385361)) (node (lf 958547) (lf 855766400424722454) (lf 958547) (lf 958547))) (node (node (lf 47830836387863) (lf 1035926879402246196) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220062870) (lf 8486466129995403804700) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804653068439) (lf 1116992771199664182) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260681) (lf 8560262102494514708488) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 116554273030155) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 116561118134336) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690001999) (lf 8486511182484352008250) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375425) (lf 7010438369321756573716) (lf 3375425) (lf 3375425)))) (node (node (node (lf 684626317392527492) (lf 3539321) (lf 8560289140584953397286) (lf 684626317392527492)) (node (lf 10994520702001000833034) (lf 9150404799263056248856) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1679437) (lf 8486367059599694495788) (lf 1679437) (lf 1679437)) (node (lf 136355549880550) (lf 1035944469373599828) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 11879456909) (lf 12214919222) (lf 8781695132953935151192) (lf 11879456909)) (node (lf 132504104607889) (lf 6862963500321660567580) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107603027) (lf 8855355988668131672116) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 1008906378532012043) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576115739) (lf 105564659515436) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426882121) (lf 8265105215404137693238) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162395) (lf 8191020978444014092300) (lf 3162395) (lf 3162395))) (node (node (lf 10671595673) (lf 131948912263179) (lf 10671595673) (lf 10671595673)) (node (lf 13624729795) (lf 1032264) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926440472734) (lf 9150503900445091135552) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457353) (lf 8560262109091584475156) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 8191246163922941165590) (lf 1204357)) (node (lf 1008911880251703440) (lf 702645110793535512) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 98531217821735768226848774) (lf 136353804124246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1900740) (lf 112156226453576) (lf 1900740) (lf 1900740))) (node (node (lf 112711552868493) (lf 702645106632753163) (lf 8781623053369664536624) (lf 112711552868493)) (node (lf 90673421238059478307602444) (lf 8265060162915189489688) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758931085) (lf 6863008549512073887796) (lf 13758931085) (lf 13758931085)) (node (lf 16175194287) (lf 9150666042126304673878) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 16107233392) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 9150395794262824747036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564368533) (lf 98964502954036) (lf 14564368533) (lf 14564368533)) (node (lf 13872496543863466164312) (lf 8191102041038283653128) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 954868679756480523) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 126455917625396) (lf 4362575901) (lf 4362575901)) (node (lf 136904298930389) (lf 7822284280641524072506) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195179) (lf 8191102043237306908684) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 8560226083593100328986) (lf 2483101701)) (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 16644030584) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726957799) (lf 1117015860944044104) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385055) (lf 1080947482513244184) (lf 8560181070686570725444) (lf 385055)) (node (lf 4228243499) (lf 1008889885857890328) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 837768492777685044) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488510795824) (lf 9150666047623862812768) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136316053) (lf 837768495797583924) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307581975) (lf 9150422815860589019164) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 8855274924974350483510) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902398014) (lf 8781532959386884407304) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1279055281468424212) (lf 126452897726536) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 106115691405495) (lf 105565599039546) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584825607806998102042) (lf 8855355991966666555450) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277113) (lf 8191237151226128269324) (lf 3277113) (lf 3277113)))) (node (node (node (lf 581639) (lf 3457393) (lf 8560145025396877279270) (lf 581639)) (node (lf 88859811120685952352403462) (lf 7896017195049270280216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527523827993837576) (lf 8855256905078282829868) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642343) (lf 9150593979034708475980) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695903) (lf 963856091224653852) (lf 8781650087062056714310) (lf 1695903)) (node (lf 1450033) (lf 10469572636) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 918833285130944564) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 972891876573773904) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 98965107228724) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362526745) (lf 1116978477548650524) (lf 4362526745) (lf 4362526745)) (node (lf 9076798002144061571222) (lf 8265060179407863906358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244301) (lf 5534689831825006821388) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 1117009265149542484) (lf 6375596055) (lf 6375596055)) (node (lf 4362575921) (lf 126456722931776) (lf 4362575921) (lf 4362575921)) (node (lf 69825364451415) (lf 1035930177333149754) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 8191120062033862934548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 83572548509830) (lf 3391869) (lf 7969849217236121141290) (lf 83572548509830)) (node (lf 102815948431523) (lf 7527136356769936703512) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 954857684640268332) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973564586) (lf 8855446078252865290324) (lf 15973564586) (lf 15973564586))) (node (node (lf 14026940553) (lf 12483387450) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 7895981168451274506268) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916691) (lf 954862083089530932) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 6124994647185017716744) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910037) (lf 1116992772206690358) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 117659287601196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769429) (lf 963870384271835190) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 7010438364923710062604) (lf 3293467) (lf 3293467))) (node (node (lf 15100797081) (lf 1035951068658057312) (lf 15100797081) (lf 15100797081)) (node (lf 1613893) (lf 123158993305676) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 9150539929242110165056) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342667) (lf 8191102048734865047574) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 7969849206241004863510) (lf 155653)) (node (lf 12953297041) (lf 123153758814219) (lf 12953297041) (lf 12953297041)) (node (lf 14295802051) (lf 117661971955796) (lf 14295802051) (lf 14295802051)) (node (lf 15101321433) (lf 9150548936441364922432) (lf 15101321433) (lf 15101321433))) (node (node (lf 614411) (lf 3539325) (lf 7674701315354766327856) (lf 614411)) (node (lf 6862972516324592599178) (lf 954846689523990552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 9150503889449974857772) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315497005) (lf 1117009264277127252) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 13691314252) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 6715425576528734748700) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 954862085505450036) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 7969669054559328321544) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 918836583665713163) (lf 5972893717) (lf 5972893717)) (node (lf 104466155454634) (lf 136350985551916) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769417) (lf 8486511180285328752694) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473693) (lf 8191029985643268849676) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3359067) (lf 8781587010278994346006) (lf 1597575)) (node (lf 2886000675) (lf 98966247473176) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 16643981402) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 1117009263874179144) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 819738704125280280) (lf 7674737351848366751806) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 7896161310237346398232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 7896026217641687826484) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317645164718) (lf 1117015860944044122) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801155093) (lf 1106046) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 7896026204447548293148) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 9150620987438333214772) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712007896) (lf 7231979435594699227144) (lf 16712007896) (lf 16712007896))) (node (node (lf 85232590957989897410068490) (lf 1008911876090232843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 105565330604086) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008925627905638552) (lf 9150449853951027707962) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522861) (lf 7969759128750899150860) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3228009) (lf 7010555471708161441828) (lf 11074084997)) (node (lf 99517413499013) (lf 774702703623634968) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 8264952087519248678956) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608413863) (lf 9150539935839179931724) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187975) (lf 810733703893778460) (lf 8560226106682844512324) (lf 1187975)) (node (lf 11879702699) (lf 8486511163792654336024) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 837768495193604148) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 1117024657439916144) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822122132367603810436) (lf 918833285130780683) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322663) (lf 1116978477548503068) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 864791190053584950) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 8781541966586139164680) (lf 3350935) (lf 3350935))) (node (node (lf 10537361549) (lf 963882476215304203) (lf 10537361549) (lf 10537361549)) (node (lf 105015911309487) (lf 123157785346106) (lf 105015911309487) (lf 105015911309487)) (node (lf 1745053) (lf 9150539925943575281722) (lf 1745053) (lf 1745053)) (node (lf 3506491) (lf 7969930265536739541004) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3252619) (lf 7674737338654227218470) (lf 1122313)) (node (lf 1035923583015338118) (lf 7527091320773662916632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500821782538) (lf 8264979109117012951084) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1621361843598311496) (lf 963886874530332756) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 3288473613) (lf 85770967695388) (lf 8191327260602071187536) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 123155772080156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069898670284) (lf 1035926877187407924) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023635) (lf 7231754255613330292744) (lf 2023635) (lf 2023635))) (node (node (lf 100615985504407) (lf 100064618414134) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120606745) (lf 9150620974244193681436) (lf 8120606745) (lf 8120606745)) (node (lf 53332287348821) (lf 7896161326730020814902) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 6493920523659648335884) (lf 3293455) (lf 3293455))) (node (node (lf 1826975) (lf 1008923973335646294) (lf 1826975) (lf 1826975)) (node (lf 4765294659) (lf 14227767368) (lf 4765294659) (lf 4765294659)) (node (lf 105785658223678075989245982) (lf 1008911876090298432) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211591) (lf 7969885233938512265236) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 7305793441184017317910) (lf 286731)) (node (lf 15100747921) (lf 131949851967499) (lf 15100747921) (lf 15100747921)) (node (lf 954875284410613892) (lf 131955623329876) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101321433) (lf 8855446067257749012544) (lf 15101321433) (lf 15101321433))) (node (node (lf 1663115) (lf 3441023) (lf 7674737344151785357360) (lf 1663115)) (node (lf 24741897609229) (lf 1035911484024619032) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432139) (lf 9150548925446248644652) (lf 14027432139) (lf 14027432139)) (node (lf 69826438291503) (lf 117656200626262) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403094675) (lf 14362402902) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 7527082315773431414812) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486509076) (lf 8855401024664405458996) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712130743) (lf 7674584199774221926408) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893321) (lf 102260621656075) (lf 10268893321) (lf 10268893321)) (node (lf 855786745484361882) (lf 105565196386356) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103971162662587912732344344) (lf 8855473083357955145782) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3162407) (lf 7010456379322219577356) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3490139) (lf 8560289131788860375062) (lf 1335443)) (node (lf 11208532131) (lf 10201137176) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575865442438) (lf 136354475212896) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 65427989127239) (lf 1117010363385823304) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 139275) (lf 954846692946640920) (lf 8191291221909447508030) (lf 139275)) (node (lf 96768634421388) (lf 9150539907251877609496) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449731147) (lf 9150404814656219037748) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 126452293746778) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235091) (lf 94562832187403) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148048020) (lf 9150404801462079504412) (lf 12148048020) (lf 12148048020)) (node (lf 47834326425623) (lf 1116991672091082804) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007677) (lf 8781505937789120135176) (lf 1007677) (lf 1007677))) (node (node (lf 711654513434574986) (lf 105562176995392) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823216705591) (lf 117659958689846) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117015867454554264) (lf 102260621770810) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309873) (lf 7674638245168773726220) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 7969885242734605287460) (lf 13221601413)) (node (lf 810742502000967812) (lf 8486276976612030644248) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166948361) (lf 810742499382820908) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 9150548943038434689100) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302667) (lf 864776899422322716) (lf 8191291226307494019142) (lf 1302667)) (node (lf 11745452199) (lf 8855473066865280729112) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 7896071253637961613364) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 936825696159399948) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7822230220957885309060) (lf 963869282075574283) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220161190) (lf 9150539909450900865052) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 118211661586583) (lf 9150449851752004452406) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 8560226073697495678984) (lf 3178761) (lf 3178761))) (node (node (lf 1286293) (lf 112158642372619) (lf 1286293) (lf 1286293)) (node (lf 864796144299327646) (lf 12483280954) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690034775) (lf 1035930175722438714) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 8560262104693537964044) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 8191291208715307974694) (lf 9740205138888510980100)) (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 864785691287486508) (lf 13758980291) (lf 13758980291)) (node (lf 16712016103) (lf 9150548947436481200212) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436219409) (lf 12080701492) (lf 8781650092559614853200) (lf 5436219409)) (node (lf 106114751766673) (lf 10470015004) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898653840) (lf 7822338320538517733428) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 991349) (lf 7969624018563054534664) (lf 991349) (lf 991349))) (node (node (lf 118209782210711) (lf 963870381587218443) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405189058732654616) (lf 98967589650476) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 53332287348809) (lf 9150539923744552026166) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 117656804900950) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 15435874376) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926440472734) (lf 918839883140268096) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342663) (lf 8191291198819703324692) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 8781532967083465801750) (lf 548899)) (node (lf 1008893188419813520) (lf 702645109585575960) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 98530627489893313900199942) (lf 123159664394326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843409) (lf 1080969472141819968) (lf 1843409) (lf 1843409))) (node (node (lf 81000834017446539126980612) (lf 98965106622475) (lf 8560226095687728234544) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 7822338305145354944536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980237) (lf 9150666019036560490540) (lf 13758980237) (lf 13758980237)) (node (lf 13503584176538181550126) (lf 1008923972731666518) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8264952078723155656732) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 1035926877187555380) (lf 14295916693) (lf 14295916693)) (node (lf 1117028512710705334) (lf 7305658325498614562824) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14563877013) (lf 102263037575179) (lf 14563877013) (lf 14563877013)) (node (lf 4094124061) (lf 117659824472116) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930391) (lf 1116992771602710582) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309863) (lf 8781343810401557757964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3318163) (lf 7674728324857902694426) (lf 1089541)) (node (lf 12013854883) (lf 10201284632) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 15436071014) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808136231) (lf 131948912263240) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 90119) (lf 83568923705355) (lf 7674737355146901635140) (lf 90119)) (node (lf 4228259887) (lf 8486466127796380549144) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 7527109350565335220276) (lf 14027448523) (lf 14027448523)) (node (lf 62129454063665) (lf 8855473106447699329120) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108525703317) (lf 94566456066059) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228309015) (lf 7896044218846057807900) (lf 4228309015) (lf 4228309015)) (node (lf 103367511405016791359471638) (lf 837769592289312822) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438225983) (lf 7969876220142187741192) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 6040387595) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608856825886) (lf 131953610063926) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12765696389844703002650) (lf 102263037689914) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522869) (lf 8191210129628363997196) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3342703) (lf 7305766428382346068006) (lf 73735)) (node (lf 10847144907794593103878) (lf 810731500642664472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 819749696221659180) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108013067185733798) (lf 1117004865827717196) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1433735) (lf 918820090991050763) (lf 8560262136579375169606) (lf 1433735)) (node (lf 16040452263) (lf 100066027552796) (lf 16040452263) (lf 16040452263)) (node (lf 101553310987325458780586000) (lf 8855301945472603127860) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007735) (lf 855780694075883568) (lf 1007735) (lf 1007735))) (node (node (lf 47832447000599) (lf 1080962874132037643) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362526773) (lf 9150548916650155622428) (lf 4362526773) (lf 4362526773)) (node (lf 135804116066455) (lf 100064014434358) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 8781623031379431981064) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1008922873824018516) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 69825498701911) (lf 9150593969139103825978) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408193) (lf 7674521155976508391444) (lf 3408193) (lf 3408193)))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 8781650069469870669862) (lf 684626317392527492)) (node (lf 10994520702000933650442) (lf 819738703521300504) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921925) (lf 8855301941074556616748) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040681643) (lf 1080980466318393428) (lf 16040681643) (lf 16040681643))) (node (node (lf 14026940557) (lf 12214255627) (lf 8781695136252470034526) (lf 14026940557)) (node (lf 864788446912544912) (lf 7084324429206577840156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 9150503893848021368884) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 7305577260705321746440) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026205551489900678) (lf 1035927978913873974) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638576050203) (lf 11543314476) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106505241) (lf 8486466144289054965814) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195163) (lf 8559955859918876213260) (lf 3195163) (lf 3195163))) (node (node (lf 12953313437) (lf 136348502523994) (lf 12953313437) (lf 12953313437)) (node (lf 14161600707) (lf 116561923440716) (lf 14161600707) (lf 14161600707)) (node (lf 122609909481630) (lf 918839885556187200) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162443) (lf 7010510428015306260502) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 7674755344256643710998) (lf 1335429)) (node (lf 1008911880117485712) (lf 8486204919017992585240) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 98531217821735768159698950) (lf 14362329174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1900708) (lf 1117004865827602504) (lf 1900708) (lf 1900708))) (node (node (lf 95118293049477) (lf 10201653272) (lf 7305793463174249873470) (lf 95118293049477)) (node (lf 97318390292645) (lf 8486421091800106762264) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 7084369478396991160372) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192058063) (lf 1080981566769725526) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 16107266160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 810733703289798684) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 8855446060660679245876) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456473) (lf 7674611221371986198536) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50031738724379) (lf 963875882433953856) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 131953475846196) (lf 4094074925) (lf 4094074925)) (node (lf 123709622493337) (lf 7896071256936496496698) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244331) (lf 7010528436916257636364) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 8191327230915257237530) (lf 4630585349)) (node (lf 1315075282931302404) (lf 136349643374616) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535120453641) (lf 6715425585324827770924) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777095) (lf 123153758814280) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647199) (lf 1116976279532273688) (lf 8781541999571487998020) (lf 647199)) (node (lf 7449468971) (lf 1035911484024766488) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 8264979113515059462196) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488242360368) (lf 1080987064327864416) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99516339626117) (lf 864790093561856052) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841255) (lf 837755301054070812) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881991) (lf 9150422830154240180278) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544365527102) (lf 7674737322161552801800) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279055281468424204) (lf 136348502523976) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 106115691405487) (lf 12482838586) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843413) (lf 9150503897146556252218) (lf 1843413) (lf 1843413)) (node (lf 3359035) (lf 7674737324360576057356) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3482023) (lf 8781505954281794551846) (lf 1122439)) (node (lf 100617059360931) (lf 8264952076524132401176) (lf 100617059360931) (lf 100617059360931)) (node (lf 99135754527527676485861384) (lf 7084387488397454164012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454243913) (lf 8855473095452583051340) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1695919) (lf 963856087935844363) (lf 8781695123058330501190) (lf 1695919)) (node (lf 62126769446957) (lf 112160655638556) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595533) (lf 954862082686779444) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007699) (lf 972891876976427088) (lf 1007699) (lf 1007699))) (node (node (lf 84023517546408279848181766) (lf 98964502642699) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120705079) (lf 8486511165991677591580) (lf 8120705079) (lf 8120705079)) (node (lf 9076770979996205891734) (lf 8486421108292781178934) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 5682263784414951669772) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 116557293273172) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047702576) (lf 131954281152576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 69825364451407) (lf 9150666026733141884986) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178821) (lf 7305793440084505690132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3416479) (lf 7674728333653995716650) (lf 1138699)) (node (lf 11611234467) (lf 7822284261949826400280) (lf 11611234467) (lf 11611234467)) (node (lf 59928551710733) (lf 1008900880974020652) (lf 59928551710733) (lf 59928551710733)) (node (lf 1654954) (lf 9150593983432754987092) (lf 1654954) (lf 1654954))) (node (node (lf 1450129) (lf 12886007872) (lf 1450129) (lf 1450129)) (node (lf 1080969475564880016) (lf 8264916049926136627228) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134467) (lf 8265096207105371308084) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 7010438362724686807048) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910025) (lf 100064618856502) (lf 1677910025) (lf 1677910025)) (node (lf 94905178115550791936065562) (lf 11543461932) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287332377) (lf 1035927976699183158) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326235) (lf 7231799293808627335180) (lf 3326235) (lf 3326235))) (node (node (lf 15101075615) (lf 1080987063388209163) (lf 15101075615) (lf 15101075615)) (node (lf 46734412161093) (lf 126457528238156) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818520) (lf 954868682575216704) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375437) (lf 8560036930209727168534) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 8191210135125922136086) (lf 286725)) (node (lf 15100780689) (lf 1117019160485757030) (lf 15100780689) (lf 15100780689)) (node (lf 14295867589) (lf 14227816532) (lf 14295867589) (lf 14295867589)) (node (lf 15101321425) (lf 963875881829974080) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155211) (lf 3359103) (lf 7969849220534656024624) (lf 1155211)) (node (lf 1417261) (lf 963853888912949272) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 8265096202707324796972) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 1035945568885227606) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 13690830859) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 6862999529118679597084) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623812) (lf 963869282344288308) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986667575) (lf 8191029983444245594120) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893705) (lf 954865381221548043) (lf 5972893705) (lf 5972893705)) (node (lf 104466155454618) (lf 11543756844) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287234073) (lf 8855446061760190873654) (lf 53332287234073) (lf 53332287234073)) (node (lf 3490077) (lf 8781325796003048243212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3391835) (lf 8191327228716233981974) (lf 1204363)) (node (lf 3422871587) (lf 100065759117336) (lf 3422871587) (lf 3422871587)) (node (lf 963883583311200390) (lf 1032282) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273482311) (lf 116556688949320) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 7527046280383705464964) (lf 837753102634795032) (lf 7969885257028256448574) (lf 7527046280383705464964)) (node (lf 96768634470564) (lf 954846689926742040) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449747535) (lf 8264961099116549947444) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 123153758814298) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 1032203) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148162724) (lf 8264961085922410414108) (lf 12148162724) (lf 12148162724)) (node (lf 52232775720983) (lf 1035926878798266420) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 7305766411889671651336) (lf 1040507) (lf 1040507))) (node (node (lf 102815008792731) (lf 1035933476472012864) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956091) (lf 12214403126) (lf 69823350956091) (lf 69823350956091)) (node (lf 9150593986187843240088) (lf 864793391492759610) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3178801) (lf 8191120057635816423436) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 7969786163542802956324) (lf 13221568645)) (node (lf 12148121765) (lf 7822194189957278826520) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 8486313016404165951532) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941383) (lf 954875279644983372) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 810733698323546123) (lf 8560262135479863541828) (lf 1302673)) (node (lf 11879702695) (lf 8855446045267516456984) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 864790089333997620) (lf 16040845519) (lf 16040845519)) (node (lf 132506789224625) (lf 666609718516678668) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7822230220957885309074) (lf 954862086109429812) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505322647) (lf 8486421093999130017820) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 8265006136212335362102) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 7674755336560062316552) (lf 3482023) (lf 3482023))) (node (node (lf 1286299) (lf 112156226453515) (lf 1286299) (lf 1286299)) (node (lf 105015911309471) (lf 126456320278586) (lf 105015911309471) (lf 105015911309471)) (node (lf 1679517) (lf 954865384040333370) (lf 1679517) (lf 1679517)) (node (lf 3522875) (lf 8191291194421656813580) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852209157) (lf 3375481) (lf 7969885243834116915238) (lf 40133852209157)) (node (lf 1035927981061849222) (lf 7822239225953552613400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175256455500754599946) (lf 8486340038001930223660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196226605860044872) (lf 8265105231896812109908) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5435957261) (lf 85770362912779) (lf 8560262142076933308496) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 126454307012636) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229322190992) (lf 1080962874132201524) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023603) (lf 7305541231908302716936) (lf 2023603) (lf 2023603))) (node (node (lf 118208171548823) (lf 918834384642424843) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120705049) (lf 1035913684658733084) (lf 8120705049) (lf 8120705049)) (node (lf 48934106603593) (lf 954863182601158710) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326223) (lf 7010429357724455305228) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 1008923970718318603) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 14362001480) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 1116998268757803072) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227975) (lf 8191246162823429537812) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 7453367393773962166294) (lf 548875)) (node (lf 15101075609) (lf 136348502573176) (lf 15101075609) (lf 15101075609)) (node (lf 1630279) (lf 136353669906516) (lf 1630279) (lf 1630279)) (node (lf 15101321425) (lf 9150593972437638709312) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155085) (lf 3473791) (lf 7969885249331675054128) (lf 1155085)) (node (lf 59926403964965) (lf 1080947480969412632) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 9150593961442522431532) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143398363182) (lf 8486511197877514797142) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013707411) (lf 737291) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 7822230220953321111580) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 9150548929844295155764) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 7969732104954111623176) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 1080966172666970123) (lf 14563877015) (lf 14563877015)) (node (lf 4362575931) (lf 12080185396) (lf 4362575931) (lf 4362575931)) (node (lf 103972048137830297584074776) (lf 1035927978309894198) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211559) (lf 7305604284502109274124) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3539291) (lf 8191147086930162090010) (lf 1597587)) (node (lf 11476967587) (lf 112160387203096) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 15033417824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273252903) (lf 117656200593480) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253969) (lf 954846689523597323) (lf 8560226103384309628990) (lf 253969)) (node (lf 1433647) (lf 954846692342661144) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 819754096684089396) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 1117024657037197402) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626131) (lf 954857684640038923) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 819740902544556060) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 7084387493895012302902) (lf 52232641372183) (lf 52232641372183)) (node (lf 958525) (lf 7305793433487435923464) (lf 958525) (lf 958525))) (node (node (lf 837756402579759242) (lf 105561572507659) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 69823216705583) (lf 12214550582) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909905995) (lf 1008908577555415098) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375413) (lf 7969786150348663422988) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3260783) (lf 7969930278730879074340) (lf 11074183301)) (node (lf 1368103) (lf 9150359763266782461976) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 7084369473998944649260) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365787996358) (lf 1008918473160212556) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1433739) (lf 864776894657298443) (lf 8560226107782356140102) (lf 1433739)) (node (lf 12819226795) (lf 1035911485635477528) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 864790090541957172) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367650955440) (lf 999876090942701580) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1237015) (lf 98965106933812) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 963856088204754972) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804653068487) (lf 954863182198407222) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211529) (lf 8781587002582412951560) (lf 3211529) (lf 3211529))) (node (node (lf 1286285) (lf 963886877550231636) (lf 1286285) (lf 1286285)) (node (lf 864796144299262110) (lf 12885491776) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825498701915) (lf 1116994970223067194) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309887) (lf 8781650055176219508748) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205143286557491204) (lf 3473785) (lf 8560226090190170095654) (lf 9740205143286557491204)) (node (lf 90067113590792198824411146) (lf 8486322012608304431128) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 7822284272944942678060) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803303) (lf 963886876946251860) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731940489) (lf 12080021515) (lf 8560289168072744091736) (lf 9731940489)) (node (lf 132504104607917) (lf 6641602571436743295004) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 918833286070501428) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 5534689829625983565832) (lf 958549) (lf 958549))) (node (node (lf 6715326495144419672198) (lf 100061598367755) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 100067101294636) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 954863185017077814) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 7674512144379207122956) (lf 3293463) (lf 3293463))) (node (node (lf 14966579351) (lf 117656200593419) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 16107044936) (lf 13624713411) (lf 13624713411)) (node (lf 123160269340830) (lf 8265060184905422045248) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408201) (lf 8560226080294565445652) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 7674737329858134196246) (lf 1106053)) (node (lf 1008911880251736216) (lf 7822122132363240767512) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 98531217785703672605851654) (lf 126458199326806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101272273) (lf 1116998269160849472) (lf 15101272273) (lf 15101272273))) (node (node (lf 81000834017453136398098442) (lf 9060286475) (lf 8191327243009885143088) (lf 81000834017453136398098442)) (node (lf 90673421238059478307651596) (lf 7896125281440327368728) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027432133) (lf 1080958477025542188) (lf 14027432133) (lf 14027432133)) (node (lf 16175194343) (lf 8855473100950141190230) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 15435874315) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 8486313007608072929308) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 1080962874132348980) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 7674593206973476683784) (lf 2039929) (lf 2039929))) (node (node (lf 14563877001) (lf 105562176553024) (lf 14563877001) (lf 14563877001)) (node (lf 4362575925) (lf 12080332852) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509721) (lf 864793387868880954) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326247) (lf 7010501415318493364236) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3375457) (lf 7674737332057157451802) (lf 872488965)) (node (lf 12013887651) (lf 123155503644696) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 136355548954736) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214755541699262988326) (lf 136347495645256) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 253963) (lf 1008889888475185176) (lf 7969885260326791331908) (lf 253963)) (node (lf 7449485359) (lf 9150548914451132366872) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 7822257255745224917044) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488510992464) (lf 9150621011627589025888) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516071190661) (lf 819754097288069172) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691307031) (lf 8264979100320919928860) (lf 3691307031) (lf 3691307031)) (node (lf 103367511432038939215052822) (lf 8264979114614571089974) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093884496544902529118) (lf 8191237149027105013768) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15944730714125) (lf 123154362794056) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 136351656640566) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12765696389844702937114) (lf 8265060181606887161914) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178809) (lf 7674728317161321299980) (lf 3178809) (lf 3178809)))) (node (node (node (lf 188423) (lf 3375473) (lf 7969849215037097885734) (lf 188423)) (node (lf 10847144912192639614982) (lf 7527082313574408159256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 8264961094718503436332) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720617126) (lf 112158642487372) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695879) (lf 954848891969896476) (lf 8781623065464292442182) (lf 1695879)) (node (lf 16040583343) (lf 102265050841116) (lf 16040583343) (lf 16040583343)) (node (lf 101553901283135817486237712) (lf 9150449850652492824628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 936845487368699952) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 1116991672695062580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421721) (lf 1008892084881145884) (lf 3691421721) (lf 3691421721)) (node (lf 9076798002144061571270) (lf 7896125297933001785398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 8560289124092278980616) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1035944471588290644) (lf 6375596059) (lf 6375596059)) (node (lf 4362592317) (lf 12885639232) (lf 4362592317) (lf 4362592317)) (node (lf 53332690001951) (lf 8855473085556978401338) (lf 53332690001951) (lf 53332690001951)) (node (lf 3506497) (lf 7969669061156398088212) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79174032212100) (lf 3219847) (lf 7010555475006696325162) (lf 79174032212100)) (node (lf 96218878664867) (lf 8486340027006813945880) (lf 96218878664867) (lf 96218878664867)) (node (lf 59928820162635) (lf 9150449846254446313516) (lf 59928820162635) (lf 59928820162635)) (node (lf 1949898) (lf 1117009263874228308) (lf 1949898) (lf 1949898))) (node (node (lf 1187977) (lf 12483354682) (lf 1187977) (lf 1187977)) (node (lf 1080969475564880044) (lf 774704902646890524) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150867) (lf 918833288486420532) (lf 14430150867) (lf 14430150867)) (node (lf 8121147495) (lf 7674512142180183867400) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026205551422750854) (lf 1080963973643681803) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558541550665770) (lf 112161729380396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882073) (lf 8855401025763917086774) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 8781316788803793485836) (lf 3244315) (lf 3244315))) (node (node (lf 15100797085) (lf 9060728922) (lf 15100797085) (lf 15100797085)) (node (lf 14161633475) (lf 117661435084876) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 7896161332227578953792) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 7305658333195195957270) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 7969930271034297679894) (lf 1597573)) (node (lf 1335331) (lf 9150287705672744402968) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 15033172058) (lf 118211393151171) (lf 118211393151171)) (node (lf 15570862244) (lf 963886874261880904) (lf 15570862244) (lf 15570862244))) (node (node (lf 112711552835717) (lf 10200743947) (lf 7674728344649111994430) (lf 112711552835717)) (node (lf 97318390292621) (lf 8855355973274968883224) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 819754093060210740) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 1117010363788755030) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (node (lf 4094074901) (lf 6863008536317934354460) (lf 4094074901) (lf 4094074901)) (node (lf 14295802005) (lf 9150593965840568942644) (lf 14295802005) (lf 14295802005)) (node (lf 16712122600) (lf 7010555456314998652936) (lf 16712122600) (lf 16712122600))) (node (node (lf 50031738740763) (lf 963875879145439243) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 136351522422836) (lf 4094074909) (lf 4094074909)) (node (lf 136903762026649) (lf 864793389076840506) (lf 136903762026649) (lf 136903762026649)) (node (lf 3309867) (lf 7231889365801174908940) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 8781650062872800903194) (lf 4630618117)) (node (lf 99517413499043) (lf 10201579544) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745223) (lf 6862999537914772619308) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777063) (lf 1117024657037197384) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647215) (lf 83571944439832) (lf 7969903274725300846660) (lf 647215)) (node (lf 4228243495) (lf 1080947480969560088) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 8486340042399976734772) (lf 14966972619) (lf 14966972619)) (node (lf 13577312604388730732592) (lf 1117015861346893920) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136348821) (lf 864790088797028363) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841239) (lf 7822284264148849655836) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653084887) (lf 864791188845625398) (lf 135804653084887) (lf 135804653084887)) (node (lf 3187075) (lf 7969885227341442498568) (lf 3187075) (lf 3187075))) (node (node (lf 10478020865789331144716) (lf 136348770959432) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691405471) (lf 112162668904506) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843405) (lf 7896161328929044070458) (lf 1843405) (lf 1843405)) (node (lf 3391803) (lf 7969885229540465754124) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3506545) (lf 7305793449980110340134) (lf 1237127)) (node (lf 127005875298467) (lf 8486313005409049673752) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 837764093523214380) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 1035940072937799756) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600842271574581133446) (lf 85767946993675) (lf 8191291228506517274698) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 116558702215196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353743) (lf 963869282075738164) (lf 132506252353743) (lf 132506252353743)) (node (lf 811091) (lf 999913474338046032) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 837769590141796363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120623129) (lf 9150593952646429409308) (lf 8120623129) (lf 8120623129)) (node (lf 9076798002144061472918) (lf 8855355989767643299894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211535) (lf 6051198665889813790732) (lf 3211535) (lf 3211535))) (node (node (lf 1302683) (lf 116556688949259) (lf 1302683) (lf 1302683)) (node (lf 12953575601) (lf 136352327729216) (lf 12953575601) (lf 12953575601)) (node (lf 69825364418591) (lf 1116994970625966138) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195205) (lf 7674728321559367811092) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106507) (lf 3441021) (lf 7674737340853250474026) (lf 106507)) (node (lf 12550774955) (lf 7896071238244798824472) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162629) (lf 1116987273641525292) (lf 59928820162629) (lf 59928820162629)) (node (lf 15973564586) (lf 1008922873220038740) (lf 15973564586) (lf 15973564586))) (node (node (lf 1712273) (lf 12885426187) (lf 1712273) (lf 1712273)) (node (lf 1080969475564863632) (lf 8486276978811053899804) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14430134419) (lf 8486457135990288580660) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 7231799291609604079624) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945346057) (lf 100064014286859) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911276715) (lf 123156845821996) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426865737) (lf 1080963973643976758) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 7453160222693544607756) (lf 3375389) (lf 3375389))) (node (node (lf 10537345169) (lf 1117015861950873696) (lf 10537345169) (lf 10537345169)) (node (lf 11953832472922519257092) (lf 131955086458956) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 193520556818512) (lf 963875879414054976) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391821) (lf 8781397859094644441110) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 8560145016600784257046) (lf 548869)) (node (lf 15101075613) (lf 126452897923174) (lf 15101075613) (lf 15101075613)) (node (lf 13758931077) (lf 123159530176596) (lf 13758931077) (lf 13758931077)) (node (lf 1843423) (lf 1116998268757950528) (lf 1843423) (lf 1843423))) (node (node (lf 1269899) (lf 3383707) (lf 7674728336952530599984) (lf 1269899)) (node (lf 26941055131685) (lf 83568924098584) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531337228) (lf 9150539918246993887276) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 69826572574823) (lf 1080981565830021206) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 14228185172) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 7084360458003596869660) (lf 12282405043) (lf 12282405043)) (node (lf 12544308436063486623764) (lf 8265105214304626065460) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712130791) (lf 7674539163777948139528) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 963872583899070522) (lf 10268893333) (lf 10268893333)) (node (lf 104466155389082) (lf 100067638165556) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769369) (lf 9150593966940080570422) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522845) (lf 6125012663782550487052) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3440987) (lf 8560262110191096102934) (lf 1335435)) (node (lf 6644097059) (lf 102264782405656) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 126458870415456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616135) (lf 117653784674376) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980976582794) (lf 83571943997464) (lf 8191246185913173721150) (lf 7527046286980976582794)) (node (lf 96768634470540) (lf 8265096191712208519192) (lf 96768634470540) (lf 96768634470540)) (node (lf 5302214727) (lf 8486322028001467220020) (lf 5302214727) (lf 5302214727)) (node (lf 62129856946281) (lf 1080990361923141722) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657363) (lf 819749693805658123) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148162708) (lf 8486322014807327686684) (lf 12148162708) (lf 12148162708)) (node (lf 48934106488855) (lf 9150666023434607001652) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 7674701293364533772296) (lf 1007707) (lf 1007707))) (node (node (lf 102814874558611) (lf 1080969471201902603) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956087) (lf 112162400469046) (lf 69823350956087) (lf 69823350956087)) (node (lf 1117012018962530456) (lf 918836583665827898) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3211569) (lf 8781415867995595816972) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 7969849213937586257956) (lf 10000375941)) (node (lf 11611185285) (lf 7895981166252251250712) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 8855247897879028072492) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 963882476483821644) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 819740897712504843) (lf 8781623064364780814404) (lf 1433745)) (node (lf 12819243183) (lf 9150593950447406153752) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 7527136372163099492404) (lf 1712209) (lf 1712209)) (node (lf 132507124957392) (lf 666609718919331852) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7822230218758660702340) (lf 954862082686615563) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 9150503880653881835548) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 8486367065097252634678) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 7969930263337716285448) (lf 3514795) (lf 3514795))) (node (node (lf 10537361549) (lf 1008918473160097803) (lf 10537361549) (lf 10537361549)) (node (lf 7084410014100092207262) (lf 131953878499386) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123159531061404) (lf 8486466146488078221370) (lf 123159531061404) (lf 123159531061404)) (node (lf 3162431) (lf 8560226075896518934540) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 8191246172719034187814) (lf 9739988966106397196292)) (node (lf 1035927981531652230) (lf 7896026202248525037592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813212455107) (lf 9150422824656682041388) (lf 113813212455107) (lf 113813212455107)) (node (lf 1621361844068098120) (lf 8486466160781729382484) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 3288473609) (lf 11543830572) (lf 8781623070961850581072) (lf 3288473609)) (node (lf 106114751783085) (lf 131951865233436) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080978823360118928) (lf 1116991671688036404) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 118209782161559) (lf 954863185621057590) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405158271735988248) (lf 9150666010240467468316) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 66526426882133) (lf 8486457137089800208438) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 7231790286609372577804) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 1035945571099918422) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 737352) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 105561572573248) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260743) (lf 7674755343157132083220) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 7674728322658879438870) (lf 286739)) (node (lf 15101075601) (lf 85772107743256) (lf 15101075601) (lf 15101075601)) (node (lf 56630687899719) (lf 14228111444) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101272273) (lf 9150620994035402981440) (lf 15101272273) (lf 15101272273))) (node (node (lf 42334217805837) (lf 3506559) (lf 7969930285327948841008) (lf 42334217805837)) (node (lf 26941055082509) (lf 1116976278525247512) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980293) (lf 8855473077860397006892) (lf 13758980293) (lf 13758980293)) (node (lf 13503584177088541343790) (lf 8855446079352376918102) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14161191059) (lf 1138778) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 7896017197248293535772) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 963869284760207412) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 7010510420318724866056) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507017) (lf 1116994971229945914) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124085) (lf 112162266251316) (lf 4094124085) (lf 4094124085)) (node (lf 136903762043093) (lf 9150666024534118629430) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227943) (lf 7453178237092054122508) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3277151) (lf 7453340374375221149722) (lf 1597603)) (node (lf 12013838499) (lf 116558433779736) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 131956831289446) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365639) (lf 123151745499208) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385041) (lf 963853892201398296) (lf 8191327250706466537534) (lf 385041)) (node (lf 3288719403) (lf 963853889181499416) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 7084387492795500675124) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 131949851967578) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 94564040146955) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405351) (lf 7084387479601361141788) (lf 3691405351) (lf 3691405351)) (node (lf 103367511432038939215151174) (lf 837769591081353270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 892989) (lf 7453367386077380771848) (lf 892989) (lf 892989))) (node (node (lf 837755303000948874) (lf 116557292929096) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 69823216705567) (lf 123157516910646) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909840411) (lf 1080966172667084858) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 7305766414088694906892) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 8191327236412815376420) (lf 13221666949)) (node (lf 56628540203047) (lf 774702707247513624) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 7527091331768779194412) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365787996326) (lf 1035940071327088716) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1695883) (lf 85770967253020) (lf 8781587036667273412678) (lf 1695883)) (node (lf 16040452267) (lf 94568469331996) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 8265006135112823734324) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506722107568) (lf 936830094608564244) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 30238650343447) (lf 98962086723595) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107986125593821334) (lf 8265105201110486532124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122609976533143) (lf 1008906378532159542) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 8191327221019652587528) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 963886874261880843) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 112163071557696) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034719) (lf 102263037837370) (lf 53332690034719) (lf 53332690034719)) (node (lf 3350935) (lf 6124994653782087483412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143287027277830) (lf 3506553) (lf 8191327237512327004198) (lf 9740205143287027277830)) (node (lf 10994466657705893576714) (lf 8855256894083166552088) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 927853687049044106) (lf 8265006130714777223212) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712081641) (lf 1008922871206723668) (lf 16712081641) (lf 16712081641))) (node (node (lf 1187981) (lf 12080734260) (lf 8781650096957661364312) (lf 1187981)) (node (lf 132503030833297) (lf 6715389547731715719196) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 8486421107193269551156) (lf 5839167571) (lf 5839167571)) (node (lf 958517) (lf 7010429355525432049672) (lf 958517) (lf 958517))) (node (node (lf 7895918115861830975622) (lf 1008906381149601846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638710399003) (lf 102266124582956) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287348761) (lf 963870381855916086) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326231) (lf 7969660049559096819724) (lf 3326231) (lf 3326231))) (node (node (lf 14966841503) (lf 123151745499147) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 16643981384) (lf 14161584323) (lf 14161584323)) (node (lf 123160269275294) (lf 8855355995265201438784) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424585) (lf 8191327227616722354196) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 7969885235038023893014) (lf 1138821)) (node (lf 1008911880251736208) (lf 7895909108658213191704) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98531217821732469624815622) (lf 131955757547606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15637979301) (lf 954875276826345544) (lf 15637979301) (lf 15637979301))) (node (node (lf 95118293082253) (lf 702645113813434392) (lf 8560262124484747264048) (lf 95118293082253)) (node (lf 90673421238057828838834188) (lf 918817892907712536) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432077) (lf 1116987274044571692) (lf 14027432077) (lf 14027432077)) (node (lf 16175194319) (lf 1035945570495938646) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 15436177510) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8855247889082935050268) (lf 12550824083) (lf 12550824083)) (node (lf 14564368581) (lf 1116991671688183860) (lf 14564368581) (lf 14564368581)) (node (lf 8121032793) (lf 7969741112153366380552) (lf 8121032793) (lf 8121032793))) (node (node (lf 972861642219094152) (lf 918839882200645643) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575917) (lf 123157382692916) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043033) (lf 7527136375461634375738) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162411) (lf 7969732107153134878732) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 8191291202118238208026) (lf 1409359877)) (node (lf 801734203301724323) (lf 126454038577176) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 48933703852103) (lf 16107159664) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118569510) (lf 8456454216) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 385035) (lf 1008889885857349643) (lf 8191246189211708604484) (lf 385035)) (node (lf 3154468903) (lf 963853891597418520) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 7896044232040197341236) (lf 14966989007) (lf 14966989007)) (node (lf 13577312605488510992432) (lf 1035951068054077536) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117108257235077) (lf 819754091852234763) (lf 117108257235077) (lf 117108257235077)) (node (lf 7986405415) (lf 8486340029205837201436) (lf 7986405415) (lf 7986405415)) (node (lf 119311441748167) (lf 8486340043499488362550) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 8560172030501967134728) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10478020865789331144716) (lf 123151745351691) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 96114251522628260181950494) (lf 12214845494) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12765696388194831515674) (lf 8486421110491804434490) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227961) (lf 7969876222341210996748) (lf 3227961) (lf 3227961)))) (node (node (node (lf 319495) (lf 3408241) (lf 8191210143922015158310) (lf 319495)) (node (lf 10847144912193109417990) (lf 7822230218754297856024) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99135754527527676485877828) (lf 8486322023603420708908) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 8486511192379956658252) (lf 1908841) (lf 1908841))) (node (node (lf 1433759) (lf 954848888546885643) (lf 8560289158177139441734) (lf 1433759)) (node (lf 8781505959783715651750) (lf 105563585773596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461298487312) (lf 864790092957876276) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974931) (lf 936845487771353136) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 1116991672963498036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120623157) (lf 1035913683048022044) (lf 8120623157) (lf 8120623157)) (node (lf 8191327264458147414166) (lf 918834385582129206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 8781650052977196253192) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 1117009264881107028) (lf 4228112407) (lf 4228112407)) (node (lf 4362592305) (lf 123158187999296) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701855) (lf 9150620990736868098106) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522881) (lf 8191029990041315360788) (lf 3522881) (lf 3522881)))) (node (node (node (lf 83572078723204) (lf 3375485) (lf 7969786166841337839658) (lf 83572078723204)) (node (lf 11745468587) (lf 864774696171208728) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 864785694911365164) (lf 44535388921869) (lf 44535388921869)) (node (lf 1949866) (lf 116556688998484) (lf 1949866) (lf 1949866))) (node (node (lf 11879456905) (lf 12482723851) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 7822194192156302082076) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 7896161325630509187124) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 7969660047360073564168) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 1080963975456096310) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 116559775957036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287332425) (lf 9150548930943806783542) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 6272568601973985820684) (lf 3277083) (lf 3277083))) (node (node (lf 12953313433) (lf 8456454155) (lf 12953313433) (lf 12953313433)) (node (lf 945866985711370435) (lf 13690945612) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 53332690018385) (lf 8265096213702441074752) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244363) (lf 7969741119849947774998) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 8191291199919214952470) (lf 1204359)) (node (lf 2617548835) (lf 702645113209454616) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 15435874394) (lf 127007486173379) (lf 127007486173379)) (node (lf 1605796) (lf 1008922871206674504) (lf 1605796) (lf 1605796))) (node (node (lf 112711552966797) (lf 774702701744422923) (lf 7969876249829001691198) (lf 112711552966797)) (node (lf 95119232770189) (lf 9150503878454858579992) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 7527091336166825705524) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 1035951066443415642) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 16643981323) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557072917) (lf 7084369465202851627036) (lf 3557072917) (lf 3557072917)) (node (lf 972894631594852500) (lf 1008905281033994292) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712122584) (lf 7674638242969750470664) (lf 16712122584) (lf 16712122584))) (node (node (lf 85231410240267290920763402) (lf 105559156588555) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 12080627764) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930329) (lf 8265006138411358617658) (lf 136904298930329) (lf 136904298930329)) (node (lf 3375405) (lf 7305676342096147333132) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 7010528450110397169700) (lf 9463472261)) (node (lf 11611185315) (lf 6641602569237720039448) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 7084360466799689891884) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805324288199) (lf 136347898544200) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81605370723245044590002182) (lf 10470088732) (lf 7969930296323065118788) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1116976278525394968) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 8855274923874838855732) (lf 16040714443) (lf 16040714443)) (node (lf 132507192074449) (lf 1080990362862747750) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136283269) (lf 98965106786356) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 9150449837458353291292) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 7527136373262611120182) (lf 122610110881943) (lf 122610110881943)) (node (lf 3252619) (lf 8191246156226359771144) (lf 3252619) (lf 3252619))) (node (node (lf 1279055281468375052) (lf 9060728904) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 106115691372719) (lf 117660227125306) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843357) (lf 954865381624414266) (lf 1843357) (lf 1843357)) (node (lf 3440955) (lf 8191246158425383026700) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3359091) (lf 7674728331454972461094) (lf 1368199)) (node (lf 127005875364007) (lf 9150395792063801491480) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 7822257251347178405932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642313) (lf 9150666036628746534988) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 1035913685262712860) (lf 8560226109981379395658) (lf 1187857)) (node (lf 11216124835161333678124) (lf 117658213859356) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132505178579089) (lf 98962086887476) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 1044949471014486096) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 864791193073483830) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362510361) (lf 1008892086894460956) (lf 4362510361) (lf 4362510361)) (node (lf 9076798001593970114710) (lf 9150503894947532996662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 6124985642184786214924) (lf 3244303) (lf 3244303))) (node (node (lf 1302679) (lf 117656804606038) (lf 1302679) (lf 1302679)) (node (lf 12953567408) (lf 12885934144) (lf 12953567408) (lf 12953567408)) (node (lf 105785658228184424664121374) (lf 954868679756546112) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227973) (lf 7969876226739257507860) (lf 3227973) (lf 3227973)))) (node (node (node (lf 221195) (lf 3473789) (lf 8191327239711350259754) (lf 221195)) (node (lf 12550791339) (lf 9150449835259330035736) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 7896125292435443646508) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 9150621005030519259220) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 12886040640) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 9150359765465805717532) (lf 1466419) (lf 1466419)) (node (lf 963886882651390098) (lf 8855392017465150701620) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8523800631) (lf 7305586267904576503816) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893719) (lf 864793387331960843) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 126455380754476) (lf 105015911211163) (lf 105015911211163)) (node (lf 48933972287513) (lf 1116992771199811638) (lf 48933972287513) (lf 48933972287513)) (node (lf 3391773) (lf 7674521151578461880332) (lf 3391773) (lf 3391773))) (node (node (lf 12953297049) (lf 1117015860944044043) (lf 12953297049) (lf 12953297049)) (node (lf 11953868501719538221060) (lf 136353133035596) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1585320401457315920) (lf 8265105220901695832128) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457357) (lf 7231979443291280621590) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p39352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47e290fc0530ea61db490f478b8f16095a93ac73307691f2e42787caa4e71b1417b5271850a0bca3cec8330f3949be02e81ed0a7e05ba3bcc1d300fe1de23efc8630fbd1fae3e787eaa4db1b0417d47798762067c3e688330ef149ae116824a8ebb1d7405f5133817e1364899875aa4d303c4179526580a603849325267818a0bca932c09100d21d663a78758a4c7041c0aa426d86e609b2930c4f30b9616ca8ecc05f23b1497e0f382c707994976040826ca4b722243dec87b0f794846335871c8543021407882a1242149661628260a4af1cc4433887b10f149562af818d0aa91d1e3a38812a3b30b148ec525389d617ea928c889104b21ec412524fa42a1e6a434c86b10d11d8e3b180bea49b207441f888e901b21ec40647d182620c9a3ddc7d10f75492e0f5834e8e731bf42e9873880e7016c0395249860a0eac1bb51e181de478243bc8770e6122164438885238947ce07a91f2a48f062c03b524589720372921c4c50bdd47f61378799817e47f43cc479790e61e5a920c04300ed48fe304855aa47b088c3198258a477218c3c7474f90c61d3a918c057246148e602a80bf2426057291bc8870f7548d607e8615043148ce06c83d0a4371e6490d82e0a46300dc03351198dc21cc488c885ea45f489439c522d8dd64714912c731223222123a4c749110a469a43ec87d0e61484602480a0a41b21d43cc478ba4221e3a3a1c05724491d063f580bf0e861d9239ec78b0f261cf43a0874b0fd24832915c75f017d1cfe05f875b0ebe1cf439f874b0fca4836906806aa453218c3f252278f2620cc3f452258446094a039c17700e5488e1f3852d083545ae0bd91e2808301048b55221808644a23b4c05501ce05ec05f875b0ebe1cf439f874b0ed2487e033800302a94876021913685c70b8c05f521b90ea1e9a90cc04100ed485e04584b301b9483e90780bea42b218c3b452138ed24846431875ea41f1d848b3815485c71d8c17187ab8e821eaa906c0070829482e2008618a3c302140e491e0a4131ed43b3c8730ecd478e03380bf23c61d2a3bbc84f0eed481e0f080dca40b07841e851f5a3ea1e2a901c1d102a94806439878a80e3016c038477390ea1dca8ffc8730fc147f643a875ca3e347c43b141ad810e06b28fdc10902d91dae3b5884f0f2147e60aa806723ef1d9c8fac8730e9547ce0c58072a3e309448f7c7410f2547b6168834ea3d71e4c05f87410ec506c604381b0a3d3088c12841b1822206c28f3c2dd23cb02fc3d291e390e61d6a8f0c0470141477e06291dd818e0f428edc05f05a247661158260a3af017c168822b04c5216635b87458e8a21628eac6f30e6e44468888718a3a70074017824aa3a3011489443cb810e06c21e4c3cb01ae0f228c3c583099e197c8c351cf8b1e1c7a8e6c2330dd11d1e3a3886ea397059c1a751c98dea197438c51c7833606e28e2c6f3234d470e09891bea3831c04207852ea37f0c1c19351bd862200c28d4c7310bfa46a443c51bb8e161c7a8dcd1ab0bf546de8ac80308fa31d243e851b58e12165c38f51b38dfe1ce28d8c131235f0c2419351ad8bf246ae40691a990f620da8d3c7250e71469618491a382720c9a430c8610dc11e063c0880f90d6203a411c823110e1df28d0c4b701fa0372336c66d233f1c1c38e519d905620fc3e1519b901646664438822a32f03ec17951958a5e464e4058817910e205a3d7c86b0f5d464617882e901b9463e382856f02a614c28c6c2cd0505462e39287350d6a4626442888710a9461e38c91858bf213ae434886b1071138e27180c909d5460e376856509de14128c0c019005a102a8bfc22f045a0e228bec54f0a8e046a8bdc05b01ee01c28bbc5bb22ed01de02d8076a2f316f48bbc215042607841ef512f87e244ba8bad1751e8e10e479e5175a2de3d2c21e8f3aa2e71e2c43987a48f8f21cc3e3517181920364109516f889e10dc7a0516d80c2109c3868424a2d7016c07a819100e545a63f39167909e1daa8b2c0610976458e21391618c7e1ba28afc309064945760f185eea2b7033c06a8030a2b308bc37445578e1a155c03084bb084d455e03084bb0849455638485e8a2a703d40ef818b0421454626280dca29f043c27f4fe5896e45327ebcfef1fae149c7f2514d83c617aa8a5c7070e41135e24f84d6a29300b41f7814906461ba28a3c0f500b606540395145832616aa8a1c187228304240a1421b8186034410b42158436031410a513f8c1a12dc274513d85f644ee06b8216a273016c07b8074a26f016c03a51358fc244ce4398802a2630b24351512f811612ec237455d8aba1b8c2ab512d83c6181c109512381160fb4891512b896a17b603083eb084d17a62f680d90bd144a602d80f900e9449e0f1860d096e17ba892c05b096a109a891c489096611ba890c4b50849447e27d84fd0dce0c9488ec249048200c288dc5b10e62208c88cc88710ed445e118828285270a4c88ac7310f42216c43f51138c924412888c865221f221c4424e79823206aa734ce691cf2159c7474e698ada15e4734510d89ee13e4018510b848a2e6a884c68105b61af2883c729060a0e8c1c68374a20b08c41658268a2071c9c2e584f30b6144062b584c921e943fe33f8480a1fb2f4c2b68bd6a1f70d6c5d950f985b61a0414947198dd61c6287bc4cb099e396287ac40f08ad) (ReplayFast.packedGroup 6 0x5bc0168424a61b0064038530b898a4bba984c3eb08494c1e1968256a60b0d1419e86e8a6070ac431493018d5a1a328a8c2d522a14bfe19a92030ed6095a96dd2db25414bf619a9202a5f70c0c1ba52f98a9e109297bc4b509c94bd61f5853b08494bce1f5840a8fbb114403743ff84a61e343ca87dd0fd6211c1ff84170ace198a978c52d02b94bbe16a86a2a5db0fac21652eb844648043cb92e984a209cc196836d078d4b9e290862308594b963a7806aa5c7130c2f652e187c6105296fc10902d94b763eb8730a5b71e443dc8366a5b30b5496bc4c301b9486e157921b04dd4b5616a83cea5830db41e983c6a56b060403352a581fa084a947c3ef0dd14a3603391f724054a069128734a45b48b4139526590fe492641e85f8a47b03f4272522f900221fa916c79b24760942911c61309d10d460b7871106950d261a486e506a147e612b9227082947ae38b8368a3ab12c48fc51b380ae47aa3c5c0570f1545e6392922ea2c701848b15149809e45223a0c4a70e8145de158928e8e7b016439e45578aae15628b2c3f122c945d602b92c084db0204136516f81064a922f1c4b10bc544f602c923ca1ff12a491150f98e4a48b2443c07d24c9220e32b9174910317148bc487b8b8645da43cc0fb227901d6030807490eb018495a487389424a32049c07d012521ae394924890c71c948ea48618e4a46ca42dc45122dd01ae029806a80cf014c033406d80a601b2034c05300d116e639385b88b6b1c9c2da45b18e4e16c20cfc07f033d094602b825084df020413741a180fe06820d1c07f0345105e02c8416882b016420a409180fa0242230c08308c1104e02c84128837016420d441980b2106212ac05704a9096602b825884a7015c129425780ae095a0aec05502b9055e02a815682b301540ac415b80aa056a0aac05502a9117e041845e88c7020c231409580fa0252429c4cd21fd0c8637783208a171bb428545098dda1422283c6ed0a0d09ce040827288cb020c23247358e4a1cd21bac72906e916de39385b68b671c9c2d9437b8e520dea1bcc72906f10dde39483768a0b1bb428247378e4a1cda39dc7250e7509c6040827090a30e5c87c484f90d6218240dc86b10351fbe43587ee909321ec43c47fd90f61ff23bfc87b0efd210e43188428f6f218c3db483f90e64a023f9c87310911f6643987f28faf1f643eb47c58fb21f123d9c7d90f651e8e3ec87a28f0f1f643c3483d907e20f2415c83f1055207641f881c902720fc4094801907e20023c2c83f0f09210642d88408fff216c3ff47f190b61fc2370c8870dc11f3e3e78852908f1f3c42348218f9e2082404c7cf101120ce4198850908b20cc422482f909e20ba40fc84f103d1ee642787b88fbb21d43ee478990ea1e22398c8830e6121fe440873090f321e4398485f90fe1cc2370c85f0dc14b4e1b981d305720ec2950c0572541480e08380552405496602f9258a4c31c9c93047398e4a1ce28e7c709239d4636044918ca2430184890513f81fa44fa237c08b08dd02a604280a8814b0214052511380be444a130c05f04c109a602f826884cb017c132426380be098a133c05f04cd0a0e0448282a22f022488b442780c2109a0b6c05d02d905ce02e817282eb01740ba407980b601e2051c0850145028604280a0814f0214053417180ba05c20b7c05d02dd39e60438e788357021c0d541a9810e06a20d7c087035d10a6030842888570184215442580c210928abc3f122ad4b460229146a20b017c88252cf85aa49128fdc1df00ba061c8fd47a190b61e82918c0e724614b3602e81df031605b28f9c05d03be062c8f9526383a6015c19c9262a59718347f252c9803e00b421352c78c2a13a293fc60b042910b6030842ca4f3078c2f947cd90661f328f4c0e724fd1e3e15e805703a649e43c791e8a58b05ec0e892c3866a1e4a960c2bd03a60dcc8f483b70f1f1e3c43187c89913174c64447f98f9e1fe28bdc04322f51dc64398770a57f021c0f492b2a273010c89c52bd863e2e7295dc1df01b94ae60af811a8f331e64139529d898219523b0c057253903b60768760a56f196c8c54761807e44da05fc761017d4ad607f84b501b94ace07f92b1896e0372957c021003601d28f9c16d003247ca3f0c6af09a91f6e3ed87e0a55b182c2ad52ab810248e2954c0fb25314a9e8ff874a8e83014c041874125154a3e029928ea54b0f9c23252a388761cfa3c5c78b017d4a8615b91e88feb21d43fa529f81120b0c06e529d866209623adc053017e1d6c439874b00d600148f5529b81f6084a2f1c7330bc5484e029929a8fcb02fc90981568ebf02fc3ad875f10e6218c3a587e508264a6e003806aa26b44d426c529980be0b1406e52978e9a21d43ee83fca52b03ec06e529386721e4a948c0c905f51f6e43987db07f9024e01a8092a51f0b948b991e8a517127c02983e725154a36029928b8876105288cd119017d4a2635282e4a50f008c06e51f1a3e202fa942c0ef01b944663af874f00d51d963b280be86e31ccc1db436f86e20dbc88c528387da186239fc0530e7d4a063ad80bea3d747ac129527f82f61e4a93ec3a5174149ee36282faa43f014c90f527986e60ec293bc74f0f5101be029806ea43f00e403351f9839e031406b87330d220ed435283d305f51e4e029921f10661e4c128800f000a)) (q (ReplayFast.packedGroup 6 0x174c1d587391112223c4068825107a170c2e28cc9198e2cdc666472d87260e3c0ff8ad08e57335c0ff8b1a8c5f1cac1ce862f03fe2b52395caf90dca0c9c5c4462f95f21b94193870b0e122ccc3178399072a2c1465b8c99074e1cac65d85d30e722224447880d104a20f42e185c5196a32cc59b8cb88e571b9457c83270c5e0e541cc85bf160918be3728af9064e2ccc657862f1616367a317c39d165e1c2c69683010e12366c3838d370de2174c31787351112223c4068825107a2cea317c7091b36174c396872b0de21a1433a845d0b8636646ce84ef0ac6440c413881b0c5e213a59dc5c30b8a36646cb8d9d166f13bc2b18505220611cc2fc4b0b8dca2be41938b0b195d2c3e887873496170e742df8b2e95f32be45858b0f166604743858709166e32dc64c8caf074e0e645828133196a16fc5988cba966f2be45858b0f16662cdc08e870b0e121cb439586f1073a0e545978d2d1b3604cc1808d9909de16fc6ce8d9f0b96317c2b1880b221e205c37087350c5f18bc2974b339b4a0e546614b0f83fe2c2c587839d15a92c3e5858af9023a1c246618cb7161e32d4580820d19752c5e2cf8722961f2be4585859d0e4608343848cb7198632ec2e985c122aa32cc65d866f197e32c427184cd0ad6438a585caf90e161c2439786f107260e3c5998b3b0266167458d8b0f16061c8c1d58657041a2c4c2e98739111220942e08b111616440c22e86750cde1a1458b8c5b899a462a59dcaf916660e3c1c9811d0e161c2459d8b1b161e2c0c58683ab166208345894b3b95f207fc599c38f07260e3408e870b0e12326c5838cd719960eac0998cc9166216fc6674af98dca1f441928af916660e341c98391048a2bca599cad507320e7c1228c5a95f31b941928139023a1c2457c839f07262ccc59d8c6518d22c046304c658dca4fa2631c3331fed317e27785630a0d2cee1228c5e96672be41c9839f0dca0c94122820d18c52cc62778c6495f304e437287d1023a1c241068af916662cec5988b35160313bc2b185d32372141a57cc6e5064a04e43e8839115f2091457b4af987221b9419287d10e161c24580824515f12c061c88da1048a2c026d0c3911b4209145774da187220eac6e8824515f52cde38386e5166e0e4c1c88da10fa20c941228afc9ba3158c6e5c5d30e72371e2fd8dc1907a223a6d0c38f07260e3466881ff162931962b187390a0e203c4454b378e0e2cdc3838c650272370259bccbd073a0e5459b81ff1b4134de69b93ed1b8134de3858d3718ca32f41ce8395166e36841aa81ff14e93196372832718ca1c246e384ef0e1634dc6ec86f1023a141c405880d221e205c41b8dcb0a6221840a983a714ea368410685fb1ba1372e3848dc71bb217646e54c658dca319459b87d114ea375c6e0813d27d93196372839f27d231929f6d3eb0b8632f41ce8b369baf16042b48dd70e12371a9f5c6e5064d052e3859394828b052c00c8144a7d3091419253e787f214129f2c2cd079d4f261c693c8a7c70fc421353e190be1d1435e53df809612449eec3ed08154f6e337861aa7b319bc39153d7902621fa9eac7090e3d4f4e2e685faa7a30c241c453cf8bb216e29e6c4ef2797203428253c9874a0de29e3c24506514f161848328a787091419553c18d0a1cd29dfc167277b1c442af53bb8e220d329dcc4f50a3d4ede88a8296a76b186c30c805107de102a9d9c4050c3d4ec6388816706994ebe13e8388a75b20342e993ab906e17e29d4c71102ce16442ac53a78b9a16d29d2c07f01064ddc9d1c4f12743209c9cfc80f0a0d4e7616683cca73709148af4205899a19fc24141f5840a07d406e539985b60a523e0c7a10f814e5e09281bca72b19bc38e5393a46e1df29c8c27d0ced4e3e41585b6a71b21dc181923706f5495e92b8718a71709f41c153898ffe20a29c3c27d270b0c241c1538385da1b2a9c0c30306f54dfe041807d099a120a9bec07f00fa0e640dd537b906e17ea9bcc3f90c314dde27885b6a6eb015c3f4922923de48ac0058252a6e7020c255883ea50b021494253718032092a9b7c04b01450ede1b983b6a6db03a407080e71f554dae1f3844126d310549b3d2a700d54d9626081dd0a8e39e410285eaa343078c8d0516980aa14b487f916902b94d8e01d80e7089a01aa9b0c03b086a10549538068a6bf0444966535d83ca04440d4535b8d56189c3465359866605529abc0f726ab011489b5353821607740e081a8a6a3113c9a7c7170cc9486e1438221243547c603f8057057a074c8f8522d856e088c1b9833924594d36292815ca69700b4086810f085a191632286e8a6930fcc37453478fd6104a3ccc08105720dcc3cc5345a3ea094a931c33924c61dac1285343a51e102a9a0c4b5084d4cfe1ee933d83c20f3299dc2c705e54ce627885b0a66f130c2135335860e0c9293dc0ff24f54cce260842ca66301740f580dca65f4804990532d8eaa202426c532b83da05b2994c33525414c9e10c85bf04214c96352868ca5d30adc111808100ae48ac3b1923b0f3a4ba2991c2c90d820bda990c33125414aee02e92ba8f13038401a80668e9b1d3411dc78904754c7e1b981d3033d4c761de80dca6370b1c0f792b2a2a307bc8a853198286052c0868324a62f1a5c06e5315821205d2989c05108154b3e0f5805d259d4c463118426a61f) (q (ReplayFast.packedGroup 6 0x43624b3c05d00b63c147aa833512cd43669b090d8a93b018402d90f321ae114c79f53618bfe016c38e899521d643ce21d84391ea943ae030805d00b63cfc0bd9018a1b3018402f805d12c6436438e8707132a26e47fc90190c5a40aa86cc153136241ce384871ca03f048c28549f98cde2404267891893cf13bc28249d58e1625ba4dac3e326c1269638489a4919f035406188ce934b018402e84f50ab5265606a80d10e1217c24b9c06100ba016c7a78f050a4e3cfa2ffc5ff0e3e17fc4b9805d00c21574383870b121624044788913081e52aa4b9c0d501a24f542f845ff910217fa45ac2590ed60572440c0d501a217ba2ffc8810bfe035406188b50b82139245ac05d00b622d2440c05b0bfe05dc02e85a30e121c7445a80c301aa13a427286c51101259e316897291730354069806100be188c35188b920e2419c3139072917322e486b862921b122e6316863321e522d680f817b1e9117fe4b385ff0ac226542cb88b5117a1bec2fc8835221e1cd4343866f117126562ff896701a203542f8866f0c46035406980c300c2017c27486a320d6432c31990ea92cf52742ff48cf8cde13a22ffc8cf0bfd237e5878834919f165c2ce85612952467c467896712e5233e8cf94a901a203542cb85f10ac2034c02f805d2956233c1e7943911be2654381840f13cd26564df83a71329237e4d283a7140d233e06880d50b2e17c4a55859d0ac21c7437286f10e0e279c467840f13f227542fc8837101a07fc0c98c5f11be0c9c0928950919f16742b089af136a17e441b880d03fe064c62f88cf064e049449f49e781a203542f8805f13d6278c4f385f9106a443c39a86330c4e41c2a55c06100be017480c833520cd229692491a68bff158406a80d1116a22f4a5488a30e3a1b9438488af0be217fc1d094aa8bff22d402f805d28720eac4528385033217fc41b88b1104a4982a55c8612493492444754a98e161c728c7d49f231d235614d82f2912f235444b54a7848a187aa52c8f111360d54475496f80be0174183834e92cf258c4b789692942259aa51c06100be194aa50c4ef238217e4a4fc817106952763358912a937048c62f549980360982a4bc7510fce10ec209800700d15256339864ca9270ac48d952c382f64b0aa48c73d04a5523e1878384a91b0f8c2188412a917087ca44c2bf04a5521e9728806a90b011403b5483803a008c014802f221a147a3efc7df0fed52068ad8426a8ff190ca01547d81b203240c68218a8f71244a3cc3ed08dd51de8e68260a8eb0f5c17254738b5e068a1b8c1db05820dc2a38c1d1020e0572a37c05503b21d8aa36c10d00360c2c0a0546b830e05baa34c2b704b1519e08a854b02e951960eb815c928b0d7c5ce48ab809a187a44bc8971156049445048d5928a230c09188d4928b048408f8944a8c701740b7802501b9518602f8263004e0372520ca41011e2842411c8230375517e37a8718a8bb13d4a2dc7110dd151660f08cb6a8af1bcc38c5453873e514a9eec61b0c3201449ee545584ee19daa29c683011e514642f87ff090d513e3888554a89b0c340978328a89717342d8522fa45e214aa24c1bf0f021422a23c04b015151161ef82d90d6d510e042808928830914154543f8b3a1c7a9a2d34500d53ff680483311ff9416e19a905aa87b0484a11429385b20a4aa1dc4cb0d693dfea1d8f7f08e63deaa1dc47708f2403aa1cd005066a415aa1bcf83066a3e62a1ac4cd24c950ce65c85faa863164c9ea542f841a050aa16d10f0e6d50ae06580c1042550a634a86c8a0871cc43c381bc9f530a2c1438fa89f2b3e541449042a84f15eca12c4f10a0d508e27785690a0d508638281530ad2048429891930a0d507e3d988148bfb223c41e85fca83b19bc390541b90be1d1435a536b894e4daaa0cd2250e6d505e042808905da0a9aa0ac85f0e8a1ae23acc5cd0b65024e01a80690eb2024aa09c08b011219ea3a3c7470a0d213e427888aa823033c06084e8a81f1d1442f539fa73e21f2a06d3d70a09502e165823104c5502607d86dd0456496438782c505e60bdc12586690c320f7418386e9064e0d3428881cb22851b7616294028dab1b5436e852e846b08d43745407a20615b42e5937b904a4deaa02c081055e1d8aa01c22b04c5500630585f0a7ff12ac1f3863308354ff63198418a7f7041c3f253f9810612a441f53f7857a076c91553f5826a0caa2f0c5f70bc14fce0f3837f03514fc637d8736a7df03ec90353ed81f64f8e0f180dca6cf130c21551b985860a6c808c22d0505221644288649bb332dc06e80870711375e23b84731ecd36963a2886c82fb3dbc0be8f589b4349442d94d9b81fa03bc7b64d37894210ec9b38418999711442239010998701340a34cbf8c9209a2048c759012132e641e887e996f022416680dc996b040c0838f5a9967045c1e547e580aa1f9264cc051006131a638786e881330bac04c82a698cb0abc110828704dd3186257862708292cee06d80c9255e098a59bc6af05c92cce0f2811102e92c6e29d8b0b898210aa57cc4bb27c51cb60f3837f059a0f1a17ec37f23190bd617e80c705e91cae1dc830f070518be3728af9064e18bc1c9838f0e561cb410681ff16251cb61c78393071a1b941938b070402333a395c70b15f21b94193862f071a0e4c1c7872b0e121cb46658b071936) (ReplayFast.packedGroup 6 0x12ccaab55c187720f7aadfc08d055556f62648cb8ab770c3c63454338ba650caadcc3531ad556de1a98d7eab6b0c3c1e28382ab670e24ad8c38303ce06aaaa8c07d00fe3e4c7c6957500fe01f4aa88914ab5f04949d25551a81618cc7c3552f85360f7a4d4c0d9079d13ae2fd84eb0e31257ea97955113520d5c4af55ad8dd61bbc4aa53ab904a4eaaad5c395071e368aad4c02d003a051aad3c36117bd569601583caab470d841ab8d40ab430d84704559f89f600c2acec6ff074e1cdaacdccc906b63282accc1f101b9565eaa58504ab2b1c342aa5593a33a4ddaac8c5790afa38eaac7c65928bd56361a6958b83ca04440d5558981fa13a2ac3c83d0c0156161ce8395167d560e58c839919a956061d08199070955d63359574aaff19ac30c557d899e32e2abdc66b233d55e637d86870e6955de07f82faaaeb1c1c326557397b60d4c5d9557186a62edaa10c5d9284155be15e92c2aadb17342e98e62aa6715eca99556b8ada160c70e55698a0a14bc21785f8aacf00c418b888389fa1ba242dc88310b5466e278919b26ed5596a25919ba3361412ab1c5d91d19557e7588ec11c7e557c74e556182120d3aaafc40f0b964342aaec4fd02d24ef2aadd19926ed55660ee81aaaaaf12fc36555558af2142a9c0c38f2701554e17582aaaaa30d841a98978a5bb4b741ed554f8ba617eaaa6c12518bd552e409886f28ad55262b1812529a2317aaa3c4072a8b091c30f55438dd61bb468055418d0e4fc2a9fc1dd01b92cd61c7839d166954f63169110aa031c94424886728ad32bea808caf07262c1aa9dc36314492c36586839d072a2cf2586cb0d07323322465c8cb12760e6446148cb873a0e54465553985da0f7aa9bc10b029154d62bb85790ac638aaa99c5770ac62a129c6c38f0e524e32597c38f073a0e5459750438dda0e740929042aa63174c888552f927625541ad8934aa030e641c68b04a9ef15dc2bc8ce68f33074c3cc5497886a5402a3ac0e9292d3ea615994749f2b3ea47ca4b3781d62cda9fbc05727ed178625185e09a6f03a469b516983b245a21dbc2b9076d4d6e257935aa4c70af4931534b89864d2a8f4c2b123d11d060748740a2ef039c8bb54b3898e53da8e3c393238d4ad601b92b4a057110481554b1a96252caa39c1d528e525161b28944a69b07649a653fd895e4ff29f7c2c727dd50862779420a803078ca00527381fe49ca9acc1d726b14f3e27993cea6ff19fc9bf426d857209b2a96c4a722dd178e0ed85e2a27b0aec89e50ff80b243fa443c035110d117e24f845eaa570654a70552983d2537a440c5bb110151ae0ef946a997f0b4c65f5527874e2182a90c1ef25a901d607b8074a22f0e3ca90507d83d2538a4d2c58f134941ee16591169e3741f483d84351e3554960c69170aa4718cca48552180fe02049c0551f859e037297ac4c125e954761ca839b1251546e392872713ed5466187834aaa2f200442e5515858a099aa89c22b04c9544619a94feaa1f0d244bc550b8cce0952a80c3e300760cd4a80874b23fe480420a80bd04ad040e19a817b020600dca858155017202b4a86c25723ea019aa85c0370eda459c8f7875104ae02bc95a4963866a258aa84c6e7069d541e1848384aa0b0f8c20b550381e6029aa48c667292154060bd806ca9ff087c12854fd898a07bc2f75469844651a2a7dc04d029129461b2836114a153e61ce839f18913bb638086f70dfa3b020c1c1831dd953de21d94c2a9eb1c3c326507197de19645f54883a0e2220aa57c0f705f529dea578cc506c629daa57c36106ca294a42dd0711e96216c7a85071a95e41c2048c035012153ce45e8863117553c605e80bb04a253be3b5815aa9db087c15e8250a2231bcc8888734a9d70fac890445f87ca11cc22f54e987120f42a73c63b266d539615e83310f150246070809100cd538e08c83caa9c303d403c54df897a17baa6ec46b0ce94c9e07d9326a9b709f415254d9858a098a899c2b301d61acc8994fd59dee05ec7ea54d78ad215bc2ba8e7a93c7011403849d393c6274c2b689cc93c715e42b389e2a91318cca4454d5885e3d22a69c4f10a09534640688370c014f2e43384f12795533e10f9492997332e430045eb8c1217aaa66c24b0c3d532e196872ca99325242078950a98f13fc374488180ba0184440855ca98b07642968156a987530c223844d2199530e859845321714fee01180150b764feaa60c06100be1c3432954bf885e3c02815c439205552f634383a727e152ee37394b98dca157aa5bc0e7056220fc3f2874b0006019aa5ac43d08923cb2a59d4b3216a115485c54b38896113486954b1886a110421f90c4a95f10fc21d844121c952b611191b28e870adc3a153fb8b7a102a9b4cf4108623cda9b0c01108353d167a284791dd141c6838845108a6434a838d0c908aa4332370c867044f20342854225844e0894370502b88663cc2782c2bd252527e601a91e2932b1bcc39a496783a24fea45cd1ab0a15199e009800526d117fe78285ff0e2a27e4a54871d0e0e2654a4e89b912c652ac4b380e911721a94a4e805f205641c40378753108a199a815c05d0c5a40ac19a88f092cf017c02d89671e314a5e01d929700d1436627791c09eab01847aa843b088e3f6a7aac06100b63bc6779842f1de13c1678289f98bfe27e44884f05a952)))) (q (q (ReplayFast.packedGroup 6 0x15cc7124a7d94fe37e253dca7b0ace29ec2c08a7c8ad338b42b48a9094f737d42ba8a7a9c075bb4b75857f0ad238aa53fce030ad229faad0d5a11a312a8e2be85891545377e6ef85711be95bbe386864eaddb39ac55585731c455bae547856515693bf68078efd0876402ab74c35514754cae2ad932b0aa931ae1cd8c6aadcf1bcc37b8e9aadcb031c06283ceadc71b9438f56e187d610a2b6fc70f0c9d5b7637e86ff1aed50b6279942c9b431bf42ec84f31b421cd2b6dc0c90be55b662cf871ea44b0e9c91295408ef313c42798e6a820b04143bc493b86ca24eab6bc80b0a0d5b5651a835d175d341e683857119c1493692685308b671b7c2d9558189e2219c4328825221e56042d956d3829a0d22b68cbd506b62eb2b67cbd106b62ea263bcb9f06ae2eda625cc7718955b361b08d02ab8f571c6f851cb8e22472ab65c4fb2c09571eae38cf28eaf1f643ab56c9902e2192a16c70528595b1e37f87051d2550b60a9942cad8b080c06e561f881a1932a16d61f0b652156a168854ac23163c390549b8dfa13cc2ec8da1234d31be6379610a84f17649e792512a4d3a2e6b78355155d39de73b85cb156e509c7364e779d1639dca4d8ac099af371c8d34c8999120e6c66b537b8ade4dec88156c3899238dab60c56f2c75237e46f85faad7f17342e98e869913173464456bd8dfa1bfc65156bb8b9a174c5574dfd8b9a37f2b21d64306be0d4c512561fac3e14c296bc06125ad5ae601784fead6f4d2421656b5823a5ace2b08506ad6315642ad84c10bdd5abe1fd90bf217a11dc7db448189961202b56c35317ad5aae1699476ad0f5a1c30c5697ad2e38742b78a82ad335a64714856915115aa63828530ad4f47ec2ad56a58b0a388ab51c0d909c95a862bf8ce0ad3f13ec88e518fa31e17e2a4fd49f0bf5505616d83972829576641b88892bb15a7616d8bd4ad3713ec37456998aca15fc55856978ad6161455153ad8aee4eb48c156958b2e1c82b49c71d0e461c242d1569187f613242bb968fa35a534aaecc6fd0ba65762b46c5d32af1388626684c91c415a2e1fd940ca7cb0e249f28384ad130b6c35b562d85b62f5aac7c3fb23053696b168da52b1d509e0919426ad0f014412553ab8b9a4eaca2556858aee0fec264850509021ffc408568387f657dab40c01b005e102ab3fc6d728191d662788758acfb100430f5617ac2e33541cb8c48acf359e4ab5567b970e0d6c5c556798af615fc71c56779cfa160c7125675862a0e0ab39cd870aee3542b38c357175159be1ab8baeaad359bc6fb54f7a9ee339c68e85771a0153deb3894f72ad159c6670857d19f559be2c18ddeacdb2ed41a98bdcacc70d841ab8ba2acc30d84514556b958e2a3c2bb8aaaaa6b598ca9a956b2cc159ae32f8a38acd359141c154d7acc654d4b248aab29ae39aab31d66b2cd2598ab35ce651cf615c470f56698ace15f47145667884a1942b32c05d00b6065ab31ce390aca3a42b30ce6b0ad6388a6c6c6f30df21bd46c6565f82de0d2266cc4cd099e3362b2ec56d19b9596e93085cb2755596662083971989348e32f865b1a45595e184813d064d296652c8a530ade337252cc5850ad62962b2accd71a32172c6874cd78ba617346824c4b99ae0e5c625565397160e5c5b55651899a58eab27cb9b0cbe2e32b26c385070e0224b22564b810e02241c356498b0e15b42c18a84ac8f591c2ba85891c51591e54485711561591618a83170061590e514835517454426267910898df0e54637564186ae25eab1fc3150dd158f62ce8722ac77172c9d5910298ef0e541cd8c769c6713342648e32ac7313242c185f8ac6f174c37e9280ac6b19ac8a556338cd61c82b18c5d30ada49244ca4dfd8ba637f2a8cc3b92a31545ea8b86b4ac5f17646ff562d8d0e196435a562b8ca6193cb14c4c30849589e2e9856d222158968ac824aac47160c32f9500aacb13c4ab255f78e4e57da241c4cd011e120ab10c6570c392c3e43b86fb0d0e174c587561f9036209ab0ec1c10355430686090cb086a3d22b0dc5cd22f131c61cd8c7098df0e6c637561987362bfab0bc395073631d2b0ac04701e20282b09c5d90b9a3a42adbd5b71c0d33466688397188958466218397199d583e26485f8ac1b0c3ca2e52578dd6495ab05c0d9035558262278449087a42cab03c6690c31581638686e8ab0356048e25603861e1c2c3745185a30a515aafec5bf2bf9580627895ff89de3a22afec1ab071130fe1fd919a960f30fc5768397160d2bce1ca839d07362bcaafdc1230a0d576639a95d90bf157e637d8734abef13c4a0655f58e121ba2af9c08f286d57c62b09594abdf006c92c55ed8ba61cd2af5c70b069555a62c18cda903b20f440e88130dfa13bc2e99568abd30c3caf3c70f069d57962cb87090e41578e3379072abc31c24a0e55df81f60bccaeec0d704215036376940cabb71c440b38558abb3131c34286c6abaf131c34286ca8093012405455d589de141aae9c3f50dd1574633495c30ca21b34a7a91d8a99b00bc00e94ccab9f03fc1794c3f873e0e6461f55cd861e0ee41c253b7811e4eda242c08f10fe200424254cd87da5332adcc40b0c3d568e02480a2ab37566c68095b91bf1566ead1959aab970d845e855c986c230aaae3c3531abd57169de944f02ce16aaa68d4d10a15570e334861aaaaf) (q (ReplayFast.packedGroup 6 0x3ad272acdbb07f636c26a2cdf319ea3514722ce3f07f63a0a6f9cde71be60fec6fd4cf599ea0d847304e2590ce21bc406883d1caa534c7128e452c1e39f272acea51caa5b0c2fc556982ce0d22a99c13106554e36a2787111b571b9c1a54da99b5617646d44df98dde4e326f2d6731ad5378e6f18de51bf215dc7064de3aad215f42bc8de2aa6338fc74185771d794f2e6c687189a3f347cb794e119c2a38446f38dfb1c124f2c8e4524b9a2e176468650dd947a0d7c5cf4e6f8b9a2f5255cce650bb239ba558d6bb1572176455850b1aa665a5a560cac10b962ada813c5d30b9a3042705c7130dd1381e027840b028e0c1c947494597ba251451d4dd3928a288a528c3a514a136fe5ee8bb506b228ea6dec3651b330d6c5124d419b320eac6a04d9d874e0e9469d4023804637b40e681f49b2f30e46a2d5a7173d350e6e18dcd1b76374cb488db09a3f381c2e68e0c88f736f42ec8dbe86f70e341bd41f584ee5bdc15541279afe357c6b58d512d22361a011cded04f609dc0d28245004607d4abd81a51bda09dc13d8245004607d4351826301b24e74443847b024e3336b218b8717160d6451148878e16221a23dcded034a09dc35180d9273a130c26284b904f6098c122829f004607d42df82470ce602241358685038a171423d86e30e3a195c68f447b8b8a170c8558d9d0dca1bc4384862f023651f439186570c2e333423d8d4306a643745d28ba7199e2ea26a1cd451bfa350c39a8d9711120eac3de92fa9b3b1c7432b8d9c83eb0f0c0fa86a304c603649ce834902be16fc855410d821a043c37441f58e1e07d26f4c6f32db9367e33587070ca5347e1e4801f022a13f48868d1e9b3b0f2437481130abe170c68fc5bf1b39221e189834a8eaf07f4acc41f5862631a408a933d0699008e6f681a5048e0914339827b04ee02244438d9f004600c43ab94a2804706946f6808904ee09ec33988871b3e18641228e0b0c8e1c7468f81a51bda022413b8673110e1a7c13d8d9f0c32008c20084031bd207d4ae48e4d17de30345ff8c392dd6308a726c36117b6197c5e64de9848a393268fc1a51bda022413b8673048a221c13d8d9f0c32382c323871d1bd133366168bf1183630946008ccd181d346668f8d189bd337b433981a523720a7c044827704f6221c34f8d9f0c320fac011840107de492c34282451c16191ca3b928f067e0cec2018de89c8f2fbc6068565183137a61228de9277a156c2e4856103ea391c88890272b922fbc6118bff2d223032813c2451739391e61c8b9f1c8e57226f4d27903ea1684a9a90b1212e434c87690e521c23f2c81383d708ee14b46f44e0b87d6194c3abc7070e1e0f0a04ac4610eae02526cfc247048a185c335863d0c7218ec7058d9f0061492e0fa84e29c170fdc37383c30696492c1e648879bda0a7c0d282470ce609ec13b868503660a1435182630192036425c84c522b6130c9ce8e0b0c320fe420083ef080644dc2df90ab02ee54c49df94a90b42221c42d9071a0e22fb2443c5a12a6a216c7a888871f9554c612283190dd209142df83c30e120914a8b95312ae656841a98baf174a2eacab88ba8ab432f4c5eb8bcd17a255c626793acaa6309145cb910b17262e345c88cd92759545e5cf957117bd382e06c82450c2e0fdc2e286e30dce13dc27d85bf0696195c0ba8d9d88f6382c6ce90dd06a62eb45d28ba7175633345d450dd86a62eba6cecd451bfa365c6a183ab2871350e69e8d3f1a825a446a14d979b2a36746cb96911b31351660e962f1a89382e61695711c1542ae06c80c90431382e7028de71be638246fd8ccd8b965a4223dcb9f172e5af46628ccd2caa33647e290dd2156462c23d83a7193d37b633d84bf2a2e18641f685c508dd367eb6683c29a8b1bbc6a28d9f1c1637b437f83ab071e19fc8bc5517aa2e0a943609530aa2f195c2df86850c2e5bb4abf96070d42545a723c3612222391cad08de72d2237caa8bc5c50cf61174a8b808d054e5bde07d82faadeb59545cb56ed8cf612fcb7686a30d8259b2b79cdf11c0e37e4b488de4acc30d8cb3056f19bca37c46678df8addb0b24b36c1cd054d545eb3695c92dda0d8461a951717fd5bb65ed9517179d5726ae48bd6acdb09145cb910b171e545e266867f2a2e081298ec2230f31346e265966c999f132498e4ccd9a2a346c6728cff2dd633c2662cccf198a33346638cc92dd71734b484d1f9a3e33a467a8d032caa5a4276aced527c15b3602e80d1079a0d22b3dc5e702d6157ab36c67f27c1598e33f9256ab6b1bd474b553185520a9404b8e6d85920bea726d64f17390f0e62d8e6c834b17140e1827d0cee19ec25f846f1c9a0fb41fa861f0c3209141e181a50cde39b270cc4cf1c66386298ec3fb0aee42fa0d2c27d0cee19ec25f85c508de0fd41f686190786187c12280231c9a070c04581a52afe39b20d2c6a325de031c0d283869cdb59b45ce4e4d838609f433b867b097e11bc1f683f50c3e186412283c318b5391eb668dfa8787008c13e830f2b6a31a41c183c325de37643608097054d316eb31967a834b06940e380dd05920a9a0e1c5c5038529fe33f8c5a838709f433d8677097e29fc045846f00462ab41c381a501ba0b9c0e182a69beb393472a95311c8d2ab61dd931c94ff025c17582a68ad329fc2b4857f0aca2ada53fce6d155a) (ReplayFast.packedGroup 6 0xc3c0fe81f1070a5c046ec83a11b9627a239dd087038a072c09385bf0b8a170cb8c94290e7657dcb8591bf0482516c6c6970f27ba1a1432b93cb10ca443c6f991111a665aea39dd1af18b65c4c6cb96ed061e19d439d83850d0a0e844315087838a049c2e285c3232e0b0c163838729e537ce8438df2ae175c74712861eabef5c9cb854e459be63914afb570f8d9619dc27280c705055a8e06296a2ae175c64b89971cadef07940b7556b8c3655acb6ac0510c3150a63349428a4cf035c93354f3ae1e53caafbcc971cc23a0cafb8eb0a9e7187c30d86c10cea19dc1f682c308de36d606482f2824f081c2e18127039a17140ff820303e6072c92085ab1b6a505c17682a727e2195cb6a97190bde139406e938300ba01841ef86852dee3f541d094f2adab036c167970a9b6b5b5409381cb03e6080c2e297252e4e0f7c8df8db507a15c9ea2d97192e255c96b6a81270b8a5c3ab90c22f2d0d5b560d281cb03fe07148d7812722fe07cc10185c504965c5400b80152daa09fc06e97198d2e555c33a56d5ab9a16ac92083dd070e0e14a83926b0dce1b9418b805102da1864b5886570d8a54d4b6a97191fab3f540c081791e055b56b6a972519cd36d606d82d51b695c7e0f2811102d95c662d58ac715562a3c6678a9eae1f46e4a2d86770d824f729b8c1e7079539f601593709cef0fb4018412783960cac0934e2587da3466aab846e824f17140e681271a313836706971f2e413466b8897192e39339eb878b9e824f0734b8885c503fe080c0e281f32b9a5c5430f808904fe46040b68ce70cea44bca66846f097a5bdc2d58675225e533423784bd0aba186c32b861f07f2570c0938c2d1cfa4f2c68c88671c4a203473b4ce78d2e529406e41278c36195c2d58675225e533423784bd0aba049cb6a8c2a824f5c946738c232dd2049ab92d457204e494ab91c3ed0c3d5c86603857d17d15c7e2bc858317c55c7633a95712e37006c01795b8ae335334b8a95b908de006cb8bc0db05055c5633b867b0d2e5c4ea66846eae230bb41554e459c8a3982b87c36314795c3626d86caa5f70e3c97d570b89ca4e0ab84c3f508dd5c1e3738326ae0b0d3c1a581eb02dd5a7e0c6834e9cf732341cb8e7aad075a7c8bb4e7b9cb238e473d8ea30d065a0a093c5cd024d5c0e3418bf8ad3f5664b4f56db818a5b6aaa1c6ef2a85041615c8104ae03059c8e593bb2dff0b4413156fdacc22e2a082c37302095bee2608426adf337741d18d92adef15842ae9534a8b719d433d822d2ae145de183945aa12b0d6c6a7cba90afa353a845cf4f20fe42548bb906e86a30d441a45087987238461ad8bb69a87350c1d290ae9be737cc7084f1f9e3e421c21a908aade710cc79e56f1a6824cdc36655ff89fa046a3bcc7792bfe39d273ec5e91cf95bb66cb8da9198a572c5ea8bcd179e5aecb4856dd8d2a19d2598cbe316622fa26a7cd4d1a9e15e46a856cd8d063002afbc3970d0657da9f8c6cf27e21b22b61cbef181a15dc61556bd97de30ac2648bfead7739bc5eb55a1a23a557cad04ea98e1e492c3744d9d9b3a3aa2b52cba506b62fba697c3a51a5d5a5e5e68361171959e61f59480acef0facaaf527d976e2f2c1d18bdea17b42f493e8ba2ac9355c433a5647ac92591ab39d45710ce2034ae5850509de3ad675a8bd2ab97572c5c85079a10a411c1439078acab0d3cb17c1150dd1572660794d31849569e06380c5079956860968326a1af435c87990e8ab331c44441559196d60d845b855718cf655b634c828298f331ec2bc8c78aad719ec935861aaabf0c2c1868030a4970c44925553180be034cb6651bdaaba46f4a2e4c7d98fa32342bb8c868a8b1514a5bc5390dd15136b6491c09bdb37b433b53f189721392925c313006142f61d383ab1771422616982629f6f015ca5b4eb586c22e4a754cda30756352a744c4c90c0139562e98e88957355b455c4e0dacf255acb528e7a86f30e941c691a724b60de26fad44d06520c2c0184db589ca1b2a6d4d5c9172d345e2e685d32caa0d847444a01940227d42e589ea94fb276c2b189ea94f729ec53e40958e2213f418986e88047008c2df86971bda069404a93db0cde345a69ac4f30bb24702699c7371a661cd268fcbad0b9a2eba04ac5c3004616fc34b8ded034a025468b861a9a3b53dc1b08de29a2f46e491e86ce99cf33cc68e8d011a2e339c925969099eb1cec5284cc59a3e3832528cbd90cba2f3239dc361173219745c6409580461a5c34a8ded0ce609ec13b826b034a06cc14286570d7e1b0413185bf1caa073415582450c2e025423dcde329ee0d84a7b8c0d2b9215dc5f740958d0a33d404a847b198a59846d4447b928a29444314095812a33d4342847b1b5233d434291110786172467a8cc51d5237f4ae4447b88f634d41d2838d0e7622243de92fb19e634746808ccf19cd11ee888945710c621941d083a5221e11ecab48d329b535bc4706447ba22236a423d96af1bea17346da40959f6e42fc84490bd01c611dc24f809507c20f9c99b90b49a8b54c4ac8967699eb351467a4ea982ce576c2ae84fb084d33d67db90bf217a384423b8cf49cfb557c75e4e55804616fc6f6827704f61a5436081a50b4216ac0e682ab048a39f269ace551b8534ceace83a51a6a17346994e7d84c60f0c99e95688e771cec9f88ea90b9a))) (q (ReplayFast.packedGroup 6 0x86c4f5895901aa03442f889bf1222017c02e8a010bfe25cc8379025141a095419a8361117a25ec4d581332a3206a447189912076066c4fa4225843627ac08e891114fa276c62f880d106e28042fd421b81aa03442f88911003e005410d8149028e08942e989730bfe274c02e902500be41bc0bb83350382072481d8fc91163038401a928c844b007c00a821b028e052448889bf129222c411290ea916317fc4f4822586c207fc4cd421b937e28042ff821b129227a44ef811d00be01741b0835706c6266c4b488af0692546409983a1130e23648e291c70efe222210dca010bfe035406885f1137e2444061805f00ba007c4b9821b044a27cc12a88bb026623840d58217203222c4293906f20760cd40cd89792a32263a458c05d289a409212ac56f02f64092112c9730dfa2444068806100be017400f80150ada434483790252a7a14ac9268225036605040d581772076480c3b691ef25fe095405780052519089610d85ff2b5a22fc09986fd122215b402f906f00ba409403090d10a5649344b981c1039240ec7e480e1044a0d8c45842258ada1bf439294070bf6129c41a910f044a47c48d3421b92e61bf42ff891100be01744aa894d0ada13cc8379025249a24d410d88c302665d3a10dc94d01a2007c0d981ab2076066c49c95cd043551362b589baa1d71c7c833493b86c624ea503c67704d64e024dfd75f2e8a5d5c47590eb121626fc1ab949c937f27d44df964109e61c3c503944d2391527606a80d10be2244447886f12eba0e84442865712025274452575f922243acba2856d0b0626c20d4c0d1003e5d741dc81ff03515d7602f805d06915d6e0cd926091470d5c1b188a2aeb30c0c1c78376aeaf5d14500575581d21802ba9c4ef0a5d5d3e0bd88a0aa7b18cca9e524dae96471419a924ca1d75d1448890eb12aa25242ff85d312b1414e1999052a1d72444875974f141a5d1483380d501a217c44f489d300c2017c02e975320de40948688dc70de2469c39a83390c6625e43878a04aea743acba797450b415d3eba28a010bfd5d3621a90c294032444ba78a00a95722f42e988aea013018402f805d20123fcc3199000a1d75d14ba65067941a174c4f450198ba643ac2e983d300c2017c02e94ab2032419c4bc834906d20e841dc87b50e72263c3b392011112480c95087bd27015d3648e891100c2017c02e85ff0e161c1cba683552e9e281c4df88bd13d6103c2b5859d20ca5d4619a9016ae9f174c2e689deae9b25a42e9897aae97017c02e8ff986660cc47fc57498b06494c8e457458e125d1448e5747824a142aba2d74511d556062e69580ae8b1c441ab88f08e8f1d1c38c573785da1b226cfc70f12dd27f6030805f1b3d274e29089d313ae158c4fe55858c924222ac1d5852b0551d62509474966f0ad459b43b783a60eda8f4c33523d12c1e384973695e72bcc5834dcf8e4a373aa35c10928d55d0e38596d8a3ab0b048ea520f80aa483a975c2b725d55d0631993ff244e095ab9fc447007601a2b9ec7910ea2019c002825292cf01fc4b3573b85d60b9c06e5739809e46040a157378b261c82b9ac24505555cce027840aae6305d4b97c30d064d5cb607e9244acc70e5c16d83da8cb31964b31572b89e204842838781238d5ca616493ec910b2214a2b5727945e0d8c5c857258b9a2182aa9c0972aa55c8e72282f6ade752c479996f31ea15c760b4855b2df61562b8bc169069d5bb687690d108823d3ab39d24b2b31528e0af834ea7971b8c372811aa0a3100c30c50478c8e1ba281fc4f10a1137969ee903e9a9f07bc1e64d438966139268bc70f0ca51cee6a78de4804717140e6873b00460914155861b06561b0409e8f950ce911ee82393cb20a1008e2e1802284ef08fc30d41278b9a361a011c5c5004619a409383c30e1e528c39d95c3048e581c4a2840b00520faca7a869b0d3a1d5a011c5c52e2e008c09383c32a621cec0e682a70112251413b97190ead008eb8b8127128a0f0c6cb873b0b7e5bb40118da908f637b413d8af927ba46e432b861f07f251e406c84bd273a3a8cb3985a11a2e350ab8bc1a50e755c5602781469d47571437397009cab584c72a8ea2adf35be470a571381860354272570f8062069cb26570b89f60fdab7ec30f23955a6e388969aab6b3bb4ada4d1199f6534c6884023804619d26e9c35b11e125166e98944acc3174c9324dd3adfa59846e955a184925682b77c1c12d77541c0f093e4accf092cafbc22b239556f61838c689bc31a6472286ca9bbf377c2b3857d1bc156965c68583172d41de026824aa0eb2e445c683fb171d373e39387291b9d411634a8676a08308b4b8b48838e1a220a81fd45b2e393eb6ad282829f2f1a0cade4f958c3e013c7cb428f9f2a41d47cd828f207d39de0458e769f4707bc1c24f97ae4656e2145cf9720ee3eb414590449f2f3e5c143828f1f453e5e7cb8289208153ce1d28376a7971ccc8275287896e17c284ac6512dde455a843c65d186539eeb7796669b6b036c6da4e45858637ce16486769bc7570c34a8dd9a37219da699d3dd0ce9331616182828e77049c2e185bf03961cec6f1847b237e4254b61473ba10e1cec0e281cb024e16fc2e285c32e3250a491e8e450d96331434c8e7b1a6657dcb8591bf28b636fc045846f03fa07c49434d33a35e5c541e189450502) (q (ReplayFast.packedGroup 6 0xac4a0990f9234203747b680f51dc2114ca03935b1ed5501e041849f0eb54d6e26081e300c2504c87c80dd01ea3b843248f5f22ae153c949d1e91eb143e631d8f730c923d7c31182d5059e1a747b28f610e8648ec3d4913f1eda1acc7d4484b9eb205f49494803894243e442587f32452200c20a87e107c611c4bae8f66a1f30ad435784a10d19210e1f18f67001a0ea47b982b50d5e03ac25080590eca1d8c3e7879d0d1a188c3198f5f0c2e3d74632940b1ec10ea69ad8b370c4e10e435784a107521054bff87e887531abc15a80eb26b60b841cb86270872128402c800d108610643f49229108a20cc403922b0cca1a44a0384d90752175c87c4843801a1abc15a80eb26b60b841cb86270872128402c8ec51086201c425922b09b21a44a0385d50dfa0ea48bc48438d5e189c21c88430cc14d6e15a87a50fe64d6a909c7e90ea6484c63057ff908a1982bfec2c1094a109421385210a9e150c3118f711ede1ccc0ed97fb8d221784417884caff303d40c58078afef18cc1f184af08355fd625280e90d5e4cb403752ada55a157abf9c6390dd137c66f88f33087642fa6f8c42f086a3d1a663c325237e01340a14a5594aa331c1b1835f1be1331e663836519e55be62a085370dd1151e2a3854d239936766ce96f8a49f09b4927947093bf277c9dd4fe78aa61ba253cd24b2775295654f8a5506c229e223cd7f11fce11e47b657f188fe11cc7b557ef856625caa43c0e9290e4462049c0e1012520162399119100a1fd423057ed809e052288cc47322315fae5ec836117315fa65118a2f2fcf049450757e5a8161b7415457e385761a3abf0c399197150e634a864e9ff33fe4a1c53a18712079c1c14b4994362d240918b148b6313c49d085b09bf70eac4524d2f874e34ba6e2cd6d1b8a0e8c6fd57df89e614babeec6ef28a55f6e72286990d915f4ebe98722afb3066c6d057d38c32180cbe9851720e6168abebc43b085e3cdabeac44521915f4e2cf85970bd15f46247975ca1973d2422090caaf9f0d8447757cd89ea5812be5c4ef0ace141abe4c71512895f1e30986cea5bb0e3496e53c18df64f02be2d19d0b6d5f0e372864caf83023c24354c38cae1104a6157bf8c1e1b3abdec6e50ca54f46044808727a15eeead68654af7304ac0b08591032d5ede01697b584fa4e44bd9c67b2f6312fc237554588125512a6dc27d29b65ebe15497ad81e2028abd5c23f27655ea6a058676af4f0e7c42457a58caa5e8e8ab8674af4312fc977579f88d219d2bcec4c325755e6e2d3820d0b415e660c6834caf2f060418f8a22af2b09f43955793873a2d2abc8c74b00cd5e3e5a5812316315e360b6802b04d15e2eb9486c6959315f45f24ac1824a2b8a558cab115822b22bc4c4230ab9479607591e4af0f1bfc39283ab07265062bc2c4cb27c15df632a977d06761ba2bc1c2d123b65e06130823306495dfe29d9156aefb0b44a3b485184722142824c34b069e07acb2a945d02dd3c2e785843f20915dee1858324aef3091430d5673ace600c2b94c4c52e515dde26284bd0ce93e8e0f48fa2a4ef49dc90f577589ea5dce38881670ab51f7e2e6899487fb16fc0d543e587ca11843ef83fca75313d49d4519593ce0dd62779194860b0eac1828374aee31bb43778a56aedf1a1c37d918aaedb0cc4bb5572d81120b3cb96576b857a095a913c257244e54126d5c6e31b55548e2579522aed312d421557678dda2122390c5990e4107b60f685f2aecb007489b562580865892bb1c03900d15d860158140aebf08d4141575d897a51e2babc2310c7a098a144c289055e0b72ba7c235231949de93b82dcae9748549ac5745880600c27c4c08100fe3e228f2c2b523ca2cda916cf651eb23d6c7af922d1ec15bde31991b2a3cf0204157828723cd590615782e4a0a70cd482955f78cd6186aad6c23105960982a8cc0f7058a0beaa87c1112ded52ae25d83f108595276183804d064d5136006801323654a4616492912261511636e861ea80f1a0434652ff89621a4a978c10902e14ac616982669a7f4ac469f8361193d4ac61ad8357198d493609c832aa45f172c2fd51c5a032492c8e55119893e1352875c25d0495419eaaf803102520c9a80cc4210ca53f5e27785672a96141a53ec3072bee5c024fac13d237d213e42791a693d712f423749df8dce1b942ac49db8742215ca2249d3877e0f7a4d5d18d07bd266e30c9571091237924c8c7252831263e5cc83571761261e0288e768e6b20dc44485f90d561cd24bcc05d2c9a044401847e181d61f824b9c053223124e632185ec926b08ac13048e38942149ca4648d981f2016c0f792b09187022416580dc917b129c1f38412915f07649784255901a1fb2112c0e700d5040e4858225020626fc475891112460d5c47885d30ac2018402f805d06920e8439c88851116195c43486531226472448042259216040c2b080d501a217c4488805f00ba06a450690670bf620d4887873907425d2ca8741a9922217fc2e989228207035406885f1137e244402e805b0352065c081822504aa22ec2c3d4ab0bfd09562b78fd4844b1c7c4f4410380ba016c0cb8103115e161c7ea410380ba016c0cb806100be15b47ea88bd295625cc868906f204a3f5ca9e8102843719fc91741a9844a086c4f589bf122206a42b6856f141a50fc45e41a9844a) (ReplayFast.packedGroup 6 0x3d941118339305709643b59470b05309ac3508676b04f3d641a08f64b04b0d040ba962f822658ba960c221056e094a93bc16d1eb14976157828724ee4b0492e52d18a4214b4968535f83b207547ac8f5b26be2cce5998ee0b03347fc3b39819065a0d04c11cf59304305ec0ad5819a22644147b486230c7a10642208f72b0130cb41a094711eb15fc62a78f70afdf07bc2f95757a5863d7ab96d52b1ece126c6eb8f6f08862f82a88c521057e5cb491095111eb95cb63c89167066a056aa86c0110026055c3b58252a9c31f9c3f4916723de055c0078252a8eb190c59d8426a893188c31686a30d823dca6ffc05b01ee037240fc43b087e3db43048f6e8b1706347b743d987b23dc21f4c43b1b350f660b385eb23fe05dc6cd81fd01f60824105818d08763d8c7b785f70a462d3ca3a8dff291a104c40f83d907d251242c552a782ee037c90f94e0a3eb110420a92a700dd0ae604082b9245517ae0b1805d02ee0cb424e818b1dc217ac7b797ef23ea3da425384af2eae3dac7ba8f5f01160b4c06e51f582ce1274215805d02ce062c2f5950d1eda3dbc77080b102c605dc19691f51eea12ac2588f6b1ee2022cbf891a104be3d7a8fac6232e5a192431d8f611ebe3dcca34845523e9543605880bb0942127c25184a51ed23dac7b88f75011652acb9490f91ec517ae0c58ee1016202f424e816702ee0cb42f58f6d0942127c2528f691ed63dd498494ab1ece188c324973f1ebe1d2c90082568bd7062c77080b1017a12740b3816302ee54347b484ad0bd63dc2a86c32d26125da42128f670c461c3c9a4803b067e54347af57f182ce5fc47b89819098e057c0b18177065a0174af78d9b2eae3dbabf8c4ad30315fbe0b380b10176366c07d84a1093e128c2528f631ed23dac7b88f7521f252aababc0b1017a127421f84a7095e3dac7ba808b01ba0b3c7b0822304a247d68fa806eabdf06349374c99a51e3262a8cc05f243e019c7ae8033045600ec018928f1ecd53c60bb818524de3dbaa70c6171eb9526615682af05620ad47b08f5f2eae3dd29a7c21f056203ac26284bf1ee24d3c7b5418f831e3dba9a7c08309420164c0d934f0fd248a48f7922b04a207640ea832d1eb24d7c7ad4b33b03601647b180eb007201ac3a591ff240252647af82b1043e60341288f75065a131425f8f711ed64fe445e81d903aa14847ac8b331eb55266c0d8f6301d600e4035875510121d4c3d5874b23fe1274a4c862305c23dd426284bf1ee23dac04188bd0a4214b42918f591ede0634bc6950f06823d6c7b281d32fdd0b867b180eb056a1abca0582e1050e3d82a4cc49d01d64a2c7b584bf1eea1abc401c80309b14d8607a8d9b1dc2606c01c8820a5a305d47ac52af81ea4aba88cc4ad30123dc2471c8d91ebe03d4a9593551ede3d9c158817f066a44647ae92211eda238c3f387e922ce47bc0ac800f04a1446619a817f043e53fca7887950fd6523246cc2d90fc23dd407a805b081a0b4c31e940b04c6099ca01952b1ec2006c01383111eba0a8c7b78071248e0a1c7ac852716f215748a893b08fc34b44bfc8f5922323d8ca70817726c23d7c0ca8f6f095e03d49aa8f67086252343f3922922ce201c3f0832d06663d9416894988fc3016c0ac815b196a073c0eb81d9010e3d947b882d111b203747b684bd2fe21f829b0c2b5095e18cc19a82570f221e548b387eb26c2056288cd2d1095e4d5c7b3952b1ede10c4a4687e70fd248a48b391ef100e53840bb91191ebe0afc319833504b2003c0ac5119a6ae3d9c07a9119065a57ba88cc0f528e2056c7ad81cf015a075c0ec808725323d947b883dd097a12dca8c8f6b1eda1a9488c581d83c24c9aa31cc651ec14d3e45e92d18a4254ac7b7852725a144ce2909133269e4b467ac81df25a14d3e29085270a5a3dbca008f70a5a303d40c5930d02dd44ce29080d9098a3dc4291852d1ede3d640ca816f0032451a410c0e900d516360398f6f25a2065432b917b0c3901ce0398f6707c64d3c208c0432c4101cea0980f53036016c2508059008a4d3c00683e71ed6518c03984bf303a18b42088f5f05a64aec06e8f59039e078c0f08f711eca17dc8998f6330421dbc38b817f10421632c0ed81b09426072a31c045303612847ba862728c6607620c8527248e3d62a31c6ab0c4e1fa44229350a69f606ca318f750c4e318435587e9108a4d3aa31c0f5303612840398415082618b429085270a463d7c7ac8f7105a6077c0c584c528c501cea0980f53036016c25087e70fd248a48b391ef100e01ccc108f63303a607ac10c0f500b60b24b9493ef01ba4aec7b88f6503ba3d6465a8333115d01ce3f3881f01ea606c2628f710a4617dc38b80730b19607e07586b309b160762fb8f7103c6037415682cf05a63d847af82230c5a094ac0dc43b086e10bc7708f6f25a23d9a421c28705c1200e21d84af10e64a2c20c88431ed617544018f70a933526489b55efabde44dac0cd1571ed1605e02b876523661fe40098464a95b0204a56579184ae1e2c90080012f216056c0892211ed9604e0099488b0236034770980f81ea4872c06c0eb057e602e21d9522b013129c2508f6b1eda022c46c580789123d9ac02c36500dd600e158805730031d8c9adc8330d1939a67348c34a68b00040059344a1f3188c0f184c100c2192431d8f5f1ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x501c2eb84d88c57130c216462581f63d8a2c6c1eb02e9135ea0984d71eca14a47b080bd015e0ab432b80ff253221d425c84b31ed23dd47b5862707ce03dc77095ad06823d640bd91f489af0acc16084d68a530abc15d84d79ec63dd407f84b9253111d6220862d2a1503de07b91370086011430e445f80861872208c0fb25750dbe01c845310421d4c422836f1eea1aac313866086df0364250803908a620843aa88090e961dc48ff80e9058a12fc2628f6b1ee24a2c45e85230a5a14a4311862b0c4a14847b78f590822135423a836e8823188c06c803908a620843a58771058a1ac41b7c18d1d8a3b1c0b7978d2a1e04041a08f5b28e60dbc7b243ff85a61a8a11dc05f067e1ba49478115221a13fa075c3331eb101ce0758f7308223da4a958f6f087a062c11d8f6500e647cc7ac8333174901ce0758f732a563dbc2088f6900e63db48e8861d065a10447b480eb1ee654ac7b780731eda47447b383e3087a062c11d8f65008608ac9238f5903ae135c3b6876f108a1fac1ff8c610c4642247ba4411aff2062c11d8f6501d63dcca0980f51eb210447b881e32a5613047b792991ec6117c19983d70b19117e0c5805b01ea078ca0980dd05a63dd494c8f632a563dbc11d8f650f6e1ea43da876703c6075c19983d702fe2cdc0ad8f6d0a4260c2208cf590d86117c311818b04763d947ba87330b92075c07a952b1ede149420887e1106217847b6976522491f860c5940b1ec21b0c7ba84b104763d9439980eb1ee620cc3f084b51eda1aacbf147e19066062c3618f75096208ec7b28733058203ac7b9941301ea4a647b186ad0d1d1b0e0c592af2b0916360bf91ea88bf3dd4258818b04763d9439982c10b923d640eb80eb1ee654ac7b785250822117c25a8f6d0d565fea22fc4b1031608ec7b28733058203ac7b9941301ea4a647b186ad0d22213441785e11eda474490e8620882354ac0c5823b01ae4abc13089df18350ffe22482df8e2e198a0c5cf5f01ea0b7c7ba807901d63dcc31482bf032a062c7b78f590e2e0cd412b8795108e0ffc8e88b3b1ed90ffe3148f670892198a16fcf5f01ea10447b1952b1ede0ffc7b484c305be3d8403c8223056203ac7b9941301ea016c0bb818b1eb20cd422f825101ba1e4416a87b91eca0f5c8f543ff81d63dcca958f6f056201cc316843d1eda47447b383ff03163d642938335244d0ffe0758f732a563dbc0398f6d23a23d9c1f1843d0c5a0ac407a8071248200cc7ae821f07fd104607a8411032a01e2208c2c91ebe504c07a84110b1a0f741a4979d22311636208832d1ede016c0758f7328265ca47b882c901ea0bec8cb86c3050a3db42c68f6909860b7c9f78dff25763d847b281dd1eb2088c7ad8525249d10467b7805b01d63dcca0997291ee20b2407a91f31eb2149420882fb232e1b0c1428f6d0b1a3da426182df27de37fc7b08f6503ba088c19c924f1eb510467b78f730e460f747b283310e2e2ed2075c0f501d63da43f084111eea3d9446c8f6326ae0b24991952b1ece3dbc21888e31ebe0cc488c91f31eb2149c0eb84d70ede1faca82948d093a512288cc05b0692077c0c59247002e0064b94938d02dd238e31e97e481d703d40758f5f2eca51d2075c0eb1eca093407a952b26aa01e489b8f6f1ece05dc0c5801d1eb20d24a73833903ae3dd45d284431eda544489048d98fc23dd4a958f6f11b212b42508f711eda1afc89f48d981ea4d547b388d91ebe1f847ba94992266523447187e91eb247bc8a344118fc23dd416a9119226608ec7af80f52a564d547b78f67291a1fa48f784111ec60ac44718f59228f47cc0c5832d248253fc7ae441185aa0f74936423b81ea44dc00d82d104c608ec7b986430c7a3da43f08f748477011420840eb81d608ea59dc6ab26a1278e57c8f6a8f9311342e7c42707d63d9a26bc52702fe056a22fc2af039e078c0f081dd03be3dc47b28f5b1eb20f5c1b98333196a0ec43e49215115e117c7b442df898603d402d808928b20b3c7b280dd25760af40e781e303ba3d647b88f5b067232d422f876d0f9a1eac8f794ff1eba08b426b8f6307ae095c1d8862306da1a8c14186a5050a0b7a26bd17b053607dc8cb445fa8e24d342908f6f228e0074b14423b80b603d4a2c8f61056e48747ae821f00f244dc0c5801700663d649f783351ec60944143823b0f1903ae0758f5f0c862cea075c4bb1ed612d47b684c1093a016c07a81e1261a3dd40758f6326ae5cb2075c2bf01ea48747ae821f049a015c7b580831ee23db407586af13c63d9c6eb92cd04a21e343ca923b0fea2024915845f0b9e135a4f1cf5d043e093407a89e303164b347ac825123de51ba986c2d529ce130c01480dca5b3504c31686291ed24b647ba52cd865a03d47af83351eb24b340c5930cb06b188cbfe8f6d05963d841628f6305a63dd402a82ad280a20cc349983381b6035c3998f71306318342f857fd85963d8404082c51ec60b4c7ba8055055a036c06b80eb094a1abc3b287cf0d221ccc2f98f70a6b73dd435784a501d6188c15680db0a425ff47ac805503ae45cc7af82cb1ec24d6ca02517383ae015419c88b5245648e491d800f04b122d6004800b1169210e35780eb055a0b441668f5f1ec260447ae874322e6210abfec4212ff9524e0408223292560be90e8ee0b05b0ab416282c71ebe) (ReplayFast.packedGroup 6 0x41c7ba85e101be44fc06e8f6d096a12dc2598f691ee23dac31987330b5e178c2918f6f0342213497f41a1a27e3db425b8f7109663dac2d780b10eee20bc0d085df036617d4a9245e3a7fe44642f145e19eea04447ad81d30a523d7c02b807f0576491c8be8763017e48ac8f7882f245249b429085e11ed218cc20d80130ec1178629081111eb6074c016854f0a863dc47b787330bc24d047b6526d82223d6c03f82bb03a614a47af805722fa1d8c419802d24da3dc4939863308523da2939c73305764bfa936c5291ebe04447ad807f03a645f4016933324c73da431994e4a2fb044c08884b1095e12ac7b88f691ed645f4a5552479eea14a47af8057022200b4083962f0e1a1c3c0b99247094a12bc7b691211ed1491e3118f751eb6074c03f82bb0ec620cc34987331ee25ddc00f8025020e0374823c20b0be114a608a81130a520d1c374464b8c961ba2294c02b04c10aee156802b0a520aec13046c3820e22bc0ae8f710a42149c2f8860b1edd0aee9238f750d863da429480bd02020094083832d0626498c311863d0d3e411c7b99599022a3d642f98f71115e45a43b78f6b0fd619cc4188f6108720aec7b652638a520ab4927c02b04c5491e34286750a520ab4015826105823d9434286c31ed214a405e80b9015e0ab4080802b065a0d041a18f5904c6188c3268ec502f626d40aa8f6722ce448c30b87511eda3d7421d97628d870ab4294802b04c2491c7b584bb005a0c4c36152478a521174016877b1eea192499b477b8d0a19d22ebd1691eb114a67af82bd1eca0ac47b180250a52007c9f745299ebe0ac47b182bd1eca0ab499f82bf1eea12fc7b584c31ed20f9c2628f71056e3d8415e8f65017a04041b6837f1eb616bca39877b0ff2119215dc529056e3d7a12cc231005e109c25d867c80eb18a415f82530f2a20243e785d68043188c015801b020e44fc0108f5902ea05b4a33870d02ee08d48ac91cd1ec23d747af80751dc2493c9604021894a44fc3118055248e00847af82310c863d847b9808105761aacc004021a48e009c010810704b202040418f611ed60b0c25d9294a49f48043a5921e84b30afc02a84a5227e0874915923b066a0962923c027004207640eb8f711eca13049f75245857e14b4319982aa44f129425784ab1eda3da47b5808b10e947c602b8223010244fc19891f125423d6c91d93f705723dc40eb8f59022257bca7887dd1edd451e1619146a3eb44fc2638f6b08f2127c26951f3859249128f5c685081a19447af862300e63b8421f84af030a44d4bb6948b0e863d947ae8f61058e451a89ac79524021fac3a58415000e01b23ccc18d246901a621d84af00d2076c0ec8f651eb20b1c1ee87990c4644d23ccc2c7087612bc3cc913581f644fc083932705f606343528f6f0a4617dc89a84188f3318cc7af83412a2901a621d913f095e016415d8081107e1d2c03487990c663d7c36e91ea8f33020415d84af227e4a8a034c059227e1d943f5883f0e9610ec083862310e620c420c80071eb21484034817702de05cc189811518d109c616282f7050a1a14250840d097a1e647b5928b0fc61fa490687f51066475432091f31ec20aeca9687410d2609c41b683af033a3d947ad907d2ef947ce25e8f6b25161fac3aa843b227e0a6c8f5cf5d007201aa8ead40b04c645ee7b0821d04df0aec1374799a27e041c31180731dc210ec3cc8f5f058a1b74a05946104c60bdc7ae8f61098a087414280391eea0aec13792e50f351e660398ee10c46128489f8059020e18cc7ba84c505924c2c7b2917b253e03747b0808704461e647ad517b857a01747ac81d72585236619c94ef2ed51f868f79468839f1484212418b8fc23d72083c8d91eda44fc0838f5f039e062c0ef81e11dc23d64ab78f64a27f03a47624cb5803a01c246ccec511b244fa59dcf7516763daa46cc8d903be3d6259dc3f129cd236659d81071ebe0ce446c876d23de041c7af8339196a3dcc0e780d71e0a53b495080e71eba3d847b19147853649ca65ac1071ebe077c0ee81e11eb23d6c7b2833916762364931876d22ce00148f78751196a188cbb5513f83c23d92899c0d9018a13a2763c0e71d8b01cc7704771856a1dc265ac06700da03a422684411eda289e7b3912b1ed123660ef81dd1eb2480c7ad445f88563da2146c7331479041e0ef8073020d09b63218262846705ec77041079eb23b840bd81e11eca078c7b881dd1eb6035c119826304c2117c311832d1eea480c25882c10eda041c3e6883301ce2362119c1e11eca077465a8f5b01b2035c06880cb1d8a3b1c10e8233045608c47ae8f6107160dcc513875703ee2b545dc8399037e1e1c398828d04da5d2c3cd512580723d7222fc0d704c618f47b995851ed20314892845f1dc21104515445f80e2521422f512581ae09840b18f59224a14b40f18f70a24b035c13081631eb23dcc19682630c46073c0ad876f22ce1fac3a880731dc211040368007082d446641787e69677077c4efc17b1eb1238e25784b109563da47b8977f1ed523668ea8f62906314b420c47e18c2e3d9a3dbc29b05ed1dc635682e48d8756642124107820e01fc0e78333241d1a469848f668cc30184a0980dd196e0ab416882c71ec23d7c7b1822325b2094c3ca87cf2605175e15f849d098212d425d86911ee23db47b5845301d2)) (q (ReplayFast.packedGroup 6 0x3dc429d8f6f00ae05648b3817d08a21d443bb47a7a27e00b42138623084a13f429080571eb20aec08081d9094648e403f88b51eb63d7c08b864a8eef3b1c037477592723dca3b0c76100d51dae1128761800a09420acc0571eb20404290853b02fa0562330d3450f15068602b8f59020200b40d082c5058e0b0c7af8f651ec2109421385210c4651941d9c76b28d1068600f8025020e4a520c7c025020e063c7b181a11ebe0ecc95440eb80ae03aa1d9c18f1ec606847af82c500ae3d640eb808100aa0aec015849d0982130c05f87631ee23dd43e5883306e21ccc19686930c4609a20d0c0571eb2075c040805505760ce41d9849d0982130c05f8f711eea1f2c1b8418f80ae3d640eb808100aa0aec080802d0cc23dac0c78f5f06721d840d0922b093e12a40f64761893a130426194051ee21dd47ba418f831e3d6c08c811700ae3d640eb80550056192c3b080db093a13042618269280a3dc47ba832d0eeb1f341b84761831e3d6c08b81190c964b22330c18f1eb6046408b802d097619847af875b8c96109a330c4bb0767015c7ac81d7057604040168223067206843cd82728343485491d815d25ce51a20c7c0571eb2075c1d0826b020206640c781a303a6068491641d3898212ec7b885af1ed5068604082bb00ae3d640eb805504d606640e980bf22ce5014419802d005606847ba83b30c46190c9808f728767015c7ac81d705760404016842d0a420ccc91c41a185a619240d041d380ae00b4015849d0cee32fc32483132bfe10b20c7c0571eb2075c135808100aa0aec3ba8777242a02fc0c78f5f03a60dce169867683a7127402b8f59005a007c012802b020e03740d086491eea12946cd41a184d210b4196852128e1063e3ba923b0446044619c825080af063c02b8f7505a63d7c16a8f65059e3d84990818f00ae3dd41698f5f02223d6c16a8f65059e3d841b98223057620ba02bc18f00ae3d8c16382c3058a3d947b08f5f03421e340e98623066251a20e9c1a10f1a063c02b8f63058a3d7c1638f6505863d840e98f69066244f20e9c18f01b64b220d0c1111eb6063c02b8f63058e3d941618f6106e60b147af822305761d8202bc18f01b60454089802d0056015c7af81a11ed2192c216816904c906860888f5b031e015c7af82d11eca0b2c7b0837303a63b1c03f82bb03423b8402984af017e1f2c1eb83b323ca1ccc0f6cf6d224e3dc20d0c18f018e006489b40579d8e074c0c780db02223d6c03f82bb005a06847b884b100ae3b840f68f6926223b1ca568f61059a53947b241ed9d8e18cca6798151eb9015e0e9805702223d6c03f82bb245648a43b191ef020e07b47b4863329121e2c0098005065a106c8f1852102ee05ca0f6c1d302223d6c03f82bb031e036c08a8113005a041c0f685cf22c64c3c7b985430c5711547b745cf8eb625cc31185298076173a0f6c02d02c210920d0c02d034212942578f6d109a3da20d0c0571d8e074c0c781111eb601fc08a8113057600b43b191ef03423d940e981111eb601fc0c780db005a4be493141a181b6031c1668f61044652240d08f6883a7063c06d80c702223d6c08a8113057600b400f8025015a02ec0ea81d31ee23d948a8807305a23dd47708f5f03423da4a91843f1ede14fc0f641a1820e19842a78f7322c210b20c7c1111eb600b40c7862b1ed206840ea92f91ee10686012801f020e063c06e8d9b03423dd42088f630d5e129406f85291ebe04447ad807f0f4e600a426c54f22411e9e3158f69031e00b4988462b83423dd4012801f020e063c06e85291ebe0aec06f80731b36178ec0d95231dc1068608a81130dd2063c31586a30d4a041c0888113022a06847b285e31ed6009400f80dd01be3d6c15d8101068a0f441e7836d07a646447b182e50f4e1dcca398f710aa25fba315c1070222044c08a81a11eca178c7b586230c8a18ac7b445e38ce6178c374462b804a007c083818f01ba037c2948f5f0576129c0398d9b3036524477045e3868a53a20c7c18f03423d942948f5f02223d6c083913f0bbe3db47ba84b5096e12cc7b48f711ed618cc2d780731dc2039c7b183dd0f323dbc21f91eb1c61063e24e85291ebe04447ad82bb031e07547b884c5098212dc0398f751ed23db47708633303652420c7c49d0a523d7c02b81111eb601fc15d80190ec648ac3b291ef24521fe42f18f750c5612ec2598f691eda18ccc09849d0192105443984371dc2063c038462b82223d6c03f82bb093a14a47af80570eca1fe433a85e3893a130c26284bf1ed23dc43158f6a834314a47af805702223d6c03f82bb03a606842ef85e3093a130c26284bf0eca3da47b88f6b0ff218ae2d7916e8bc706842ef81111eb6074c2948f5f00fe045408982bb020e178c31186451ed221347b0862b0ce63dc47b584ad0b5e605a426c2bb04460dcc3a1882f8f1a1d8690682728bc7178c0898115020e18ae37485510be5178e0d085df02223d6c03f82bb03a614a47af8057005a044c08a8025003e041c06e85e30eca1fe47b887611ed616bc374846507ce3da42a9862a8ec33d6c02b8673263a3d822f1c5e31ee212b47b48fe70c55178e08385e31ed212847b686a309c21ba42a885f08bc7153c31545e19b3603722efc01f004a041c06f913f01ba12e47b641a182223d6c0e985291ebe0aec080801f004a) (q (ReplayFast.packedGroup 6 0xede1d981171ebe015c7ac82bb02020b541678f651ec2075c19c92aa822f177c02b8f59076e0b147b18ec705a23d940eb80bf1eb6046408b96053069177e1db80571eb2036c0068f7100e23da42ef85210a4e50047b745df876e0b147b18ec700ae3d641688f6503ae0b2c7b08081057604040159239065a09921e3c17b00dd0ede05f8f5b023200b400c801f004a00ac1308ea904c50ece0388f6900ae3d642938f6f0a4200347b8860b0bd1067e25e914c82af46847b6411b8c2e3dca075c01f004a041c06f913f01ba12dc7b6400d8056055c7af80eb05a200341968260801b055c7af80eb05a2015c7ac81d900e23da429680bf1eb6046408b82bb020200ac457876f0fd6046c91c800d0836188c13483430dd1046e015811a81d7055c7af802b1eca03ac0cf8ec71ec60b1408dc11b0573188c131419f9eca01c47b4810100ae3d6407588af0ede1fac90a81571ebe076429680bf1eb6045c02a82bb005648e415c800d1ec2106c1658623076209a47ba93bb0e6627b20abc157033e3d8c0388f69076e3dd431983b300ae3d640ec852d0576040408d88b524710ece0388f6900ae3d6408082c3058e3d847b28339076622ba1dbc19f1ec6015c7ac81d900e23da429680bf1eb60aec08081070592177c1d887e5247205dc19683391eca0f7407d83c7034e08421d8c08101063d843398f6a833f067c76241cf8c66063a0cfcec700ae3d6415d81d92585063e9ba944d083502fe0cf818f1eea02fc7af80571eb2074415d8025020e0b242ef81cf1bfe4b0c77041cf831e3dd402b8f5903a201fc0388f6900aa0aec24e84bf098a12e43b28f6b1ee23db43f583e70a5a606c209419f80ae3d6405f8f5f066a3d8c0cf80711ed2007c01281070bc2073c7b142e39ee23dbc2629400833f3b1c0c78f75017e3d7c02b819927963d640388f69020e036c16a82cf1eca3d8419c8873095a12847b88f6d0be6490c27e923e831f02fc7af80571eb207440388f69057618cc25782e307623d8c763819f0672063c7b243b185c6036c0388f69017e3d7c31980571eb2041c16182c71ec23d94111982d067249142908527033e3dc47b7913f07610b8e0388f69017e3d7c31980571eb20b8c19a811a85c7015c7ac80bf1ebe0cd40cf4219a5163daa0cfc0711ed212bc02b8f5903a20aec03f80bf1ebe18cc3c5411b80e23da402b8f590202007c012810701be44fc06e8f6d096e12cc7b891691ed502fe01580bf02363b1ca6c8f628237066405f811b00ae3d640cf82cb05a23d847b2833310e5067e05f924e823701c47b48057003e00940158107093a12bc2568f751ee20b4c13480dd0626046c27e96da817f06640388f6900ae007c012802b020e067c16880bf1ec609841968313023613f40e7849d095a0374b6d8f70839f015c7ac81d100fe0aec3b48ec4817f00ac92c807f00ae3d640e882bb033e0b44171805500e23da40e78f6d094202fc8b38101020e0cb4c04920f115e149c0bb8f711ede0f7407d860b0431073e0cc819f05a201c402b801f004a041c07f91f3039e0f7493d42e38c4601c47b480571eb2040400f80250056041c06f913f1d8e03747b68f63096e12cc92c8f711ed60cb48b4419f80ae06649e5802b033e3b1c171419f80ae06649e5802b033e0b8e7b1925906260d320cfc0571eb2188c7b2862b1ee618f47ba80eb00aa01c47b484af03a20aec03f87630f9a040491c8521076e149c7b7852d1ee220cc01588731ec2067c1b68283050a5ddc34980711ed212bc02b8f5903a201fc02a82bb020e0e9417186af076317c43048f6c833f01c47b480571eb201fc0e88101057648e42938f6f0a5a3dc4907817700aa1d8c3e6875d0ee60ec4361819e90e701c47b480571eb201fc0e88101057648e42938f6f0a5a3dc4907817700aa1d8c3e6875d0ee64c7c96986c383660f4c93f43b783a20b2cbfe8f611eda60cc1db462b9eca06640388f6900ae007c01281070cae073c169862b0bc3127425085e08c57015c03881990cae073c16985df1eb2074403f8f6900aa0aec08080bf22ce03ac4578f71098a1b0a0e7d3cb0c99068625a8f6c82af015c19a8f5880e301c402b8f5902ae05620c7c2c7059a3d8c7b08ec72959055e0ab81a100e20cb402b8f5900aa00ac324864324b256b41308f751ee63d8c7b082d10d5a3b1c7b281d7031e50141d187ab2c81055e76280571eb205ec0e780b1017612740d0862300ae3d6415d8101005a01bc212852102ae459cb9e8f5f0c92190c7ba8f7311c618aa0e7c02d093a040405d80571eb21d2c3b381cf02ad21367b28cb71ec120be02b8f59003e0094083882e834300b40d08426905f4c6c07f8f6525320ce47af47a78d4a1abc9858f7489ab00ec89f948709aa3dac238912e84670dfc7b041a180e20cb402b8f590056036c1348159866a3d7a038c15909823dc402b8f59093a076425a8f6d227e040415d84bb1ed6020c907817701920064038823282b300643d38f6d02b244a4770415983423d8c016842509fa148421380571eb204040ac853b1ee207640ae916702f63b1c31180571eb20aecb9e8f5f0c96192408b8f751eb612c44b3415983423d8c763802d084e188c21284fd22da015c15d8f6f0ab205f40ac91670ea25cf47af86431ee6115403747a780e63b843d381a11ec51e9e01684250f4e) (ReplayFast.packedGroup 6 0x13147b8849d08a644fc16484751ebe191c03585d780e63b840068003007600e47b38f5d23b208ac64c832d067e175a23ac0731dc2041c9fb84751eca0cb41ee83ce8edb5fc47ac47618a8605ba361c7ab166d1a4e250842f25c101667b48f5f00b23d743498f75301a3b1202cc2b100b244fc24e80c9001a041cc088f75097e13147b58f7101060f9cc0d86c30ec620fc91591ef0e9648a420992d1065a1d84c1746c3801a041c0ec8f5900e602bc77088bd0fd21fac8f7875500de1d840bb85e08d270b6406d8107269e2cca2a3c2d91eea12fc7b584c51ee2020c02c913f093a08ac1188f5d1ec20abc2a387630f3a31922a3c0db020e14dc9af45419ec61acc7638263045608c47ae921b1ec114de0ec81db304d09b62168f71094644fc36e8f5d0072151c26184bb1eea3dac1368f7308a61aac03594870e961d547b3876710120fac26c85f71ede10a429085430a6e15047ac91cd03b209a4196982084db0964136454781f6041ca30442d820e130421682c501f65182216cb1b1ede11442608f630d2610b4290854f0a8e3d640be87770e961d9c1328263065a0b440ad81d71ec91a4e58d8f6f08a244fc01783e107d60fc47b38f6b093e42247ba86af1009198e08392a88c5717c47b84609a8063d721ffc43f018e500c7ae862b0e9647fc21f80c728063d7431587530f56037c06480c10cc617cc3048f651ec60acc1ff83d72511198e21f80c728063d74315874b0f2e22f47b580fb0c833d8c7ae867328c518ae01c80df00d51826169805f0a463dc426293ec8be7003408385210a4e3d641a081748bc70ac4763800d020e1d3c91d806f0ed605dc0be85e1865a05b22efc3eb1d8e607c26c8f730d5e539c7ba458b9ee618ec7ba44159ece00ec22887a7290e278a1dbcf5903ae212a1d9caf90ce90dc621f844b144d0ab68958f66850f3d849f98f5a81ff03fc7b984c71b363d8c25c810706e23dbc14382ad05bb504c06e42ad9ede016c02e80611dc2065c0be8f69087e229a143cec7055a0b5416782d31eca3d847af833107ae4a8491d92010f521d2c16e82871eba4884770818500de112c21f8f671ed20ec61f594e686e31afc25c92c685bf4a4c770428d85a618f4a3040ff9ee61afc25c80ff051a188c039863d0c763b847af8f6909ce13a416f86151edd0b7e21f818505be3d9c2448f6b094e0f9c20a91350fd61d0c3aa8f6100da451c89242df820e525c7ac805d2826015a146c4b91ee61afc89841ed865a1b141a0957701633d941e9927480c701740318ec71ec644fc7b680df020e504c0ae91f310ea055c7ba8f690fd2189c220884501620b7c7b740b1a27e3db40838799031a07b2057c00d020e1484291858b02dd02b6a098ec71ec644fc7b6810700c6057443a8f69088202c40578f5913be02b42968f712566017c7af862d066a44d412b40ad93be3d64a098ec71ec644fc7b6810700c6057443a8f69088202c405680af051a3dc4959805f1ebe18b4a8694e108290a364ef8f5928263b1c7b1913f1eda041c031815d10ea3da422080b1051a055c418805f0c5a3d7a146c4410fce1fac8b38755298a000c03641eda8263b1c7b1913f1eda041c031815d10ea3da405880df07ba3d940f68f5f00be47cc9598f75051a3dc20f6c4410c5a44d4bb6415d9dc23b1c7b1913f1eda02c406f800d020e036c16482c505863dd47af8f610c521d0c3ca87eb02ba3da4220807127fa44d41f383e30a4205dc7b58f6702de12240be861509c905767708ec71ec60b147af82c91eea18a41618f610e861e5442387910f960b1c7b281ed057606340ae42bb801a041c0b7816d0a9e0cb47b8873306e245d41b680be83db3d647638f63058a3d7c1648f750c520b0c7b0874324021d2c3c89167058e3d9489f8f6d015a05ec46c93590a42000c036844d29d63d9a0aecf6f0e2e11543314157820e037c89f8f6d28263b1c7b191f31eea21d406e8f69096601c41f38f6a822f5ffc3a940eb858e03aa080c68505a2045c7b081011ed2190c12c8262822f12ac044940b05a2017c8ff81070c46190c3208f6907ce106c20a8521304a3d6487f8f713036055a080c2d107420f9c02c87f30fb247fc3cb84ab010654b40808ec718ca20fc7ae940323b6188c1a0869308363d640e8949a820312ac3ec83e708c254b41d087f323fe195c7b181010c461a4c20a841b0d1a176437e84cb0cfe1af48c491a682030b443cb91d5050a03ae07d83dd05e502fe1e58f5a80e31104630405781fe47ca006c0711ed2003402ac4ad094207b2006c01f004a041c0068f71020202fc7ba84c501ba366c08080bf1eea0ec40068f7101d60ecc08b8f5f00e23da402b8f5900aa0aec00f802500e65ca4c0d8ee11ec61d7c0ae87e90fd647bc3aa876b029e01ba0aec0711ed2606c05f8f75001a3dc41d984c5005a22f42098f6b07c611bc2478f66817f04040068f71003e02fc7ad815d1ec64afc7b680711ed2045c7af80eb057601cc2f1415d80e23da408b8f5f001a3dc4080801f004a01cc8d08ee1301a3db2080c3b3022e3d7c0388f6900ae3d6415d8101076e3dd431991731eca0b1c1668f631ec2210c3a18f6d0f2a1fac9ff97f71ed6448c7b3410181b60ecc08b8f5f001a3dc40388f6900ae3d6408080ad227e3b1c7b68f63105e0b24161815d1eea3d843b686330fc1)))) (q (q (ReplayFast.packedGroup 6 0x9b202bc1a11eda3d8c03a806100ae01cc770810700d23d740f68f610e861e34900920d0e9609bc1468f6b0116037416482c71eea3d9425291f0851b01a47ae81ed1ec23d8c02b87430f1a4834900874b04de06847b6807500c200847b980731dc2041c22e849f23e23d9416380dd122e18ec33e426f844606847b68f6300ea01cc77080db093a130c8f88f751eca09bc1ee927083db06847b68f6300ea01840108f7300e63b84083929f0432185c25d86a51ece3dac01d8447290d01a60d08f6d1ec601d40308057020e01a43a592012582522c7b08f7509864a7a034c0731dc200e489f800d020e208490f845102ee05ec0348f6e83433d8c0108f730d8a068403ac0211ee601d40f686c5244509c624484e683db01d47b4805700423dcc0838f6d04e23dac1468f6101124a7c94c8f5f057607b416042bb80ba3d640398ee105861d0415e82ba8587075c15d428d84d609c47b58f691eda01d40108f73020e0b0c7af828d0cf90b0e02b80731dc24a2c3f491ef0e8509c61388f6c85830b0c17d427180ea041c04592991ebe3da402b82711eea0b043398f60858312840398ee1087644fc15b949084330b0c3db41ed8d8209c47ba40af8586235203acf6900423dcc06d80af03da01d493d82fb1eea3db41388f5f0cd25f920f6c057004207b410c8f5e84e30afc138421987a6036c06a80cf020e0f747b282bd06625db43c887950f961fac10c8f7504e23db49598f710e66076c1da427180e63b8489f980a843301cc77080ff097e08647b641ed815e5f940108f730c7a3dd405782ed050a015c0f68f6d04e20aea0f6c49d01b603540678107256612cc7b881ed1ed509c6160802100ae12747b980731dc244fc21d82711ee21ccc0ed89250e7d02be0108057093a036c7b980731dc24c8c17b8f750d8a3db489f843b0e7a199ca448f5f06de3d7401c8d3705ce1d2c8ff928b1ed612f40578f7086df19a436e418b807600e40c541ed87ce01cc77080af08361f8c3f3920d22ce1f2c1b7832d0a6e07b4c11436fa4b256b48bd41ed8a6e07b41a082c11ec902be29680af1eb10b9e21d88208163131c05842bb87ba3d9208bc17700d31d847ac405780ae3d7c0108f7300d201d47ba86331ed2045c7b686c5034312d4911411780423dcc03480751eea015c7af86331ed2188c57c8f6b0956020c03082bf00e63b840298107227e045c161929f05e60bec260829b0d4a3dc47ae803902ba3dbc0d091e302ee4c9a0d0c1d91eb21844a3e415d88a217dc9968820822f00847b9806900ea3dd402b8f5f0c663da43118af90cf102c6223847907c901d63608e6c80d3015c7af862300423dcc03486a50d821b141748f751eda0afc3198f69227e041c91380731dc2014c0318af909823dac7b8808307ba3d9439981db0eca1f3c347406980ae3d7c31180211ee601a499182f71eea0b0c3198f6900db2be433d40698042015c7af82e700d23db4142862300e63b840368f690c6610ec7ba80751eba0a6c89880ad897e19ea03ac21f00721d34410406d8c46041c57c80630ef6130c7ba406380c2018c06e40698c46041c07f8f750c663da425a887500c700a421340578c4600847b982c50dba502c02b8f6d0d8a0aa417b40578c4600847b9940b1ec2041c02b8f75058a51840368f6900e63b840348f71097a19ea02bd7e5264500860398ee1020e504c010862300c63d7c02f86630dba3d740368f690c4e3dd402b836e80db0b140398ee104da0682031c0212826041c314862d1eea3da416492d6804300840398ee100c23da422089b90042018402f805d0cae5ef4af3802100c2017c0398ee11ed211047af805d12c63d62010c4751eea504c32b80731dc2041c03180211ebe194415f8075253e03747b0815d058e02043a18f650f2248ec90087cb0e9601b4037817705763d640be81d70672238c330406d80e63b8422684551ece3dbc97a88e327ee3dc2010c06308ea3dd4a09865700e63b840068107253212740108f692f86110408b8f6d096612dc26b8f6b1ee20f9c03887eb0eaa02c48ec8f5d007214a403680ad02af05dc0b640b180e63b841f380710fd61d543f387cb01061104a098107065a1c3c29b85d70e7e01b40568177068202c4993411780e63b842209413001a44fc2948f5d23b208ac3878c991ece1a4c01d87eb0eaa2082010c2c5282600340838875083e3db408b803322b60974010411780e63b841629413020e21d47b684530d56045c4104063a82601cc770810702ae3d7c33182c50dba3d7403185291ed221d41368f6c80c701cc770800d020e02b403181772f1a05bc0c287111ede14e43b7d1cd04c514a60398ee100724dac7b584b306df0dbc7b6415788ea3dd4a0980731dc2041c15f8075253e03747b0815d0e8648043a581571ed212bc323415780e63b843e480731dc214a40354075857e504c0398ee1020e036c24e81570c8e3da443a84c109763db47b88f6b0d56114ca03807503aa076c1118f5b1eca3d841bf91b9043e3d72323c4412921055e0398ee1001a041c056815700c61fa40bb91ef260e05b223ad41300e63b84083805705923db406e913f093a130c25f84c51ed23dac7b8928b01061fa491491ef0c8e4dac01c8f5d0dba11d47af4647820e504c02b8f6d00e63b8425f8f6b09863da494587eb0eaa1fa48f792290106) (q (ReplayFast.packedGroup 6 0x84158800d0e861e343ca920d0fea1f3c139868d06da1a94273847108c6067405f407180663dac04180591ed212d408080610042015c7af82b11d8e041c03894ad02a22132038c02100ae3d7c1588ec700663dac04180731dc2014c08087650ff23dd49b987a500b23da425a85cf020e188c895842706e23d9c1f08f6f007601c48f141518202008402b8f5f056201cc7708ec700a6003408391b30f160014196833923c6055c7ac40699eca12d408381d703b63d647b8854f306100ce02c8f6915f2188c02b810700b23da4030921700420b647ba806905ae3d941f8808b096a04047af82b11d8e00348ab916d0a4245cc7ac854b046a00c401980691eca01647b491570202008476380571ebe0ac429091731eb2153c7b8873303b6150c7b780731dc2014c08b892523c5045e03981851dc101a602c8f6907e212d4080806100e63b8401080571ebe3b1c0838cb71ec2448457c862300d21d0ca498f67240200ec3a5822508963dbc2a1977f1eb207647b84101820e01647b4806102a2127401080571ebe0ac476380731dc2040408b83b71eca32dc33b415182a23dc401080571ebe0ac476380731dc2040408b83b71eca01647b48061282645420a8c02100ae3d7c1588ec700e63b840808117076e3d9402c8f6900c2041c25184b109523db47ba8f6b05aa485a08bc49d00b23da4030810711c63dd408b8f71094612a47b68f6b242e2be434e92c6822f238c7ba80bb00b23da40108ec70a7643e49b3410180b23da403080731dc2008402b8f5f001a041c080816d02de0cb42a585430a9e3dbc7b884a3096212a47b68f751ed603fca0983f1242e11541678f61254248043a5822526c600cc7b3924b18d244aa080c0591ed201840398ee10042015c7af8ec7001a041c0bb85eb02ea150c2a78f6f1ee2128c25884a91eda3dd47b580ff2826485c22a806f259e0b3c3a58f65265e3d8202cc00d020e016405d8117031614840b785eb02e9016602b8f5f00b23db40c78021056201cc7708ec7001a041ca48843f1ede0544196810102a2015c0ac414f865a00340838177029e49da0a8c1a100b23db40398ee100423b1c02b8f5f0562063c32380ff1eea524421a8f6704ae1e543e781d502a25d047b584b3264a09c20a8c177001a041c290815102b9075602b8f5f00b23db40c780731dc20084158825724021d2c3ca87eb03423b1ca48843f1ede00340838067000e106c29081cf1eb207647b884b72801073e0c6816e8343015c7af80591eda063c01082b100e63b84763800d020e045c0c5852102ea05bc19681772f21063e31981a08317045c02e818f094e12b47b5818b1ee1063e02c8f6d0042015c7af82b11d8e063c0e781a18c5a03fc7ba418b80b23db425b80731dc2041c90b818b086a207cc0384e4831701647b6802100ae3d7c15880731dc23b1ca918f7501fe0b3c3168f610e861e5490087eb0e96105c0038224822f008402b8f5f00e60b7a02cc40d0042015c7af82b100e63b847638107301a016421d84a11eea045c7b08089059e037402e8f5903422254029883f245625cc3af874b24760014037815304a1045e02b8f5f00e63b8401082b1094210ecc068f75081a01640068223022e3d9416a818b03423d64998808701163d6c7b581d507ce3dc4af785e30f361fdc139819d08c90686006810703a23d6c0e281aa8317015c7af8223010212840398ee1087600841588ec700a60034083883f24561d7c3a5923b0a4201bc128817702a6057208bc0571ebe088c04084a100e63b8421d802105623b1c029800d020e045c41f922b0ebe1d2c91d852100de09440bb833902bb05bc7ac4117894201cc770843b0042015c7af82b11d8e003408381d71eb2045c128879524021d2c112806f000e05dc0b78521268d045e02b83311ebd01d60398ee105ce1d4c1eb86c280af015c165837280d34114138405780be041c02b8f6d242e3dac03a80691ed101d602b8f6d00be041c25a82dc80d3015c7b6805f020e01a47b884b705b901a602b8f6d004201cc770800d020e01a4220843f01fe3dbc7ba80750a6e0764080cf59031a05b203ac2b507ce129c0418ec700e63b84029800d020e48ac3b192290f9a01d487f841b1eb24b441a0832d1eca0f5c93a4075856a3b1c04180731dc2014c3b287f926e61e943a581070c46500c7ae921f00e305dc15a8615246a0f4c17286a509c611c42304069894e020c02b8f6d00be008476380731dc201a47b980ff1eea0ad4038873f12e6188c01c860880e301cc770800d020e14dc0ed81d91eca3d64080816d0e9605dc037406987ce008476380731dc2041ca0980dd09723dd431386ad242601c43d588450fd61dc433287553009015e02f802105b2041c02b8f73282603742a080731dc23dcc22980210d66131c16c80691ed219243668bec80d300841d4869f1ee9015e01080571ed201a4311863d1eea01d40398ee103160b9a03ac6af094201cc770843b1d8e1d2c3aa91ff1012200a034c0571ed2008416c80731dc2041ca018f5d00720b9c3a987ab05c2098c2a3946080af008476380731dc2014c00681070c8651fc2168f5d1ee200e425180571eea096415a86af04d2057419685371ede2be47b580830ed2045c8f140578c86041c2618062804301cc7708f6300423dcc03a81a11eda015c7af82c50c86) (ReplayFast.packedGroup 6 0x3b843a5806880e3366c0054059800e3d640eb80731dc20cb402b87691ec500ce7b484530ee900861158c988027001c1268348800f002c07d8021000e3da42a18f6f00e63b84005801308a2366a009c021000e3da42a78f710a863dbc0398ee11ec601647af800b01be178c40380131eda128c2fb84d309b2177cc0f8dd70d5e2cec7b9401381fa002a003cf6300b23d7c15880210a42001c3a591ff240200cc038818f04a6004c20b407180e23dbc0108521000e1d2c8ff8033117a3dac7b180591ebe0ac40398ee10016037ca918f7524021e5c06380c3001a041c7b684a1291a104c7b3801304a21904196898702da08b41048f6106624bac7b240718066001c3a5920123fe3d8c02c8f5f05620084290800d020e14fc7b884ad0826004c128818d0bc100ce003874b00b23d7c010852100e63b8421d843f1eda3dbc0c7853f00e23dc2003c0731dc2002c06f800d020e001c0b68177243e019c0378f5d00761104019400780e63b847b180591ebe0084290800b01be0cb40038f710a7e3dbc21f811700dd001e15880731dc2002c2568d9b30360b9c3b58007268e1e5202ccf630042148400580df018201cc7708053001a041c02c816d0e220d0419f8f65056602c47b480750e965464a788f71095a14dc6cd981b0ebe0004173407581623da47b18059020e00340b6833f00421c4429080750c4601c437485491ee101d63e380731dc2041c006816d06823d941eb82b3065a002c06f80c700a6500c7ae80751ede49bc7b884ad0a6e479c9fc83b51ec23dac39986731ee901d60398ee10072002c1ff8f7500ea366a058c107001a01640b6833f00421c4400580c90a964d243ad40598042002c063816700b23da42a5855328ed0166010816702ee002c06f80c700e63b8402c874b243e24d47ae4059a3fe00840b3852100b23dc400580c700e2188c1334071895a47fc00580731dc20fa420c40598042148400580c70a9215448e68d9b303609a425086230831008600580df018201cc770800d020e05d40b7817700423da402c8f5f068e0cfca8c874b07b2002c0648107208d01660108f69001a041c0ba816f02ee002c06f80c900e63b8402c818f1eda10ec105806f0e9617c41ec405980ae3d8c15880731dc200847b4800d020e05d40b785eb02ee0cb400580df136a095c3238f6724023dcc3a592a68067046c7b34021801a041c0e7800b1b36002c31280331eea01cc7708f6f08a20034083817502de17ac0bb800b01be0324105806f0eaa2024010981f0bbe3dcc7b3863b295647d2019cf6f00ae00cc7b1405781f6002a019c0731dc21144006810702de05dc00580c904165fd4010c5f70c55002e0398ee1001a041c01080591ed200cc7b6800b00ae13042618f711eea07647ac80710162073c7b784510bee5fd2058c00b00b23da402b84c11ee207647ac8423017d01c600580591ed2015c2608f7103b23d640398ee1001a041c0bb818502de150c7b7405780b23da402b8f5f001601c47ac81d71eca041c0308cb71ec203fc3a59201265101c603880331eda040402c8f690042015c7af82b100e63b84006810702ea0cb407f874b2402094412b80050c4652ac9768f6b01623d9a07fc07100663db402c8f6900e63b84034869080e300cc7b680591ed201840398ee10042015c7af8ec7020e01c47b28cb71ec203fc311874324021d2c0a785431ede06143ee414f820e01647b4806100e23d9465b8f6101fe002c7ac81d11eb6021cc1480dc81ff01c47b2800b00663db402c8f6900e63b8401080bf1eb207647b8853b1ede17b420a40bf80663db408080591ed2015c7af80211d8e01cc77085430a9e3dbc7b884510bee2be42f18f6b100e134c2ef8dd680e3002c02c8f6903ae076c3b6400b80663db408080591ed2018401080571ebe0ac40398ee11d8e041c0388f61017e3d9c01d844700d225cc3a58083001648047b58251097632dc1988f64817f01c47b0808900663db408080591ed2018401080571ebe0ac40398ee11d8e014c08383eb017e48ac0418f6b097632dc06e8f65059e03fc9ad915681ff01647b480831ed612ec2f640bf80e23d8404480331eda01647b480610042041c05f8427196e03742128f65059e4d6a05fd23b00e63b8402980211d8e040402b8f5f056201647b484bb1ed6020c3ae877309823dc49fc87a500663db42618f750d5e0b941e980db00e23d8408380bf1eca0f3c9ce832d06da0dfc1288f5b001e074c0d140bf8042015c7af82b11d8e01cc770805300b23da425d8f6b09823dc49fc87a500663db42618f750d5e3ea2038c0331eda040402c8f690042015c7af82b100e63b847638053020e020411194ad280a48ac311879d10661d3c0348f6707d64cdc2138f7501b61abc8f282730d1e0f4c1d292e91ec901a601d8447104100ce08080591ed2018401080571ebe0ac40398ee11d8e014c08384b5006603fca0980dd059e3d840408069245652b43a7862326c60ab2034c03300b23da403084b5020e504c06e82d500d100ce02c8f69096a01840398ee10042015c7af8ec7020e01c40348cb71ec202fc311912b1ece00ec01987f70e9e48ec033814f254100ce02c8f69096a02fc311842707c200cc7b5810108c211c430992f6817f00cc7b58f7500b23da425a810700c201c40348cb71ec2015c7af82230202))) (q (ReplayFast.packedGroup 6 0x27e2008c0e1006a019c3a5876723fe01f402981d9095a531429691e30022056c127841a878f1c342ad43b7895e18cc8fc43b5a0ce04d48df4299873e023c88a82988227044c18c43a98d065e9a1bfc67b0cea0b3c351437786ee15c4551437786ee15d42c08e1c86ef2a0c2b38a8486e35e2c367436fa1625a6470f8aa70ae639921a3c08123f90d0e73e94fa85fb0a0411b42e786060e3c1904065861e0ee403295cc85cb0d341a782d10edd0b8e19286e527290b86168826885bf5b8c19242dd8b321c8a16bc6e709ee13e488e861f0a2a0ca2165c3072d050b0e1dc830f2761046e0b391d30236492cb3342bd8e4a489215dca7d26690ae62b585cb24c90ad631e92b0855f1c0436a8634855b22243de88250b660dda14ec39f0726319a146c0612ced0a1e79884771e5d09ce7bf900c84e34d24212426f803600ac0a1426d818e577212ccb4904b204840928a5c84b32aa408f8cfc84af03bc053425381ea5162128c3a30756379a11ac4b308dd08ce02982b123c508c6087959e844b09f4bdb81a52b65088e08581aa8443042caac421f81de011c05141ed848a016602c861e83b7195432986850cae44420ebc5cd11bd075670c8e331ca1074e33d82a9097e51ea0e8c3a3220e1eec1ed41a39caa3af20d0c02f05060b3ca6e419f8af2495a0cec27d0551063e26686b4831709249e241838cde5b549ed417dadba4114897949482bb0bb436741598d324c5a0abd55f06510556a4e933482a313ec210855a829f1084326411b809a010c0cb4117860e4cd48df83df06960134a0441118cfe5a2a083c4cb28350406016801d028103fe09081231621037e04584bd27c502fe2e5937a817b02f47e981811e0102f60bc817b1de902ee2e58e9a81733a142e98e9e81633a84b5f8eae815b45c42f840758dc61b9c1a64073881e18da038c0d704c501be7a78f530e663ca2035cdf1088e3cf2034d7272b2e339a032c70b23760d34a5b950e8043017c01040598806102428e8df480af0e7c341848480ab0e7c34193b680731a1433b403384fa19ea009c243027e0ca2007c1dd1f5a46bc006c10b2c39002e7ea817f030a060a004c4a303b620fa003c2d5240d001605686a280070004ad6829d20f60c3c001870f0699000e11894d88003000400580fb1ec60acc7b282af1ec20ad47ba82b11ebe02f405c80071eb201cc77080031ed200143a598190a4217cc29682e2800b002c6cd80731dc203ec7b180031ed210ec0038f5901be0f1a001c00105663d941578f61056a3dd41588f5f017a02e40038f590016037c06480c100e63b84006864922260cec1a196b702f61484a8c98190e9500060038f590016037c0398ee1000202ec6cd975700aa3da40398ee1094612947b88f750c9210b2000c0071eb201cc770817b000600cc3a591ff0f2e001c7ac81d11eb600240008f5f00ae3d8c002833b0686003c7b480131eba31947b0823105560bf2009c00b1b36031c06180c1001a08ac0108f6705721a4a007c00b1b36001c7ac81d91ee207447ad80731dc210b49b2864a800b002c00180330e961e5c0038f5903a23d6c00480011ebe015c7b180df018e01cc770800d020e003c7b0800523b63d72007d3f304061cb2002c22124b9000e00480011ebe00140038f590016037c0398ee100a6478c0018039241e3d741968068800b0034083808100fe3d847ad837f079500060038f5900023d7410f80050e96480419a8250800b00047ae80731dc200e40038f590016037c0bd8066800301cc77080071eb205ec004800f0002004c3a540018016037c0398ee100ce00cc0008004802748043b380071eb2002c006820326524bf4143400f80ae3d8c00480071eb2002c06380731dc2041c007800503a207647ad8f711b3600cc3a58755240220240098f69301a3dd4a90832d079a4a8411940138016001c7ac8d9b03b23dc40e88f5b0012032406180c100e63b840069365002601647b384d50d661abc2c587a680b301441f58031043a4564129854d0c464bb2009c00b000e3d646cd81d91ee201cc770844708a2004c7b340338016001c7ac8d9b03b23dc406f80731dc25cfc0378f67303611447b48013a5ea3dba002c0571ec6001c7ac800b01be03240398ee100a620fc91591e31f6e1d2c91d80050a4201bc129840f0c46117a007c0071eb2002c06f80731dc2020403f80b51ec23d6ca6587928013002c312800b01be01cc7708053000e3d647b281d7001248ac91d9215107e1d2c06480591ece004c7af83391e0a1e2c3b5811100e2188c032800f05ce51947b4852125d9004e00980731dc200cc01c8f5d00d308ac00580c704c100ce0038f591eca075c0398ee100a6002c06f916b00133d940038f590016030c0398ee1001a020404180091ec23dac0198f5d045a261c7b380590e961d9c0bd935880b3002c0398ee100d2366a019cf6500e63b840038f5902f601cc7708009000e3d640eb800b01be0ccc05840139eca002c0098f5f00b201d47b38d9b001a02047b0823101063dac00580c3130e3d740048001065a001c7ac81d701be03240398ee1016205f4019874b0ece519429093091ed222bc7b8860b033d00ce0398ee10016037c064806b26c200ca058c15523ee487a03ac0590012001c7ac81d70016366c19680071eb201cc77080750ece05ec0aa407580e6) (q (ReplayFast.packedGroup 6 0x1a266e9874f1239166e3a788fb00c2017c02e87f912be12842cd88050d12040c4df855a8d13016c02e874f12aa24ec45088fb1126017c1a483a1065a01843fb82011292232c2b8953112b257a44a894c90cba472479e901710c62214438868b0d1217743eb876907b520163a788fb06c22472401c80b102a443c3eb91a707b617748f4459b80ba017c3a7895f06920e8447d87f90ac254c4af4830f069e1bc438889bf100a0d7c1b088bb141a28144f4859b081e275c40188071016205c2e789f2900f13bcb5948058ac225644aa89511292197444285d91299200e092820111c11fe64dd8361127d1d3e02f805d0e9e1284b0195308e9f23c406980d1079e1d3c47d80d50cde27f448c86a312460e9c02f89130d0e416c80447f58b322694081474f81a603441e7806100be017448088f10fea1d3c3fc844120a640023fcc05f00ba016c78783351df51fd6030805f00ba016c3fa833306623be42208ff48fef017cb7e95308feb017c02e833306623fea3a7c05f00ba1d3c82c47f38ace279a3f5c79120050e0637483812ebd1f6e37b86f912d110363ed840d0fd3145c30c428985123d2cba690cc8fb7469409c87e9237e1f6c3f0918d03ee0f4416a86768fd31f843ed91a507be331410487e7a64619da3f1c5d309d51f8609c93c28fbb0b541ef458b8dca1b9c32996ab2f85103609c9665282604e419591a30dce147c028830d0fb65d1214ec6750cf60b3cbaf40a9841a468c37381390fc6147c2c885610b82170c3ee91a5237e23e4372943f061a1f6c1958249294e186405487e10cae0a745e08bbf0dee1c6443388250dce162c881840d08ba0fda14ecd3b1b6236ec59c8dc91b9a319c14e84c90e4e172c04786830fce3b2c15c47e789c65a8c33481752a264b2ca1b4289a9660a247a047e58fca369c2668dae8fcb13242678db88fc704e41958051234a23e48d1830d0fb6100c3f0c8f500611f768d28bc28fb70c2c8d147d9873a1e723e7c67f28751f36b1f95668f9708ac30d47c996aa2d3c2ec8b5e8d67365c72a96f506c237f2355c6ab0d6642623e3c19b1bf1021e043953e8f7716ec27f47b7897a365a3d5c73321511e9e047800081eb011407a9136886710ccbea47a5a18a434c21790e48f3b5d1c09285d68d272f345c6836117dd0f8e0b3823a807b11fc01e842f07c61f6c349479b80fa020c7c747998336526a3cbc35b16d91e56388855b0dce1e4eb4d96728f231e44296852521491e468538527215d1e365d58bd306b63062130c2d304c11e2e183834c8eef2b4c574835b15ad1dd61fa95bc84e73dfc1398f7d08fe406a3b9cc3517060b6c5ee47718c6a0dfa28ac515229d1db6a7d97ed0c3d1dae385943e8ecf12649b74765806612fc9c8476387260e3c58c47618e4a1ca46ee475f84f619da3aec17b02f23bba3adcfd103023bea070c0e12a451d661ef8209000d1d562e685cb1c591d4e2be857918f51d3e19a90068e9b0e3c57846ada1ce1ab48474741879259149f2473f8dd20c9c0878c988e7b1484b238e390ade2a3a396c08100fa3e7a36cd647156a38ac2c28e908a47148c29290008dab1b0433b46cd8aca460c12a84568d8720d42fc46b98cfe21da34ec31325711a4613d82368d1f19c430d468d8df617348d3467d8af65caa33cc67d0cf25a8467d467d94a6296c2bb8a568cf316142bd8cda83b31f0c3c281d88ccf46749d346278c4e219a332cd2f1b65198e38a94f68cc314141fc861e8cb3112c2188ef28ca30b541e6464784d619da320c02d003a052231ac6a10ce918b609285b08c53033492586288c574604bf646298e2247b453c4627901a5092312c6252f1e048408f8d008c4b2aac50e812514bd18261d2872510ee45e491b86d9096117de37686ef199117ce37686ef172117c65ed8a3906be2e6a2f6cbcf06c22e3a2f5cdc72a4d17869ea85e08bc735741a98cf08bc334fcae345df8dca156a2ebd41f064111de59a85d71625024e23b80928baf2cd41c98cba8b9f13cc2ec852e8b670eac430458b8dee13cc2e587192d9214ba2bac81b107248ba2a7cde90e0a364a09bce551d6104ae095813700611056340968881fb03f420a41d9873a07622a6c5651039151e37e95ec851310e4beb40e381c60a22129c05b04a5053e386814e839f077c0e7454185da0a9229dc5912ee914de163933e8a531c3480c44d980be230a257c715095d087e0e4821e8443070411041e580fa3e220d8c1e50361135e8c08e0689ab1bd432c44d386265952260c681282912f63759500896f0e749cb44b1871a53ca257c6f32b6912b6388967a86ef0ddc70144ab86ae5ba2254ce271c6e174c71744a78cea19ec261951e894b03bc9b744a3809a46da006c1e900190ede15f83b689431b8ca84406b80d637c421f843708623cc2035c06b0942112c2218f3a894342cc2288f2c80d701ac85a426785a2099a24fc72925b912269299456890b59fc0cf44798ba6229223ac7092c211196337861888c7054c80e446183361d6222fc7f1107502b60f180ac831f19fc0c7442d84ba08da212c6ed273d106e1eb885888331cdc8c486b8882f0e7c340887c882b12e400344138afe3f7a1ffc5932bc10fa68c9853287cf16542ae43e58e2a008a1ecc4052c0d01ae03590c8849f19aca5441d9824a06e20adc4cf21e900d603e805301c2) (ReplayFast.packedGroup 6 0x1cd43538848920f134cb8246b18ba6335a353c6b10d4e58c22ebc4ef024a175c283479390b21e4a481c8590dd124065e6835b17491f6e3ed965891f746bc47cc10b0285166e2cd8e16855b0e4c1d597250b9a066c15648f583c2477410948f1895217342ec8e2891d756b484a48e78d0212f2471c19b10ee48dc43548d98bb22212332c69f0d420372128c6651a7a19941288d948ccb19941d18d2f1aa51a2e46c868b19611d1e5e687471719208e41185b691c32e941ae8a2a91bf04e48df447f818e44ea0b9c1df02e511ce1aa8ba4803f09cc0bd801f1e8a11cc23f8ee691b30e3c1cd8c5c91ab0bec15148cf8b9646a2465c1eb0abd03c615282a901e20bea461d6a5179922fe1378328810f0e741cf8c40802b00540434795802a1e523c9c0150f251d6600a87588f9b00543e644a3802a128a39fc0150e7d04ae00a812a8c5300543144741802a1d02253c015094d0b5e00a82d68237005408d40fd802a03f21dac01507690dc600a837083db00540f64157802a055a06fc01501bd08c600a823080b3005402c48bd802a47120acc01502b122ee00a930c916b005490b48af802a261a003c015000d229e00a8a7891470054b6248a1802a3aa244dc0152acd225e00a9668912b0054b9d4893802a419a440c0152e1d1d5e00a875690f7005473b4875802a5682165c015059521ce00a8aac90e300548de4861802a557a42cc0152495213600a964490970054b264847802a5162422c015253d210e00a93ec907f005465b4833802a4fba418c0152509208600a91a0903b00548a84809802a4642403c0152239200e00a911e81bb005406e4031802a00c23fcc01522191fde1ac8ba48feb543c1a647db872a31aa3a3c35f14551cf627881230bae57ea36cc36306ae2982345c391071e3102344d1bb2d6a46fa305c6f9033d17fe04f82a88b37388470f458780565ae217cce4501e20be2160c72517e10a1e1b18a90842304748d741a98e7a1b62081c26b0071034e393911a81a307740e0821081870f74c0e406181f60b0202fc25d2dbd0176084816e80b758bc0b7401f850e3b8a00ac05f002a007c02d832b05be1664344405b80b6017c385801f0ff2529202dc05f0e3e184400fc05f003e005419285ff0b92201c16f832b01a2030c0c985a30b86084a00fc05f0bfe17244018102802b017c00a801f2862242a00fc0150d16017c00f9693134a242a00fc01f048a017c48085ff0b921a2c06980d10186018402d88cf0cde185c17b806b042621ec0e588090b45007e34594a5002a017c8dd89d50e161fd400f94310fb61d1c4d8401f80be27542ff860b0205005600f801501861a2c068805d0352016c2c3800b027a16ec1094587802a017c2cc868b0b860344061821283531484345805f0352161c48841a98b76005200fc0150a4216ec08140158352005402f86110e3d00563fb868b0b36007c00a86e5064e081c0a147f78a421a2c02f810312021f6c3a3870b29491f6e103859a8e8f017c38e86170e3e0054345801f028e225c30788208d17017c3fc85ff236a28022efc43520bd06a60d4805e857f169c00540e1857e038206ac6d30db61d1a054c4ef0849017e02f84c701aa030c48e80a91222240427497130b061254300883910d24724b0389128153184c02fc05f0b76017c2ef891d015220743ed91bf11e20d7444d40a9923a177c02f805d00b602a42d488328153240402d805d032e15842cd81ff0dd62444081832b01521ca445f8393048a239c7cb85c11205177e48e805f0bbe207434587db91360d8c475468b903a0344061813d0425177e02f80d10186040c09e81390425017e030805b123a017c08e85df0fee1a2448885a1120201ac42d83f90c2e195c4839555101a040c99a88670fb51a262cd801f002a081ca1745df80be166c00f80150bbe081c3fc81428bbf240402f868900c2017402d868b00d6216c30b83250dce177a345d14500bd1a262cd801f002a05240ff81468c171724344405f920220c402d805d0c16065c2d085611222247402f868b06921a2449183a10b921bcc66b468b80b601740cb856111e20d5c4758327100e172441f97490cae1a2a41fc5c909d61bcc37c897a9063182c02e805b0b5620ca417c61700d5182e48e805d00b61fe441888a70016182c41785a70d12228c49f48318ff2017402d88311067002c44d48318ff2166c103882f112e4fec410482f8b36018402e83270dce1b9410692ad0b4d2086030805b1eaa3f847ee84351de9207e3388618903b164444047db8fb61c62404c327100f018402e94ba900b1bfc1d58cd6900746d434494a48ff308342cd47918f2240123b4c09f05551d3e1d38dd08d175304489468980c2017c02e84a12779166e47d86890d16166c3a780d10186017c02e84a122ee54c48d787690b4e04f410847698b361a2ca988193235d1a2e2cd874f11f6017c02e868b094245dc6cf95310ed21fe41b2889a8ff3018402e805b137622ec4f48a050ae6103c79e817b202d1da68d7811d12de1bc402e805f06920e846cf84a122ee018402d91c3234a1da44dd88e113d2281450689d70732103c27785651e7a419480b88030a0d1da602e805f094245dc3b487f78fee15f42b889cc8fef26c42b389ae8ed3017402f84a122ee242c480811d1b3e241cbe5881310de4724489468b91f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1364324854b88021e4a26cc71702ce008432b861b048e09dc387941309b21e54210823a89b3195c010861b0e1e504c12388bd04be18641fc8239015e5de4b278277012a261c01888af0dce0bfc18783eb029e4efc262867b0eae078c26c8209165e0d84ae5879d15ad00862a5830700421c3c63489b1251e14548df49e99456007c5f04919ac56097417786188a9700843878657122e474c2a5962a80430084a09887185964cd2010c9170e1e195c01086530a970974b434021922e474c73e870f2826195c4d880512e422284010854b094119361b197e686770cfc0cb42ef881224fa11dc8710061030e05786572b1212d425c94f4815f030c2dd80c30cae08ec13b85bd13ae0cec36782ef122e091c05789b1230221ec33d433b8c26030a11dc7150046030c375865713d2193439289f9047600bc016801d0c3618649ee823904960fe4bed867b04d6280448c86cf098e281419d491992320bca502c6eb0cba2dfc572945317f528061068143237d08ee4fc8657047527f60928ae493f316f406149e9ac0e570c4f483ef2b7a474a4f4c6570b7a08ea458cfc91e9e4094458903a939b502c844867693771a5ca3c42e582d20b924afc263211251521e2c163078a0d22491d33d069122d61e0892290e3057cc078651821a065a1dac7112e3908ee30c93130c35030e061823b13fa0ed446f887083cf079c3284871818608ec67a44ffab460a9a19dcb7315b201545f040c3a826195c1da90510186061e99a91bf025e201a061c23b0186061c4af833b076a13fc4eb86570c32186cb908e7d28ba05bc06c94792ad514fe27a86e889ff195c4f9800b0a3a18621dac7150046030c2e3433b830e08ec38a85ab0b521c4432b90512826275c19d853f0a86245c4d8805110e10cee19d861b060e5c820c3c7171376195c38a80230476030c4fc8187122e26c427f89d704124fc407582e9076a17a4206805124d61cac9ae89cd20a210a40b183d30c9a0cb44f488f1116a216a0c3ca01030e46fa500c65713ae186c8e993130c3127e632b85c70c32186c28e89de9377195c11d89d7076a1c543f485a0916b195c45a956a876b0aec4fc89ba81870ed411d80c313fb257c1b28a5093e74904a42862092bf28ac32e8a368187195c06194130c32100448b895f237e0424403495f8cae08ec1da89f30186275c30c8917282610042038859139a39f4483816f068a03644af40c384760ed406149cd8f964224b9b824a8187195c4fe9335048227341a48619092a030a4fec9d72826195c30c84070c36092c3e58349077e0f0450049f3876a27cca09891705965f224f9c3b50e2a08ec01185c10cae27cc388941313ae27f40b58169122e5c844d8802106a20efc500c9b50187030c36749fd8e220cec4fcd7210c3527ce3888307198e05a419d49bf880a18621dad41313621004203823b137e5b8438a85c10b42008c32b8917076a27cc0af8163100e13fc38a85a12826195c23f89b510b65a5a4f9d41310b2245c4ef89f30252201a4f9c9df0b82195c1a1953704ee11fc1318349275e4cf248bc6570c350ed64d88657076a13fe8e891390d9d0ed638a80231362101ca098401076a275c935872b137e17042d0834313be4d740b1865704961f2c73e83d304761934b709535065a13fc1a2891710b60dc447889e9a07642bc837878f20fd245e1e9864d07f21c54a9a85a10d4a504c26384db24f2202484588f11572197448b89e3a75a305227fc4ff22b1277ec078196876b09041da49d7a826195c4ead73702ba03f4a9c433b869e0cec1a649cdadfe1b7636e83de937f504c4d88401080e216411d865713775c044dcc7cb239526d626f84db01b926c632b8618922f1974613464da10e2fc219dc7cb2dfd08eea0986570e1e581cae180510c9a245c32687150046581cae1823b07c60cec32b93b52b7a25121f1c0510e1e504c32b891700a21c3ca0986572d02102c2d083eb0ca6603c8a483e3032d08ee38a833b004608ec10a49af8192036410b423bac0e570c028840128261c3c32b864d2c5609740188715080a1684c07810d0476065a326c7150c9926969ee96dc930f1c3ca098657012a5be401086528677581cae180510e1e504c32b864d0676245e828962b04ba24fa19dc9172c0e570c028870f0cae102c9da83eb0ca631a4ade833b2a725c8248bd6072b86014438794130cae1004b15825d006204348df824b092a0572326d6072b860144a098657122e1934324897ba0a213d445046498e1e102c9da85ab0a52053c21086490aa91936b0395c300a21c3ca098657117a0974c07864d20a25ee4018464dab861c3ca09960700a2195c326840b276a10849df923d06e1245ea0996072b86014420088590cae1c3c63480950042245c1a7497387f61a0ca06496f872a33424b4c39d024a10924b3c3611a11258ea87834892bf0f7c1a482e9082125664a68fee92ab2e641b18a3692a313d42af494992920e6c1c78b6e8d372b04603464d8d36108c326494d95620d8cb7a494997120e445b5493f8ff2228249dd3cd111124e61fc89e69247058c1a4491d95722652485c5710b1228c209fc13f12151fd618787f50709192632483c702d6490a48cc0fb09c21b3a48bc54b1a2d244e392943292230c3c1dc958d2b990a663418298921704bc01847358626528a353c5d30dd6) (ReplayFast.packedGroup 6 0x9143f34e11a18a42fc2298f329c0f3c34826843b2095380e0358e009a87184c9524d2f864e1b9438e8d2e93ab505c4ea448b8916350a4f1cc271812278c6194dfd9bfa3c5a6ebd1bf1bad34be8df820d0b4234ba700cbe517c62fc47eb8bee9bff08342e34dfda0c2111c8344367a5b60d9c3dc87510f123e742238fa09bf337e478a84371e2537e621f845120c536ce6d98f169beb37d419a8331200537d663190549be33c5c832843b20d11d56c078d528bbf177c3aa4de7adc218626ebd731032d374e12282de9a5b0c8c0948d2c9b9b47648ed83de9b7b102c27183eb10b523e68df815511f257326dcc02d003a050a6d9d061086a41926d7c0c701ae084a6d3d80f03220caa69ec32b026a0c941858d3c9b3f138ca088c509b3712f46074d9996920c1c6424d95a3c20a2a6a9c041065534fe07d821301ae0bda69ec61f080234dea0988929a5f0c9c0cb830d03ee05d2696c63f04e34d248ad82709a2f38ac7118e3f160238e268ac241115d23c6195819305bd1d5668a8f14895323c425487551c753456788842f1e2533d630885a28bbf177c223843b20b9177e2ef906299e33b8c774842f1dc92cc65f88b3117c92a8eac4842b00d50a26551828899a705ec6688efc80cf0dac3dc875100ce1e240748fbb086a3ed2668c447086a4052664c04f00a20caa071cf1b1e3e038c77448f591ea0f7a663d36d0f124ad40004cbfa9624da2563ca3b0ae6306255acac70b0a15ac55a4ac7958e15cc7484cbba43249041954cb789c601aa355c6ab21e2425c35790e48177476492c832528da0caa058c0bb016132be32d8c309937132472f40b19d1e3aec2ec80b081775afc05d80b09933036c9194c85864a0c9c0269140990310d481a4aab8c2e2aac1924c7da2e2562263dc309235e143e28786e898f3529c1228b4f969e0caa639c85928b92ee637a86f71c012e2e37b856d24ad22f645e8b8a87af0f5c35b4b5597722d5464d4b1f8e2a1cea58ecb1d163d31c61d5954098db022404280c1019a0bec1534c6b811202141544c65a88609140ab8135294e10046234157848a59f412294432a8e055a630c4a5055531761928881861a0c2c30f8401080e00c20d3c881034e00c2629cc530afa15c467b4c5399ba159c66d40ed81da4d5c155422387124e841114c51a416201c30d4c4d82624f0a51fc395072e28fa623c8610649311656184cd15351da621085ff8b564caa030c76900c217fa620c40310c130f60ef816c834f069c0f0874098772f44be58bd297833144a128c5297730e541cb8c3a95ef0e641cb8af6963b0e641c68b1c8a9f1bdc2a745cf8dfa173a4d8c391136114561f785148f3701fc3cd44858af212120e9c1d30ced0ae639382b880a7014c8f1484f8e4a213a119c0e704652dbe1838cc696bf1bacb1141d1871a07424bcd64b12f11d4e3a98c7c89071a0c2414897aaa2079216bd41305ad07b6a2181ec90eb592c44b413b90ea04ea5aac39b18991d4e63c87530b0632125a7c04f26312d26978972f02e12c7e6968393163d24e64068938967b31b41cf8b3c960b1c34582886089cf12e42734b058842195256ac4f7027d261e4c38ad5073e2dba356d65307360e545b846ab8d561ab24b7c96f18e2334257ac6852c3d2bb657a8aed07222c1259dcb15073e3112597c1252f9515065978cae89ff13fc2a04b37824629ca05cc0b90b9a558a59ac919064d28065008ad7072e2b3a58dcb1b16670e741cd8ace96372b441cf8b6a82770c94195813b10c12c460f781eb0ab9298e7088bde9483290453148bf861622fa57ac39f072630f2578c6c907be03f43674ac189fe0a9255cc0ef054d1d5e3ab93f0955b2ab41cb8395188d2ab6639839b19a52aae201830b027d2a8ea61902b1e5a111479d4a83950636f41ae8ba2950736645144a5d94ba0d5c1ae8a2294f3218409f832694bb54ec5c34a5ba9a6308252bc3a717e1294e1068a3894a30fe430e4087810e2bd41cd8b08944f0d5c5d24a0da9a63452502c12500011b6e36d850494030e7c1cc8b7093f342f439b45d7873a175a4d8c39f07362c124c3c39307222b3a4bdc20910e52566a0986570b161084430491d87be07dc40442c5a8160b1248cc10d028522f61c78bb88f3b04541a646538ca60facb15475781e60a9a1f3c16707cd0ed627e83b485df100c17747178d0219fc6404649a826195c8288918815f001433b4021815e008411d44d9a8260b2a010c6570c321c3c010933504820c1ca09873e87c717648ca4021804202bcb2783632cd628aa010c021015e593c1068e4c804302bc010823a8677035c06282f6858b098c16282a4847708ec38a90708477197c32e8c2e82335b345c240c3923a303a010d4130cae008413b86190186414417740c389b2195c01086192ef2030c38780af0e2a168411d89f302321004ad483eb251e53d4329885b067e1a140058a8515222a045448a8d099a58c208cc71509b21684a9a8657004208ec4f9861b048e5de413b80c30e1e0cb4a0980311142043408a81190bd2002c4ac8ab1207640947a790e3006e03a4946423b8e2a13642d080210cae186c12386190e1e08ec20083eb07c6194cc07934303960cea11dc71509b2168432b80210c36091c13b870f282608ea26cc0210cae186c123941312f6008432b861b048e186413b87152826)) (q (ReplayFast.packedGroup 6 0x2a76a3c837e94833bc477a4951888a254422584431e95254679b8451218523ae2238c8091c3125436783b10d9520be41784c9099e2ff2417cc2909962fe22c4c6e5160a1084a7e895088c7118c51d85831469118e2c48585185500164178463000a0cac0ff924088c70014103800503fe118c34ac5c30b45118e00284630e3e1b940e583268a1f40746658f0288c700142e288eb000a1a542e1850f1482238402881ff06ee16fc6de918102e2118a470c695000a170c8c081ff06ee2904287933502e2081c6648dbd08c7238427184629483001434a86171217072c195469592161a5428780050b8607fc1bb8207237e04b46cf8445023a345c0108e0092171a5400285c303fe0ddc28782071692504c09d802d2416367c22288e108c7118c5474695800a07fc34a88eba37e20be0e580048d2b23c434a806b0a1e0fd433844639c56354428984628d2b001410380050a1e171427144b5896a5622222ce110d2a11142238f508d2b3d1c22690e48a2738f470d84cd1c71143e00281ff0a1e19bc2e185bf2d2503f636480fd07bd143e0118004876f19bc011436b8d2a5b74475904486cf2a3454084cd151100ee792842f1e4d0016002840d197600ea0c3d20507bd038655890e280cf114421d8fbc807b0dac56284cb153100ee01d861b06560014a098aab0c3d00ee002803d0c3200ec00285bb0b8210341b380670b5203841918513030e1ba4b038712830f10342dd85a901c2144c0d486a507a60cb42f494132c0e061c36e83e105ae0fdc03583b70ce612a4360908a85af455c9b3867480cf19bc01dc005007600f6028882e8077186430b8005081a143c5a48245282600ec33882d7048209241fa8a7907ee11ac22e8257144a16ec33883f50c460b5c2d481a909c60384035803d12160c8cbf98066944b56b415a86768077143c1229413000a10345a485c11b9a19ac16b82410492095c53c85bb22e210ac1fb845d00761c7c5519155095228945f48be517da2f845f384cd2d8128965218a61150257cc509403b800a143c122866b282609041248a7905ae10342dd917108560fdc22e85c104ae373438a8b4907a60c6c2b0871b0a3231ec67a83df231a138c01d890b017a2f845f484cd17d900ee42285df00760cd45d78ba7099202f2485ca8d15022a245429651150d00ee42285df00760cd45208cf08a1f001428794130806061a287c0050a1e1864183867105ae31a2287c307237e46ec385850e91f35f6471a48f191c22fba422cefd19a2211245fc8bf144920bea09882e91cf32bc61a401f97fe007c51d46dda3ae1b7245fc01f174d2116a5f8efe876f17a403584a921a243bc1db906e86cf5a8c6a1403b8bbe334c01d41a986ce06a2417c241080629e23f3c0c1019a0bda39fc6712ef119164858ac686d713242678a9c86cf591c55a40e1ae0e147a033c067030a05ec80b902901c23e02033c18502f63fda01dc36b0f721d441b380670f1200ea31acf1308623c42236c46d01b90ef61de8f150896417a1dec45108863c42002c0051976369c002c6450c36191431a83bd000a275430c8de5091e516a322c635000a191439f933522be1f9a39fc6350c8a22fc00282ed0d82457c66286768c8b18d40028645237e46bc39f87e787be07846a18de107a11cfe32291af000a1b046ec46458c6a001408e804d0286009432283df074207846a186cb2696056410785a3105e2cc2322c2f1009a050c33786690fce042c08691b92b9a1c4a31ac0050c6a34bc094820903ee1914a0981588c8b19dc0448c511a6518d60028635064a0cac18581352826224c104820d03ee0564a6e85c68c6b19bc10481f72f36375c026863507be504c0ac86772e3220fa31ac6c10cee022411688451b32224a002c0050c6a2d3c30f4635800a186c3228005065604d4192830b061a19c4a09861f10f619d431a869f041207dc06e464591e2001647380050e7e0ef670b85a711f20c248d7811d009a050c085810f2a0e0e841de8619166a5ce46a187130b7a123c33a864510b62cc239fc00511ce0c249e8820903ee46bc094946b03261c8c12086190e7e3454696867504fe037434f94030e260ee41a44e17a35e5a4c2de8e03ae72186231fc2c115b22f8c5b98be10dda0a6201ecf331e8e3cf401e8eea87eb455c31d8674800b185c124865711ce46bc08e80050ce20fd42d381431232042c31f9507077a350c70143f5800a19c4124824111ce0c249e8889307ea09fc10481f701ba1a7c6ccc46d0ce9129e5ff88631801001647391af0c2e0924335800511f2050c48c802d02161c6c2149507077a350c0358a2b174a2b645f28be317e250845f343bb80d628aa002c8e70cd6001413f91af0c2e092412093d11126064c10481f70e3e0374371846d094e0fda002d3850cee0eec00249ab9e6a535479f403b80760cd47bd48e791ce5de41208cf5135634b630c867b091e4f7267ac0fb2e45239e67a979b0492091412086711c2e34b46cc837711ce26ac33b48e78cae18e448c89870016288451d8a3d11ce28e2696ccf52f36185c12482450482504c338865703ee08344498dd7023a0c8c69683f50342138c70143f58cf619dc1fa97f299eb385c1ef81e119ea46ec38f870719320f4497782cd0ced33d670b83df28260904122918d19ea19dc33d84bf0eb1385e07d91b90fcf) (q (ReplayFast.packedGroup 6 0x2ad2008c011059202eca09812f11c2038c57c823b07be078457888bb0d9653749a0423b89be03bc24d40bb859204bc008941301762be411d832b064e0a8445f82bb093508ee05d82c905da0044097961504760a2415dc6c524164d02144caf90936185c22a423b825e504c11d40bb8592504c174812f0176001438684231012077c144832705761b9c48e85ab10861562144c2c9282600143868289000a1c3417682e922be0c94373975f20890b2609780112826038c25a82c9064e22fc40f42c98592013457c941306160fac2138241112645c2185c49b048a4782164c67128260c9445f861881c7504c0978005084225ec097800501c608ee19281ed917e187a097c0bb00220014097823b03da0f7a11dc0110176504c097800505d20bc411d82a105920c9c37386e5061a17fc18584db12a2037c1b8861709350c2e174834110110b2605d812f0022504c11d82c9025208ec02682411126314436094dc85930c8c00282f1225a14da144c32310061ba211dc00506560c9437386e5166907b60f0823b235e0c9c37386e5061a17fc0f689508477192ca7e970d22b904bea09812f0ce20044144823b064d0a2605d9413025e19c40088c51025216ac478827398fa216a11dc30d18a107b664c85ee825f001405d8011025e07b419380e3809a090407141ed802202ec09780050e1a1b9c186858b0bfe185c403970b08ce00140fb85ef12a104be002870d064a1b9c1868d3d0bfd038e19182312c0902ee2e0801180224cd426c80048023004400291cf0b8d01b62aa855e8023038c13980bb025e004419591af064e46e4186806d237208e412281ed1a2a19ea0f6c67105b2138c144863e8023038c09782730ce202ec16c84e3000a07b411c804d0646004411d812905925be4224863e8593001411e9481005210740fb88948477050c63c802d089e109a008c2a1064608e4a8a82d9059209143f388030dd218fc0bb867109c6216c2a2853d0ce2138c417823b00210b2627185ab2e7201ac47841ed8ce2138c8af832528265de430e84d519925ce4146819310b504be05d80e304e60014386812f06560c9c8ec86e7061a0c2c5a781ed0c9e162c26182c901f607dca0980dc83db0cac19386e7000a1c34186830b169e476412482450fce2c141049322825f038c1398005025e01341918241048a1f9c555412f800a0c9405d812f026a07b4210941310c107b600280bb0e1a0c943738b34825f5ce430f40bb84e602ec338851b06560c9ca09830d158d02ee071840d017609cc097832b064e0c342bc81ed0fce2b1a2bcc327065600140f682490fce2c1407d9322825f001409783232f9904be192830b000a04bc2109413027d04be09780050e1a103427a8b4881c7162413988ab065646bc19386e70dca0c3407186712826091440384d50c160fac30c44d585822f8c5f78be90af21352305c2450ce246bc27182891a2a0a7211dc23b11cd038e455832b1b9a00144558327065609cc2c491af061a0c2c37386e5169e0924122941310c2108459886172e16256402481770c460f4c582867309c6261c07182c117da2e945f18bef17c22fa433f860a81c720bc2ef8f1b0e8648ec90087a90e96331c0714b4f800a16ac99584210492504c01848ab84e616244558b4f18f62fb45f18bef17d62fc45f08be90cfe15e42668da498f709cc338813509c6064c2244011a0da3d2c7e39021219a00448744b4f8ce2380a455c589000a22ac5a783232826200cb024b4f826a0c941858d37064a1b9c002870d08422cd68a296a68aab06242aa48ab800a1c342c49739115624622c4c2730a361622598c4210b151626193830d0656504c5988327061a0cac002840d0492201c1ef8dcd187a162228dc40d28562cd4191830b0dca04bc2068273000a04fc5a786710a360fac30e451b8ce204bc27a932b0a3618725a7c6e509ea10845a4d32b0a36187a59ac325025e001413994132f9a2cc63388ac7a0a2201a139c27313d3578c002497b86560c9c186880692a3192c19386e70dca4952325d1fb228a157229bc5ab190a157215dd1af0a6d09ce2e3840d22e209cc00284f505e2504c17480dd05760cac8d7832723721b941a0864b0cf522fe664828c8c97411457c434183be210c2af42bb84e60bb417482f1282603740ef8005068207744219507117e0aec32548bfa25e192e28c855c86830f7413942bbadba19ec213802f198909ce0028273081a0d040aa83070e224d0cb0382ba868309cc1ef81e106820f4464c82d5247a1b2a1dec3bd1bf90d061ef93d12e3225ea139c00504e616ac1a0830728b90d066d783df03c20f4413985ab0a3246ba139c3df03c2084c0608daf000a09cc99a91bf02aa0c1c388864b22860d04824464b8e220d3c1158795046251fc9a4864b2de109ce1ef81e11b5e09cc1e844a7a3f65cbc0b6427387be078410980c122e248f46d788310742001418491af22be4b7c40186cf2f06195c30b86cb0d0a22fc139846313d109ce13984a6917f45948ae855c84e727a445f8273066a37f2033c0671f8511561f592e3084e1b1c227c0db01920bda224c85b25e611164a8844508aa11242278f30958b5bcca5894b5197d00ee562803b086a111c8514ac5a13a3c8c21d909a89ab2fbc5f58be117da261c26a4ab584822aae44196cb00612a8e57c93370ce9) (ReplayFast.packedGroup 6 0x2e9433f839d16be2eda243c61f07f2076c48b86f906ae1c645c68b8f173620bc433886d0cfe1ff43a284870e961af25a7c4a50c3d2d2628b861e967f59bc5cb475b8eb62dac56897a70e4a2e7a599cafb03b62ccc589d5a506ae2c4a599c917167e0d5c5998ba716da1a0c25e8bb6967f076c5b581db122e1d6c568839f097a2e7a59ec3f922010ea65bc8bf507522b7a59ad70316f92cc65b98be107522b62589cbaf0b062e9257dca2503b6083452e4af797660d5c5cd4af1841e0562557c0870b062abc57d839b16252abe1cf839d188518e639287270c720b02520cd070b065972512c1db18b5074e13e81d293d3377c1b08c528ebf09ec3af867b0d3e11ba429d4db009606723f0c3ed0ce91dee0fc820b02b11d6e5c7868316d51cfe5bb868317e51b6e52081968c73160c75244b58db62122213c853031e096e22e877a83b7001499a81da81e3502c12d80f083b7076c036428d8c7644bc33a41dbaa662a0a036c4b528860c94183861f0a7e076c03684010eb5076e00281da80db0c9418384b52886187c29f806d000a0fe4ae18309122e0cac08e8f950cea1a145318715084e218a09fc67527be0aaa036c4b5294e001425a813f266a1f8403681db955e5b3a036c32b009e12d430d873f027e1f8438a83f92886245c51286390dce1b941468a6303b6172403689e88c7304a4027861b28861a44485887b251e18e433a4ac5858e0bea09fc4b50656013ca218c792766126c09f473f896a1c5439f42fd84ba0bf255ac25d085a579c6d58163273929f633a8a790d9636d4a3c44b5a66a12d253cc6bf224619d225ad15f000a504c53c861f07f206843ad93b3122e298cb67890106521bcc2be811d096929e60028a7900b229f2557c57d120129f685e96cf0c36195c480857d10c61a1430f971b130d29e60028a629483077c0ba46d5998a1b524f4c78d14c65b3c48085710fe7552c3f949a9945e5f2c51849878cee19d414180db28f1235674e8b531b920ab46bb4089958a1afc03540858112021406080cd11a9241e12e890692f7504c403861e92c716449dc495995d22ffc0478b8292a32a0c6df491d8d0613bcb42490b825204d401848f5a44210ca478cb792f962dda470c8e116f9239e905813a91c32de48818b7a919709ac45fc45d0cf522ee62c86831ab91f9e3f38a308027004c192823d14f122ae67a83de9087099451287ca8f4b1e945c0868317f91f9e2b38a2e8f2f1e5c5b847a9955e1fcc552436786ce320c33f8c928f4b1a0433f8b748f0316648dd422384fa088a3b4c7812879192e325861e8ebb5804284475b90c2101c30f474b85b256fa3a1c0d903591b860f780db1539193e2ec8136893709ec24d43678d061a0472f4231806208c40848558807b00f41b3413f880604fa325d28f298d18fe4b183848c47056433b460b831a0d222ffcd4f2775162e262837e8b131334bf044558e4a1c9c7584185830a31d40c284548af35c7c9f281eb070900367d1800d27c915561c193a1079d151657c92e30ce909a606d826880cf019c775453d95f22a8c01796488617151429e830a8a8b426c791843f213d14fe2048c408a7b112c2188f248a6f26bcac4451b8eba1d6a289c0db1351137e27d95f489b71b9c1fb41a1834204ba26cc0c701921a8a26ac4d5086e11447a144d59e9a10fc86741378e4a4a0205cc0b9026d114e865845321e63cfa22ac39915fd10ce219960908aa430c21b90b888731c943938d8088671e9421990bf087242d222ac44308624332213cd9d084e094422a8d8d096b1b8438c44a78b3e0b7a24dd7af054911566ce857d084f37146a083a5074e34c21b8d0f70a250d0657b8b3c830b0e7c1cb8b3e82f305e4520417f82fe400c0bd8f2882ff05fc0c28efa864742a4794843b21490aee184886103420aea185cf29086a429217bc63d0ced0b26b008424857704bc43042a1a37202ba0f7c283015d068e37286e703de232a0aac4cd27c102e605c8eab0b963a5a09bc0b91d6d045e23383f6802339540d181370b963a72002c755002200140e591be800b00441038011000a091448540058022001408b95e30045045ea0980110276007401680051006170c08b91b106125b2c374870902a9045ea098011027600bc002811720e619ac67a83df231a32649778676822f504c008813b003a00b400288030b8607fc08b81558b5623c43388d9f18a2112208bc02d0e1a1da2071d2e310b50046008811707be083400280e30e220c1c0aa91bf266a0a841a7822b2dfe5f3448c42a1841a0c1c2dd8c84822f00140718711266a0f74122811681c7004400280e3054208341ef820f03f6129cbe386130c22181c36588bb0ab90a8600880e3000a504c10681fb1012129c2f286112f12157420e8aa283db28b434184bc81c7038c1228011282607b41ef820f054246bc19386e70dca5d3c64c80070ced0a86008820d2826038c0029431064601342de8ab50ce216ec7014289801608662248a2a83db038c07d82191be60bda071c3250dca1b9c1958011000a504c8fd81ed255900460028011236a1c248e780e3237e055448c40e3802227a40088005236a473c63c941310061c24374830901c504be235867a81c734fc47a40bba8262aaa008c005002205548df933501761c441838a7d0a7e246205dc011060e055499a80052826)))) (q (q (ReplayFast.packedGroup 6 0xf0445343b5805a0ed22a7c5210a9d182635f899a8bcf1bf435344ff8d6636a224ec67f286911ee39488e288f30e34304442d85da13fa213c0db0ee10f9e2f68bfe87cb1bf423c42fd84fa4e449d08665015d0bbe34387ce81f303e49f84085806a10b4ae1828d010a187c1f282ef07ca00d414681db0bda1c546cb9697128a187c1fc89172b9615f41fe945702ce219c43780ed101a20f4285811d032e16547448da885df100c3af82ee851b076c01a83e5085a0a3437c8715128a0bf430f840908060bbc42c8ab511410bf61f28035085a0a340ed86f9061e187c17e82ee851b00d40ed8715128a00d4216828d2b86076c48b861f0e9a0fe4ae585ed0f4a1c546cb847b28ae0804556842718dd0a3601a81db15e610b4ae183e5122e186c30f83f92b961e9435e87a515e61c54146849d0f6d0a36a09828d07ce5ddc2f3975d0ee2082c06e474d8402127235ec9e908f510b638a842d00461a3a27ec74509011356388816909fa5ac2078c0f1058912063e7825b090110b601a81db0e2a25140ed8035085a0f941d686bd09aa245c3a587151b521acc275474ba1fa0d8452046f9af9e23fa35ec5bb0859198e2078fbc8c73504c1d7861e896b19ec4dd867688f71bac23d88670e321b4cb3f447b901a12d2216c7150d1e187c1fc842d0c72504c01a83e503b6245c38a971b128a151423d81a3939a5c04ab495a703464e74311463990a6187a26ac6f70dea259c5dc449d8e2a347223dc9e907f910b638a803503b6251424e842d0c3e0fe401a83e503b6245c2a296812826273423d871102ce472c373830f277a5d3cad3881d0ced11ee38a847a893b10b430f83f9006a076c48b87152e36273423d956907c911eea9a83fc885b10b401a81db2f9110b601a861b0c3e1c5433894130ef629f21fec7152b963ad43f98d96875f10242018c72875b4ea429d96fb068b100c30f4295910a339a10ec1df0691046657689b1073a1d32072c31108590386188826280df13d42c8871102ce5ac2034c363171901160b381972ee60114b3c403587ca186ca09861f00d2100c20483fd006a19a449f875f19e900d630f806900de0f94201941308122164a2e80e12c8e07fc30d87150ce20f94034861f0806504c204885928ba01bc07083fd0c364d5c2a28e4505b2076c52083f9122e29e436082ed0cea19dcbd48aaf08ba51e4135849d068a0a0c10e803502322f2c61287c715d500d62f486392c8e05dc375847b109221dc42f87ed233248dc3d08a0d11c24bec88b83ad075e0a5401a80e509aa12a47ab40e58e663cfc7a48f1901ca5bda23dcb350ada160c5f243fd87ca187c0348403282610241fe847a890f008c338447b87ca01bc30f80690806504c204885928ba0384b23861b0e2a19c453c97190eb21b2a070c0e107ca187c0348403282610241fec511114103860348b49122e076c03783e50c361c5430f80690ce2100ca09840910b25174257871910da1fc443388250f7a151401180e126ae0bb436086752f5a5ea41fe8dcf0cee09ac22e85e914f20fe4243894911c228349c092fb074211ec612819b15d511ee375847b097a2cc41488066890f219c375875a87fb186c36086770c3e100c204834587720a044bc834881c3186c38a861f0ce2008c630861f0c361c5403486711c4a19eca058a790d961a14b8c83e50806504c204885928ba076c011806f122e0ff4ab8802b01c2521482485a902820f7c1d0834510c6002c51e43fdab820f92034c7150cc601a403781ff1c19077639595cd2816562c1a440e183ee0772034c06f0c3e0fe4a09861b07ca076c48b871507fa03b424386710e1e198caa986bd1c8a0a340f981ff0396228c33285ab2eee1954070833f00d21ba2070c4e300165e2401e80e08d7b554c30f941305564f7c33a81f30cc90ff61f2861b0e2a076c33180230ce21c3c30f83f9122e0ff418786e903fe01a6276806883bb48f410481dc8cc701bc2e3458190c6339a243c0230d7901be2dd806f03b60834b9384858b0215f451542278d0619fc64a406f8b7601ba0eec1590d9503feb938ce728ae219c40694d30a1603fc3d4406f83ba187c2df8c6105d6186c9ab86bd0e2a19c41ee861f07f2504c0ed8917041a07ec30886072e4e339c332945708f601bc4339797044d07761f2871503ba121430f83fd0c35077630f861b2e360772242c3b911550ff63389681130e1a7c3509479050619ea0eed18103ba1b54712964883bb57340ee83fc87cb121c2e186630e96121c0ed89170c3e06941f285bf07f22c7c37c8baf15ee2e9c5d08ba90cfe1ca41c784848df316fc37c474b890e170c3318b4f163e198c3a586f3176d1d2e48b81db0e2a121c5a780230cc622ec5de861f07f21be438c88671666203425e831d07362f0237ccca915de515c6564663890e170c48b81db169e1c54243802306ae198c30f83f90df21d2c38c4bbd9952364462c839b09792d3e2df8486966736242138d6095df327c2138ca491772bbc45d46e1ad021b82506cbbf17862ef45dd910117891d2e433880d1a221d2c2138a0c87cb0f942434a0d941a33fa213c86d0e8a219c3fe842695f72f8c2b88c028cc7076c3314aef8d0219fc6274a25873a0e6c577474b99d6534c6764487944a2ccc24386bd969e5c42243cafb1666076c5898b3f090e2ecc5c38ba715a6) (q (ReplayFast.packedGroup 6 0x1bacabe45f7889e1a942fb8681170a2de42e98afa8bef113c0108583099e1d7c2c38b9f170a306c1cd8b8a8b0f409c8c244d399ce25348c2444f80122e745c1868107361bbc26784551872113c606857724ca1734611444f97060e6c34086ef099e113c60c845509a607dc03744d38dde118cabe444f8ad62cd461c441b8ec255f217bc4cf05ee383c6488ec105b61c94260873127c21a143d186570cee186c135885085ef133c32d80e11c2a325c16d845527c10386267844e801300245f480e102962fb2070c2f7049e0024070870b0b0e25bc3ed8b7317d62fc420d8681161e195cb4a8be488372dcc5e68beb17e22e34340841a80130024269814b1851134e00482f70b0e052c12791b5182e302c61b8c2f07af15dc159c5d3293e2c7a004c2f702ee038438a832d056630b4127858718de2df43408009184d0ace17b91b505650da62e6876e8567161c26780e1049e0f5c159868106d10f5e2bb856b18050ace15983d7072e17dc32d85f309a630ca2fbc4cf2212561c42e43d7899e0da61b48b78856717dc1594369970a2dfc15cc5d30edd0ace26786e11896381415c8e0880131a1c37d865b0e4a27343768b31026e506442f884909a21d141eb86b71342268c1b482b300121ed24e6ccfb1bee106e377841a92df1bb43778cda8edf17e46e095788dc3133c392876f0cb625bc370476f8ede25bc644976e8edf1c9459886e18172499233cc687256d161e3b582f781c20bdc8e7833b067a17cc0a585f10e8e133c1af868116661c9463385cd0d5a4992247c5cd18cd0bde5de85c305ed08ae11589cc889f196c598433d8e8e19e42bb8c5285ef0854070c24f01c107be83d82f681c3052c070833d23761c2c5a786dd0c165a7c1df831103dd0cf6070806511560efc80880ae81c3052c07081ff01c201943b785c50dc2187a070c0e1236a1c2ca1f91bb169e07dc2c3844f17720efc247870b067a057c3254bb98c16082494c458781c246ec0c683df077e1c2c5a7943f236a123e38580af0b0e1284baf40e181c20efc03291710c3e0dfc2478bb88edf2fcc30f40e181c20f7a305c60b2375161e13185870edd31e6200840710b12fce28691ba92072f8c6058bf305de3022286c70b081214342018902854339141504b01985630e46068b0118312bbe3878aee96c713cc0694a0782b21b1a488c19b1b425d6c342882d0f8a281a1dcce7f024a2d8a0eec3b903ba1c3c4884c75a9f2586257fc12518191fd6643812515fd1cf6387904520f650e2395c3b917920e3c51d83a115d20b9e08f82e68c7f0c3c3fa872b07721c3ca05863e86bf28845b5835f16e10c0e181873c98e72f3c516835f171d319e5198bd506be2e523c5cc5317211d263a4880a83131c7c0c4878a9377158c607478b860e26ec3c543d58ac60f5262dc5630aee2f921eac91307aa374220dc725072a106a52cca5917b1314e5e8835f145d313e5c98a3106be2f4a621c6fb0dfa3052599d0dd17bd22f645e838d072a2e2252cca3706be2e62269cc27182a2ccc604416fae0a475ca01834d01ae05ba208ca5908220d7c518856b14551046514858517990cee51a8b9706be2f5a038c26f00bb0174b7f95612e0901761a6834b00e20172075c70b0056098c26940e18e1636bc8b8929b01d6104419d834d069219b407048878b9a306a10eca2f141e1f6451141cf8e16073c131821d110d073e0158311039d14e629c93048f5b0e341c78cd48f0b066cbac42e78f0a0b9c11c82ab054a023413581bf27264bea3c2c7ad0f6248dc3c292fb037e09ac04682a698830c4cb8b4bf582d6078c03a93bc978300447f74bbd8b4646ea3dcc4e306d200f43dc90911fd641ac7a4875124612ac61b49209240505e62548ab1108a334c0bc4bb98d4619d4237802f03dd2e862f4801109c60dc40d485a921c5221e443965e839f073c1a64b7786e243921ebc85711120f5a42ac85508292dbebc98d00969f0c3c1dc97988ec71d8c660839d16712d365a68c49072233025a6c39b071e319a5a4c4cf07c92cd63929660927724ec2a34b338ac6244a20dc6fb0d0e217c20d941896631c94343941a87af1a1c1eb4b0f8e4a2c3a597c4c927592c7e2bb84ef0ba647021ebc3d72a810dc61b88eb9193638f2567cb6b06c62882478c8f116ee04945674afb97022df45bc86f7230d2bbeaf381092e092bb61888ac984ba472a2b3cafb0ace2b22557c361173644245b54aad8cee19ec25f800694fb2b9460a8b99165e3022126c535049a5b4a520c711076a5ac427d8030941b03d40cb49e9a752078c037410f8e1e0c1c5b78c85021e579c1a6863d0c865df24e9c0dd112a274a4ddd1d7069d26c637986f71835266ea1297cb1821259e342863b248657c443144d583e6135247fca3906c62e6a3fac3b90fe9238e09794dd05361a7c3ac45ff82d217fcaae48e1a8261994bd248a3929a17a4868953d20dd0f161e2816312452216bca8dce8b17162c33a487388d600c2429d1590061207625995888fe717bc921979e8fdb1a149c847df899e18023e7c7df04b6512a3e3c27d27161d9404c88728d4309f49c886a10aa91ef62e98b4c8f5307ec5784771861209f49d797b5274200b40d5475f8e4a1c9c612475ba82e4e0c3a6d5390d2e083c00346f988ba512a313c62728ad1af65c58eb48d672e3c1ab8ba68d4f) (ReplayFast.packedGroup 6 0x29640338c4f0bb2319a033c6872af2222c446881b0e8a436420a8bd280930004579800903de5d0c5c18d9715d21c9403381070b2a046cae1869305ea1dcc61a81f900920f9a0fcc1670c3e186c2038c79239609743218794820f019c4288001001207bcba18d970e4a2ba45c18af305ea1dcc61a81b907ce1a4c024c08f0d02132c02495031d920a64bc294530472195c52840499f560bdca2380492c41019e004800103de019c2ca816702360eb43ed40678012184c004800103de5d0c083820b03f230645748b830b7a095c1f3808f050e36d499d9299069206348a986930856019c2dd856518190a1e3bd86ca820f2e0c61a86811b2e2bcc2de810683df2bcc4a28b3306be1c2ca18871f0e3a1e040a587250cd61e2c2f886812ece22244a2826d039e0e84aa08a5880030024103800083db2e745748969181906e62de8008833f083400440018012083400485bb028a067c3128b830b7a095c0008ae9011e2ffa083c725173a30c461a8bff17de1bbc083419f801205f630891ba820f196c3438106814f029c526414f8cb60bba056c363073607b2053ca9f028a189405387a71439017e2d294d7028a18940568fee806b30d43408b828013017c004869302fa053c0108be900d228ac1618bf1006a008c4f487f328ae219c412819f1612336c658846119bd067e56c8be3177617dc5f340358012017c349814f00d228ac0fb817d05862fc401a87a503de19c41484035829e1bcc02f80090d2605f40348a2b05861a2c5f48021058212f40cf8561023600d42e08be282fb017c0a78be517d21bdc010856d0fc62fc20a7c05f00122fba08cc4af03521c64432910f02320a1c674411982320d8c6728cdd2d1a338a08cca85151a5a34545405f80be06e408c8c29001236a41268023029e27a43f982c302ce00842c3853d184e1bd40be87190f46219cae2880d09da1284115861f07f21414603414f83720464146805f029e30a2146c5711825053e4288c2710a2053c010871910ca205c6098c2d1a6a3072126cb9706c628d20d1cbdb06c22e6a08cc1a3037204641578ce713d200246cb82c302ce160c01085870a7a05f43d195c5094208ac30f83f91866517c433880d2b91068e15781190372160c010945710ce203414680090372251438881a3061e5bf4b0693b10dd20b44ae5824d09da19a4a0186608347059c2c3853d0346006c0178629267a229a146c2af0012008c0ee8119055e00240dc858305e2161c29e8343051a05f46f2861728b616ac920806b096648f22c3c6690e790d0e011802128ae21948878867104a203429e87a32b8a13b437387cf06864ec48e583a1281600e44314343ae4e141c3268b9485e31c4427a8639075e456414e91d30c321b542e08d18855f06e42c1802100be30dca2b886d0e8a0abc5578bda855f017c61b805f0372046447f82c3129207dc157858300421bac392945703de219c3d2884883df059c01085c1049a07bc8e584a12ad20c441d0918d12ce19da157c05f0372046447f80090ce20eb412642918f4a186c3708618849b186cab586190dc24f7208cc1b90b060084004885d10a212bc38c886d10ca210488788170232365c75a97eb0e72103c2e983a1049a0aba08cc85d0372160c31681b90042217442880090046228c2d086eb0b0612bc38c886703ba04646e78849116a17a4432910f104a203416b82f105220d0c4ef945b02c6117423488088523160c30d861f07f2101c53c82912b910bc642882d70012008c2f481b90b425bd48688a7d081e2e4a148c58311e2409c2c3904f05e24d5c14880a100cd22d62f4858301fe2534269842f05ae4342451c1b90b0621742e0862d90a206e414691d30852002401181dd0c5a08ac45148099012161c61291031835161e81385872bae2652451cce70b52228c4aa485d80be06e42c180b100425b9c27541b98372002461548518e1e581c33495c30ca6014487547f38ac2383408d81672b861f6e1da861f0f6b1db4506417d82fa18b43da971b0c3e5d74b2447b58c5a14f4b8d8ea28f47078c3f946e1880e31e430b89b904951ab63128145178105f6387866902f918b68e9945b045611bc45a80db0192404431145f7824a4e8c23041b9801206e45ce43ad8b22046c1d641b980be002422a8c351706308c61c802315d206e44a2862d0b9a0e6c37785fb1f2e20dc5ff880d0b82303409294248373008c5748c39184617341cd81b90bee18b62bb856b0d5a30322fbcc39184617342fb8c0d024a18b4a12845d101619d4b6e910f0d0a57e461845f7987211542fb86ad93d230622fbc39b0dde50cc34184c18b822ffa0dcc463147617ec08f88370efe06e48e381992b9a2f22229c6fb19ad113e22990d685ef3b5c76a405f80be00246d48c2b172e2df41b18681073628d417b8c13172e2df41cd8021185a12f42b0857d0236301c9d9803485ef00842b884bd1859053e37b86f51d19017e004844f0d5a017cac8868116be365a02fc009089e1a94356877317061a042fb8b9d0dde2f7426782f708aa13049f086850cae017c0a780950c32186c02880308bef133c5ce86ef183215ac59a8d96889f113c2c18021099e17dc3408b85230a17345bd45f7889e17dc37089e919ce2d7c2e18b1a8dc31d7c2c180210dc2252418782c3159e339cb93839b28ae56045ca46e18b06))) (q (ReplayFast.packedGroup 6 0xc4c37381670b2e011403a41a98002007c033810103521a4c33895350b42379c109826303461a4c3388de7042608eca57829511ea187a14ad35523a2136435541a3834630d211dc6930426216c1e2928709fe5bb2109c0c701b613a4219935510b507b64758f06835b133ca5041a98e161c7c00f80670e160452095c12b0f9105ee43c8c6082f311fc0c68263124504ae56f85cb15c1045e08b90c0822b11fc0c68263069e0d24187933c817f100463c8407017d04063b586712a8a4144018812b02be1fa4075406780ce007c127894480cf007c19d806701330cf42f88b330e8e133c52c848f0edd017e19d833d0e8e133c02f8c4e80cf007c52c85f10e8e0cec2678945239e313c208805f85722cca00fc00100be007c11f82992e221264252401f8002017ca9c83a105da275c0a580992e3248f40d693830d0a007c70685810e562e7200fc00100be2754a9c83c1077e026403382ed2e3220c4b888617048e48f49c186730d0a052c0d68253074219a44eb81cf260a040452085610b02007a080c24d035205ec008817881332754a9c83c1077e26d49c180990412056204cd171042620c404c97110ce6185c11d406f8b5638343888001230203a41238617268600c49da84210a520cfc2ad405f80be01bc2e3405f80be01bc0008115049e07b45768115052a045412782e509f6108408095c503ee17ba172d54710b202ea14ad54718f202ea0f6c0012a8e16ac0f6823f0622097434841ed812a2aac01886e718f2108408083c72b2a05ac2f74115822a46d4aa3867104ee482c42c9700822b045433885ab24160ed415741158e2246ec07f823f06220a6424c82ab2fca57ac29c834e81ff551c162819f00621004235970b083a0dfa02fc06f00be171a074c4e301d101de03b810d0ed901de271800100ee091c074c08506e23fa495e904c80ef00c4205815f00eb277c30f405f80be1c3c127806f0002168403a807701d208fc188864a81d3000402f806f049e168403a80772a8e00c420088e30c3d01de387815f0ca2603c076861e80eb093c2d095350002551c387807701d22164483807481d309340a2847107c2482c32b85e9002203fc3568fef1e9e134c223818101d24a5a03ac24f0b4254d40009547114200c408a80750bd200441d086ad00420a52049cbff186a19fc0f6406787ba0a4202fc05f00de00041428067003a0b94a9a85a10ce2482c30c861b27ba603c271867102ee112425290711f963d44872809321c10b9603782e50b8d0b1636e82c485cb1c2c00080670802187c36e805f237606341a781ad08ce0b5c26d41918b9a1ef2033c05f00de00040338671032209cc205861884e719c413941918ce21684a9a8429065a0abc00c815f01d61864a9b819102ee126424a85e910b612a445842af84ee00c4139c2470c3503ae4ef861a80cf017c03780010e16019c07582470c3e006c12382c50c16012c1ee82aa81d7216420580ea80cf0004aa3870b0002216403380eb853202fe018815f0e6a5bfc1a64067a952185c385864b00ce0efc075405f80de168c13991bb003a19c403b8de7017e093460c8c390ba6017a07fd4d70b4a17a4356802101fd09ce0a285a306de10a48dd867113e602fc3128ff11fc63bdc2209070817f46ec338824d004209cc08c406f800202fc157954505ca14ec037816708421a9a172c2af2a8a13d445082af09ea170420184212e161c4416183dd17ea4a6a161c3df052219ccbbe42afa39e05a212fc71110b20b9401841698ce209dc8289545006205a40cf862904c5045e4d5843b088e42da080c41f022d02fe00080bf2a8a04040fb82090e1e2384332825d04be19d4236893e853308fc30f41cfaa8a1fe20d6c1f70412274a05fc0bf00020404338827720a204ac0ee81f7035a186c12387f90d3a00c2080c0bf000217a400881cf0e1e16a40d4864921da04049d9808517410406aa28617047e24fc0809482839f02fc00881cf0bd219c40d485c121da00845d0424d849a30aa148cab91581073e05f85a882f30f7c1d0817882f712bc7768c1880232534008417999ae13ac61c40bf80021c2ca1f863f017e11dc2f491bb049e1c541e9832d2a5636bc8b881cf2b1210ac1d083c1106620c415585c117e6500c28c805b02f205ec6d68b4119c20b9c54440bf800217a4385943f2376093c38a83d3065a54ac6d79171039e562421592ef078220cc41882ab0b8219d45f994030a32016c22e817902f62f943dc80bf17cd05ee42289ab02f61ee2146c5cd235a5092143c7251716589c2b686a9230906e60dc93d2827f506c9f0868505b204fa0f7d543197106e68d59424833f1c44620411b8f5a56ac66040ad8e4e233a033c79d0dd101262e98009899e1dba000c00900021c5402480670b2a059c08d808503f217041da868f0c3e008c3da406780021c54056802300ce00040dc87151b2e2bccac885ed0d063ad401087150d2615c425e40ad8092002410080ac820f2f541b08b94815b019c579800103463ad438a86930ae2564434080210f6d019e0cf804980025f240048207000206e458d8ce7159e008402486f30e4a495c0568683171d01260008009090a16ecb934001809200040048067286208044a240678012019c100804880cf0004004894516660d7c385871f0e3a1e040a585610cae19ac3c585f10e8e) (q (ReplayFast.packedGroup 6 0x2fa40cf8cc32482138c1e9832d105e018498280bd15322a9c1fd806680c700440008299058a067c032861f048e00c427d91cf1986490411c814b237603fc271856100c601e40489305017a2a345488a8706d22a2a048c2a107bd01e601e87e503aa166c03c838f060501e666c8ce480c700440008299058a067c00f80650c3e091c01884fb239e330c92081f30796052c8dd80ff09c61c440d9882f00c20efc9828079083a080c031407989f65c2ca6f855e80cf40cc558900e80c30f4c196834907be150c14d85df00763c6c030878f03d901867ee81052065011600f8011239e052c0008617008a0cec3a3878b00c231cc63396910b9a2cca022c0110c2e0fe43358657003e473c0a58001237601942b08dcf0b8a019c04d82ab07ba01e4022845d01222fc45f1956517cd02464178601106e20e441d880d0fde1d14ae4845b1206559428581811465019e03286170b8a460433596812376373c2b083f90cae052c205887b09f60fac033804500f301e44178be880f317cc5e18bf918522e5c33f838f027d019e38885390b16157a022c3df05b219d4342804503aa20bc2cd94d3101a20dc9e98bf0808b180441b883b101a1d14ae486bb14b6240a008c0670002024430c83f90c36091c13b801100f201dc6d4870f008a007c34980e907ce170c0e78b2f1b2d03a62e085a10351024600880791b52019c00f86690d26024407483e709c6170c0e785a1199d03a62e2801e8123004403c8da900ce1a4c33481a3099e08ec02281770002007c0d9828507f2185c07680f107ce138c33f81011db203a476d8f4702665ccc04883ef2b7622f4a2841018b861682078c6170cd2018203cc24f00cf004400f806700f2171407580771bce1a4c20780231b521a4c1f384c90346138c32d90cc80f352a4033c01f090e1c2c38f8001003e011403c806700220a64b7f814b0e1607f4b4f81cd01e22b1415340f1861e07c49ce40798002007c0a580110c2e07340fa82a880cf007c24380450002007c033870b0e3e06341a4940b288a59b2033c14b008a0044000861701e2182a02fcbf117d62f8c5f286871275011600889450e1648440088a59128a052c2f8801f0b86017a008c01f03fe007c02280010046019c38780bf0b8a138c2d081f3040601e402d80110c36186412391812e2a0a22072c00b1455004600f8045017e17140118657049a54d40088ba10912339a05fc5c3003d019e00f80450002170c0ff95350b42008c1398671049a27cc2e284e3089241c408c8b76808b007c0ff86952375007e00f80450296251403380bf0cd227a44d280bf00ce011400095c3047e097cb0340bf803e01140a5894500ce059c388800113d202fc14c861f2e020c4ca7d811513bd02fe00f8045029636a43498067128a27a40e7857701d6365c37d8167017e006c01788a7020e0e842e68cd6817f059c3889701017e0c3c0bc829480cf007c022814b00ee36a411d8067039e039438796070cd2365c1fc85d30dfa24ec57a919481cb01140a58067003e08ec349807701d6073c6d482b31b2d019e022800100ce570cb03823f048e0402033c01f008a052c075823b0d2636a40008d9701ca08fcbd5806681cb007c022814b1b5201dc6cb85d301d61c04349840f047600042e083e70992583c45288390742206c29a814d12be0d2203bceb51831019e48b83e7010a30642e9960f10721fbc59e861e808b0114188800104ee007c0338077128a2b2433840778e220c4413b823f0cd603c411b834f069609e413a816b0799019e0008045062208fc015801f00ce1c3c12e80e52e0a0d3c1a5827904ea058c1e64067808a000413b86710e161c7c000804504ee19c414c80670a1a5a02033c001008a09dc188823f00565eac338870b0c950116022870f00ce007c000807702ce07bcb198da904c6138c4f483e70d26084c14ac62b1419098e0b381f90b82277c32082e483df007c03b80670b2e098c1f38da903461a4c26785912a8615840b380450e1e00046cb872503de187c30c824705ce13ec14a42e7913600c442c8629033e51fc2ff41ef8cfe550c0f7861b276a091c2058295884256ec9df85410b9212720f7c617010a560c0f74263808a000403b825f05ca13ec210846b07ed097e00095470a95084e66781cfab963032083c107184506a6200803102be04345064077839e011438782132c66007c11d86931b52019c13183e709c601dc00e81a90cae186cc0784488353068c33f8d97099e097c0d483fb1619098e00f80450e1e084cb1981cf00ce0004131861b2416603c157815f0ca1098e6d481a30d26133c11d865704be0fe430f83f50bd213fc86890e3086a48847a7425f9b2e0ff460c93ad1819084e0e78045049e16820e7c0450e1e019c00f8001039e1dac6d486930346133c10985c107ce138c33f823b1db63b6432495bb0a821af420d423b8d2636a43a5856b1831084e00f80670ed61a4c000804500ce551408086190cae158400f876b1b52068c2678d970b820f9c33f81a92b0613fc8c241a98346133c5af8c19166a1bbc5ce4101880624fa075d7eb18610116033801f000204040d4871102ce5c043738313061e1db42a080451b521a4c33895430346186c30c80eb099e091c05f856104be0f9c27183eb0cfe4efc2e492650da63b7c76791870cb60ee46914045ae02) (ReplayFast.packedGroup 6 0xf92096cbdd17920e9461c41198232187c8e893570d95046691091390d9503be07795a2822b00044a84111aada261a087c0010e25041e334836a820b1ffc27e41018cf6109c80840ff89de159408840f18ac603ae2e98dc70a8d03a627a840308121f32072c5490aa2456206ac86710ca209488787ce81a318ec9b340c381a25aea05fc5230f21009600b8025028502f685e927c81373c9421b8f2681332de45e982db182d024e11096ba812316f4039407996da0d645b84077aa2a0ad43654075a15648f2039d5d308dd01c65d1815317a501be2158429019232d2034ca91159a103c55b405d89721a8a02dc4050c4100861ce8190803f131494e40118b7656e2000d413000221c40108001060e0044b038c690a2a0c9a008c0210e1e0004183805b003e0044634806912164a3c02e861880d30c1c120915f1569017632b801100020084387801f00b604a409c8307242204d48e1811d00c2242c138877500d20d2c32a83a10d0a017437589b10ace218c38c8869186e2bac5c2875f082d01760c28e47006a0172034c63d0ce9016e0108001060e007c02d8c690a2a186202dc001060e008400f8aef0c7a09746348ad5021e04ec3ba8674804301a4000805b23864cd418391bf025a05bc38589f50022008453d83650fcd008699a91c3060e46fc096816f00421bc408e89f50e32219c40689a906ca30ea034c00100b6470c99a8307237e04b40b7870b0046000402d91c3266a0c1c8df812d02de1c2c4fa83770002016c8e19335060e46fc096816f0e16004403089f50ee60bd42d392410ce2207c79090972dc241c4220908c80bb11541648c0c80b70004030805b003e0474002806900ba1bac01084af0ace01bc06a871910ce2034be583a880df0d0439f8d9a80bb01a4000800500c2016c02e818508aa018a034c001003e16ec00281390429016e2de800100b6090400f805d0b8201a4037890b1362008408e95350e32219c432880d221e266ca6e8685018501be00285bd042901a602e801f0b8204742de8b0080c7391c031406797de30c460c89590c8a198a031cbef17fe303460c8b8309de25ca030c24526690176000801f0e160174183807103124cd202ec70b060e237c8df805d04824cd202dd3350001007e8df800080230014000c011003e080403080630002004400f805b00ce01bc334801f002201842ca800100b65d0c031806702ce01bc2dd8295039e195c1f38d97020e1a4c0d180692b06187c2be8627023a277a037c1670b2a16ec14a861880d319fc008801f2e86016c08387270cae16ecaa181cf10fe21241fd880110ae1202033c1670b2a1c3c2e0954703f208fc4ef86410462226c3148d4f114d0186008806300c219a42de85bb13490186008801f2e86016c03b869300c6068c03081cf09de15946cb872500ce01a41f393b5022256ec2a040698022007cba1805b000218641fc86fd0e1e482c63c82af02be041c1a685d929a60e843a440678022007cba1805b1b2e1c9403b8693034601840e784ef0aca195c03383e707f604441fe958280cf16f400840638022007c031859502ce16ec1da876d141a01d2031c011003e5d0c02d869300ee01840e780eb0e02103c6cb85650b7a0f9c08383fb07c5011632d8565008901862dd801080b70044106801f8022016c000801f00c2186c12382770f26108429486110f2a0cfc05d406180b60044a188945040e007c008805b286219a44a28001110a1c3c0ee85bb0b7a018414c861f048e1e4c27d84212e1612b4308944f0bca22541614061aa86195c1fc8617010a30d45ff86250ec619fc43f88491002204c42b8c0d0a1213c42408e3480b7004402d94a9128a081c008805b2952007c38780010c32194c30d8247128a27cc2dd85a7028a16f49a1833f001607ec037405b803e00443358945040e007c33589450002004444286690e1e16ec1bb85a7028a16f4030805b00c60f04387820f11c1016e30f92410e1e190c4a281fb1a86016c03580e480c3185c04287790125007e0088001003e50c44a2806104ee27541628273033e00c430c84fb07d6081c3888067260a4ab2033c3df05d644b4308938c80c350c4030401f8002004400f8277295225144ea8273058a16f42dd8619040e05144f994a90b4e186c9da89452302019c372806907824c14005806f9a860862034c1fb06a1019e1fc8145047252a41bb85a7128a4d0c17f8063260a002c10e4063869207ec02d401f8002004400f894500c319c410781fb13a613743ad40458d0e13bc207870113ce465436688111016177426887f11082443c40b845900e65504ab78532803f05f4008c045003e00440ff86930b86073c2e283e71b52365cb758106802300040308277008a25144ea80110e22007c031861900ce0ebc26b806e80cf26fc90585ab09aa0aba031c061000209dc022894513aa004413981690b56186430d83b5115e00c427d83eb0b165712030c001008a004400f80230ce2018414c861f048e49042e284e300c602fc2d58e0d012a3d1c0a380311fd210840c083ba80c700f41b8882f00d10186022801f004619c400885c5012a0ebcb8a968100dd011600887110e3a00448da866b0022473c0a5804501320cea022c001008a0a64335801f0022473c0a58715036646ec03281f3058a03fc0cf83cb0c3e091c01884fb00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x5240bb816d001609d40a0414984ee590c015801b04e6035c0a4816684ef00ac00d827301ae059c5118149a7aa1b6c13a847f0b76052213ac02f004e006c0e0874084cb0994168827383c20f3a132c27304ea0b7c13a827304ee56b41329079054a09e2132c0bd05120992149c28b04f10a26ad6967484f32dac5b6835316e10996139963504c909d613a8273ab5a09cc1b9893484e70f0cad68273270a02f413c9079054a1e5c5c14279aef6496213bd6352a2909d6b1a951284e70f248ed915e84e3590c51142639a4e0e3c6ed426181ee1b3a0a1c145028601348af425f900e052212ec7cb04c1094600096ce849f0d4c5c8406d900e01b2126cadd1722047c51742478aca4362097c1a5025d08ee33f8588846f008cb9a936f294d08c613e80ae843b1bfc1d5961a83df09ac45f85b6832300045cf8355176d038e0fa81f906b200145e9409394ae2e92007c0510052001400791bb01260f2412887230e3e4f5410e86e517ca0c9c8fd80be81270014049400f8052003c5f74029801e014401495c31aa606440718620832319bc30f83b1064a026e0028309060e0f246ce8089864607bc04d402980a216ec2de980f048a092422486170112539c89783f300521b94184829c8053112404494e7005a00a42df83270ef6050a007c0510b7616f40428191301e00a4124844902f2001430b808901a244bc16586990cf6516c007820f86125aea049c309012646ba0c8c051000a03be000890080a301440c894130ef61ea453b40518b7a0644042980f0b7603bc0288617089103be0c8871501de082e105820f128903be2de85bf03220214c0785bb0052111404480d1225e03bc26186c10e2a001c1ef81ce81df111404484c30d82021407787150afa5abc118800707be00042f042318416083c52a4029802e00a4224840b29ce02220c8d3d90321086659581251ad506465ce85bb0b7e16f411d81910c4a08640928b4707f62d0a10cc9d90ef506462dd8237043206444de877a843316f42dd823b048e08642df83fb13922d1c1ce8231102a50942bf877b153d091e73a8e5307f638d211dc2190b7e16ec123823b1cea2d6471a81250462205428585090eba15fc2768abf2bb60834adb4247ab062dbc0d4839d041a057450e8b43028a189430b8412847716ec10c85bf047608dc0928ae8847708c440a903f046f0004acd8d6b041a12aa118c2390f660c840008301176902fe05f87ea843b4f540684219a7b616f42dd85bf0c361b0430f84a50c560aac5ce8c0d15d225645024213841a059a101c1fb02cd07f62e992490a8d07e65c98355146107d60008baa83e730641ab8b9280df01bcb7084292ed200b40b8850e83e3006cbb041ef88a210fc85141ed9bf237c20eec7f5189106a663a94f91631067e33b8675225e5eea02fc05f014e067a0c8c0010db200046a88355151d017e0c88005171a017c5f291b50351017eabd805e834728ac2ce8be2831f5a34447883d2a9d017e5f6805f0cae068c5f88beb0ba65a34343888d111e1d1441e818f17c217045f185630bf5068e0d18a2b032208345f441d583fe2b8a0e9c0011749017e0cf805f035328ac0d1c00108e5067e0c880051719017e58b963d0e3a1c243918561233e2fb430c83f900be2fa20c8c191171a2f340008353174906460008ba5000224045f68bcd06b228ac5f7819117d2167cb6c8bf10e461bc438383a70cae2fac6e9868710aa2dca0c8cbf1179a06445f5870306b228ac5f683a70d0e52f444688910e8a1f5c0cf86572ef2598c5b9419f90aa063c5b98c6517c106460008901179a2fbc1ac8a2b17da1c1c38f859d0b2e2f8c5f286ed0cd65de45f88b730d020f52097d54704fa4e44019812f10ea2134bd093af0f8e4e843508e79114101963858065169e46ea0c4c1d30c3d05e612281da82df5e8caba41279c0e3c2c22884371e11045e5c6813f0cde029e5f78001144d021e000803b827e19bc011866915f2195c045816f014e08e430b812702f2474c11a89eb08de036c06480d9243a188c1359011070a1b9c372808716e6177c01d833116d9021e57c8117010e0b0437586930d660f7c3418292822f1bac0358117078629743598c770ac21a0c392820d031a12f402a8ae30abe32220bcc13f0cde05e20c0c6c1053619da093c13f0cde049c064846f299a05e6a9c83c2824f04fc05386170cde19a457c921d02f2474c11a89eb17de177c01d806b022e308c1988611024e364a0bcc13f0cde0f0c09f866f004610b417686732aae1b2c309923c814f04fc33780230c3e51e4064936f014e5c441e140a78c3e04fc3378023096a0214053811102f25c6a0becbb52dd22e720bcd47901924dbc891975d0b7630ac4ac96bd1872308c2e68fc4814f187c09f866f004651e40649355097e036406d912307da5d74042816f0cd22be44258019009e10241c286e70dca029c3658dff05e5029e0b680a70abe0afa0b7c66f004619a457c958b02de187ca3c975d07da12d406d80d902f206ac73c918107021c4c28b855c82df05bc0bc802d035606bc06295a3272209f436082a682f311bcbda874282df474c73e960b08dd05ae123823f006105a6122816780020f0a0b1cca5194203c4651413f827e1b1c25f94790c31044e117811282bf46e4364414797260d4c5d5413f8c3212cca3c41338756) (q (ReplayFast.packedGroup 6 0x74b8c941308de19d43d48166800f006c0078183001a50a400397190856504c042861f0096102400a86cb00461dec2d38066802b187c53c861a801f003c337801500520014050402980360054007866f022e19ec935808517dd006e00a800f0cde003400d84e10d7e08dc08b867480370034a0986cb0e9a003c00d82450cde1a4a00dc00d0d961a142df800717ca19bc0428189168636c447c8e3e802b184400686130c0e00a43654011800a000405e400faf8e003600a800d000e014417694cd001e19bc33486c12f52004433b801b0032331400087bb010e0df47054011801a005417694cd00760042028c01504ee003a01dc6c10cee06049354015801a001ca0985bf001e19bc36286c1000a455c08c80150036006400e806d12f6013c0c586d5278e5f44a3c830701b232640ba8d9d0c22026c05f8be4802b003c3608677000e0034002866f0cd2005413e83091b6a043c0484015801e1b0433b800d2372187c1f685bb0815003e00685bb27b9003672294130cea1a5c00680fb01b9003633a86c10c3619ec14d8e45018a55ac00282f2800f00340078007002a19d401986c12ad500560038001001e0034a09912f002a032406c84dd0eca1a5cae88a0700ee021c1ee8db4802b11bca3c94cd2506060430f400780765c64b84800f001a0ffc105942915f25c64a098007272219dc36594cd04fe208430a92bb0aad001e34c8673000e005406f92bb29720e2a01dc675282600ec0ac800d07fe080a01dc00d09c200ec33a400f8002003a01dc6110c0e0142007c3ff001a059c007861f051608ac30c800d01da137427086bf0cee19d41d9803b107e183c58840ed9bc207ec007861f051608ac006941307a200ec5788674801f16ec25a800f2e36044400683ff01da0bb40b340ed896a003cb8d81110c3600341ff802314f237841558767000203141e8953902cd003e30b815f0d2e5f6c1458545282612d48dc86cf2f7e138430292bb0ab90036007980f07fe0034145800f048a504c16580050a7a516c1e4813f0c2e0a5405e830b1185003e1ff8005052a187c30d8a79001a0a2c30f854507fe02142dd8325096a5c6c08880ed01362fba006c00522be0c24a0982cb2d7607a400682490b7616fcac582930aba44bc33a86bf001d0a562ca811483d30904a09830904922aac16585bf0ee218640f485452a0e4f94b72933b2f7e2c42006d41306120b2c002800d235d0a4e2ca88fa83d300142df958b0ee216ec30c91810a8a06ac93381e92f7e15720afc15f0ced0a2e6f19428851330c460c840f17dd09e64f18bea84ef19bc0b342758e3a059a139c001176909c60bb8253822a00140be421f80022ea206ac0d5000a087a110cd61099a364210fc17d00e301c4b4987e90e45069e0008bb681ab069c2e180d50229069e038821482930004b2140e78ac61c94376943281ab5a4c038c00100e2052406a8a71160e1c8c16e871d0e0e29cc5338a610ac229943788a6d081e4de48ca85d914d1035603885bf0292035450e871d0c320fe4509870714362c1c50b840f0de20b7450a87230ac2287c8ca85d91431035603880e701aa2c1c39182dd0e3a1c1c2b086f10b7a2a6c5508a9526f201c4540840f152646542ec8a9681cf039c06ac071022a001406a40e7834e1c743838723160e01c4bbc861b01ce087c92081f91bce2754307860300be113c0e5c5d91465069e0a48071034e2934583872305ba1c743838a4f148e290c2b08a450de2292c20783fb232a176452441a7843e1c940e581a6843f01c451e41cb829201c43768a3b05ba28ba0d3c683073e0524038887f102628ec58382dd146228acac78a2e82931c5408a80050e2a0354038c071160e05240bec00114ba05f20a4c071160e001408a4071834e0524000807114ba2ed2038c00500e1069e0a4807106aa0d740028b9c829316fc000814915a60b740a4919f03a61c8c2b08001034e2eaa0e4c121023e32820a4c071000a0d545c685bf05ba01c4002871d0de21c8c2b0919f029106fe405910f1022210432d86870e6e0cc431b414986aa2b445cc81f902922e42038c5bf0002045439182dd0e3a1c1c2b086f1037e0d6456b8bd317b22f4403880c3287a103c27783e8837f00040e98bab15a6069e5d88ba9176e05b6a1e840f1016205c2e78bac829313bca1e8153081e0fa2073c00104e103560008a5d14be12ac53840c380022f343fb8a2a814b13c406a404d80022bda005c04d001602f402091fb02fe072c005804d017a02940208f28814b002c132804d017a415406180a52109030e02680bd023a002c13282d923f64d4c6fa900320622e8c58e8ad324060f6c8b387d30ea21dfc3c481be814b039c15891fb26a6400c9629030814303bc5f7404d8016541c11091ae80170f240058309009a1f448d780a10aaa4e8409495fd08fd0286b728513108d0136b7283c9001646bc18480c2807f2e645ec83531761002e00596e50a26094c0f083cf058e44dc01f804302d9002e0b38273059a0b1c0058ccd009a028400c8148814309cc05085c504e9028613982c701420b3415396e5039a028a050c3c904e60b34163800b019a0b54b72824b04f20a2c05080a529ba069a026c04d0392092c6ca827883930a9c0e4821f04eb16f423f404d809a011c0b6c2a3052505269ea86da801709cc06b801b0056) (ReplayFast.packedGroup 6 0x42c9a981c1028508ee0008bae844b2dd416d8bce841f58b45be414f8dde170cb1e9635164a36243378d83073a17043928d851ab2053ca07867f0b8235620e5c5d30bfa151a0d0c39303421a942e981cb0756000402f84cf009215ac2fc8837104a5d6c6bd957b1afd072e35281cb07ca133c02f41cb8d4a15ac02f41a38ad62cd20cfc1a32af6067a0d1c39303421a942fa8e1b06e215ac1f283ab0002357a0d0c5d30e4a068c143419f8d4a017c26780490ad60f941d580011ab5055e383819e809315ac0244105972e133401384f31a25009e2b7918e802f009c00b824a81f719bc07d40c387f255fa033c3b72ef1012e16b84df154500f601e80c3144500f6025803d000a28a41cc80668187012c01e839d00cf16fc507404b84a628f40258a2d0b7a00f2025c03d000e0244392804b1462019c51780ff0125019e01e8007012219fc37e80930996072c33c8a370e0e19ac390404b807a16ec1298a2f0dda00f40038091009619fc033404b807a024c00380910096132c033c5bd1459012e01e8b070cd628dc32b80070342024201eca3504a600f451786ed0096083c32b866b012628dc2678067141e04140618a2d0cfe0682061c253018600f41078067141e04140258a350126133c38d866b0cae158451786ed044a1a0451095471232055c51997e9051a28f2112c4cf146e06865988a3c820b0e741cc81a080cf012c033820f018600f404986570ac228bc2e28a2d07f628cca6981051021083e01e969304a5012e01e825300960242061c03d145e094c51a80c3012257843378a3109de158c51e95d90c3220349f340c3818628c41299635146e024c01e8a2f146a158c0248a3c8343082c51440c3a7aa094a033c67f0b8a28b201ec253146a024c0d08a3d0e4a019c518858f0b82578451684e3007a024433f8ed90b86283c11d8a29000a288cb1a839d01c228da033ca35147a068412980930a42174c0338707146e0124048816f0cde27cc6f380c280cf094c51a8067012205bca0e40678a4228f40d08253012628d4267804903fa019c51b420b800a288a0d0ca3d04a6024c51a856b1462170451685612bc2024433f803d2c6a28dc37d86790b9a28ca0ccc66f137d05be048866d012206640b7866f0ac2024c6198c0f0e02103c30c83f9232a172c6124199827e06620b7c001027e05bc0ccc59d0317170c10a416f8ba604fc33785612bb220340b7937913cd05be2b08ba90bd62f4209fc13f00e319bc038413f827e0014049866f0ac216744ea95d90c32186c00a880d104a0fe493591830cf611748818c04827f19bc0a580050ac22edc5cf8301027e16744ea8c0f0c32186c00a823923a6175c20585c515d504fe0028b9f06aa28f208cc56b0125024608c85c3012102c60aa8c348123044409f8ae7023200045d991cf02222e6c1ce80911852066408c86ef182e0d5451c943f0dca30dc0588c210b8213cc0b7818b04b6034a0cccc21178e04640cc85c315cd06660488c2900022ecc1568c368233044408c813e82df08943d241558222013209ac11104162e6a08cc119182e302c0488c2902222e6c09a8ae7024a317c406883717da15dcaa78c36826b302c08c8c1717da02446148c37051617145fe4119a36a045e51c8001022e2eca088c001176600145ed816f012230a40888c3502aa2f1c8d28c0b235e04a409a8309000a2f6c08c80011766246c0cc84df182e1d3c61b4155812230a408c8bed12360db40aa811d026a04a409c8c0b0332083c0d08bfc841f15dc74483fb1171068663281a08333097c62341558e52044461a8091185200145ed811915ce0e645f6832b064e1b94a1f8c0b0dda15dc0aa831b1236442c12482ba8233170c5f68091185200145ed8c0b0dda15dc08c8a39236254cc5e38729071a17140aacbed01222ff46148f97048a2e0208cc005023104460aa800517b50246088800117b62ecc048835b186905be1ac8a38812330dc0008bb302222f6c1d3809118422f1ca188c17293606640b7820f1735097615a825c85170fec597427f800231da11bd4130c45057e1cb815e845700043c6422980021dda109c0012a2d082e000957284070004531420180022a0a0fdc04d1a4d07a634f979e834715b42f3418b8e4a58da0c4c39308f5060634197c082bf1a049cc40919842057c573819b00022ecc61b94310122305a0b7c001022255ca0afc2011472044408ccbdb06b204620accbdb02ab000487d41118222294a09fc04d18690446088811980022eca088c3550221045e1ac835517b604460028b9a81df0004b3840c3afa65bb2053c2d90cfe0552050c6a500bd024e049810f1719024e0508005179a000402f80c302ee19bc00380ef0e462fa45f28bf1012637440d140a1814200140538b8c81df043c5c6800501de030caf28bee821f074c02f800706ae0d545158bef17d246d4337872303462f945f885612bb224e430c40fb82be186a076c19b2f8a4f2206fc001167d015e02a88cb00ad03760008baf2d5a2e5a05fc727071a1cc43e2847909624f242ed8229068d026e377839b0d0221fa048c3ab2935021e34082f680ef0b6c5ef406da4160aba033c68502dd0146176875702b9012e33796928077508c80f802987f62f9200dc31b02cd0056b6a861a801f573c363400d8426094a003c5bd001e001c0c1800d0492))) (q (ReplayFast.packedGroup 6 0x3a4a082c05f01a23bfa075c44b087e402c068c33304ce0c2a064c3350c66405c77f844b201501766d98635089610fc82e405780be0064b1a872327aa46ec06884d900d6017425c82d505a613a418582070b7608341998331028a05cc7e7402f805e015c86a90c7086a3d4a02bc057217610fc79c40578862112c7a1402f88525da4215802f005a03641de8175066a404c8148443204500be214842b005e09a2013c0410a3d0086b1a8027184e1c8cb1a866f012630bc9ea9635182a133c8dd96350042015c61987250ba603242b581fd0bf20e84342883d013603ac1d58b7f27222f12075cc570c3e54bc33b40c98ad62d2205cc49509c5015e02b87232c6a0fe401393d50cde309c0488279015b133c0494057ac6a009c00c93d50a3a17a405c8fef184e046460a40278b76009cb1a87230cde30ba013d635004e19fc2de8bfa804f081c01080192c6a4f546048c33182a1c94013839d15c9009e0548565021d008600296351731006638f86e52c6a047419380c9004202b40138d2527b2348400c820703fe2e5c51185d3020a1714677401980421c7c372811d064e58d40138ce300421c7c372811d064e58d400c802719fa02b42b28b1504b24f646908d25041a2e5c07581a116921a1465e83a1272222aa013c019004e07fc010963513fa3022013c01900421c7c372811d064e58d412c85c500320084b1a80271c82048c54d40278032008438f86e5023a0c9cb1a8259040e02b4064835515522b34561828b15150066391866f004258d408e871f0dc616ec9ea80b90bd2147c2e085c3015a032437283270e46195c37880191a4a2e5c6778b151a420684266867f020a32f48c58a23153a1d943428b3b0cea049c8918edc8033047438f86e30a3e0fe401096350b764f5405c85c10b8602b406486ef0032009c08f8abb159a2b2c5618a9b0e4e0ab46228a7528a62a743b28a4a804f2d6c5a28b5716c2286c26684f3004d0066377871f0dc6047428f85c10b860084b1a805716ca2d145b0867f00320e6c3178a9d0eca2bf202bc6ef004258d42dd93d5017217041ce80571d6e3afc72e8eab099a19fc39391a880af0e74377811d0e3e1b8c28f83f9004258d42dd85c101921c940938e5b1d663a9c1568dd5153a1d9402b8c8e824f1c7c371811d0a3e17042dd80ad004258d400c87170cfe2a743b28e57033e36da00cc725004258d408e871f0dc616ec9ea80b90a3e170406487230cae1bc48dd917907420eac1ef82d926ae4f8436d81970056006401689791b6e13345e140ad80421c7c372811d064e58d49ea8e971a121c9437780ad1cce170c2dd85c116a23a3472480b9073a4f6474a84cd052902b638f86e5023a0c9c9ea963500423424092812316a207fc5594021a7b24f54b1a811d0e3e1b8c39186e5064e050c0108c030a3e5b842dd85c109c62f9430b80f517260c7c093402182861c7c372811d064e1c8c01081b3015a303c126820d0126301c024866f012102b6010871f0dca047419385bb0b8207046168b9f18023094377831d27b202b404841c18e3e17042dd86e5064e1bc4391866f01221a1c0e08b9717f23074377839d0cfe193a0e0c049012500860e081c902861c7c372811d064e1c8c32b86f127aa2b742dd85c115c62b4456d802127b202420e4c14301921c7c372811d064e170c0ff8b9106aa28ba0e0c14315d6170c60740f184ce03c20a1c1c1024604940a18a3d03fe2baa0e0c1430e3e1b9408e8327173d050e0a181c1040e1c7c372811d064e2b4409081628383050c0918163841a00f20a1d3d50286058c38f86e5023a0c9c5c94163824604940a193d515be07fc01e41438126050c0928123007a0f5c0ea41438e3e1b9408e8327172e174c2b184ef01921c7c37896352376050c0a6d49f0a61050e0a68cd707420ce463180f1aa2a0f7a064d3d52376050c9ec816305260704064812516462ca40e480f1164907268dd81c102c603240928123041a2842064c1c1019246ec0e48b2083830a4c06493d902864f548dd8207050e358c6b481c1180d0a1e10393d903fe0a4c0b1814327aa46ec0918a67050e29aa149c0c902c658d48dd8d67024a048c59381ff14d903260b186ef27b258d49ea91bb0b8616ec2e080c91ae62c9c6ad8d8b1b0635ec1ce80ad8cfe133405640c98e3e1b8c08e91bb0b8216ec28f85c302c64f640a186f10dca58d439193d5175e0fe43778725052635d459489771aba35f454e891101b6032469c82fd18b2015e18f80568527195c0108d550092043a010c6870dde19fc2668b310042462a0b1d3d902861c7c372811d064e1c8c32b86f12c6a4f548dd8ca719521a1c0b185bb0b822e5c64f96f514fd058e08e81c902c50886024820d172d050e391866f0e3e1b9408e8327237632b437793d51af236441498b2d024a0e746b685bb0b8236246b082210872050c14ac67f23510a4e38f86e5023a0c9c8dd8cad0b8607fc59b8d6c850f048c8dd80f103fe29ba078c68701e1058e38f86e5064e58d439193d523762c0c6568ca7040e19bc654868702c5072638f86e5023a0c9cb1a93d5237607241438a231942328c6568ca7041a2e5c2e985630bf620e440d8b1f19390a1e8dd871f0dca047419381c90e4658d49ea81251ac635b46b38a65041a097e603866f1ad207060248d4c8287174c2e58d808217) (q (ReplayFast.packedGroup 6 0x1a244b0409f80fe020c9d3882d0f8a02049e48983130a5bac4c0409780fe020c04089a313de2f0c6039593279101ee0e3809f050a02ac05980b5016e01fc041808101aa025c03d80a11346271c4f78bc30cfe4f2405f87c30da24e3a050c07f010601f404080c30ff608140648996812f01fc0418a0313ee272c050937f239e1fecaad89dc80f7071c04b807b04fa2ab41c340d580fe020c4fd89a7141627c406893a70b9a20ac447952712ea0c3ca47838907420a7c34695f7122903264c180c91389034603f80830102269c505898d13e2032633393c8818701fc04092370186267c4fb93c91315030e91b919900fe020c04093a70b6e264c4d686df06f5028603f808300fa282c4fb89ed040a4e249304073836244bc38494bb0abe01cc06c94e280cb3e647e686331f7d00ee21a8092804f002451140038006081c001891f003200142cf8561004e00ec51188c502424e944a7403b8032164c2cf85610b7a019401d88992b5e22ca01dc07f00fa048c9d2803b11ba20543c384b680cb01fc03e88d31152270c3b484b6804f000c48f80190b3e166400280091159000e050891f000a000c004889c8007009c4a780190b3a27444d991b513c201f404089f70bd20a2c2e9854d138a1f0c44791170e72262c1d080650b8a0f7c0c9896d11ba06347fc812500063f62013c0190b3a46d40bb856100fe020c03e80af105a1e1c05c80c3139e466c25b80270b8a236a061d1b5003216740578825106e158406193d313b9030e2e584f3236a00642ce80af105a1e1c413881b0ac201fc041807d233612dc1fc957f122a47040ff88d0817302bc413881b129625044a385cb048e55ec48a40af80fe020c9bb9103139d02864ff89ef015e2794279807f010600142db8b97105a1f1488b80a1178502be00c8561000a163c8da80af172d028650180190ac201940028971172e02844f2858f236a02be60388b702464e92050c6ff0032158403f808309e617649e7942d104e22dc407881b0b3a14bc4db8c07081e460c0618914804f009c014d1b50079009e01489c2804300044634009815e17d41388177014200640138695012602bc0bb80d1022e133c013800906aa09c4384871d0cae55ec5cc85c5171e19fc0108b9e804f02840578271004e032400c4027812600241aa8ad111de02bc1388177022e133c013883b0e8a55ec5cc865b017219fc3408b8f16d617040978b91172a19f45c440b980120d5405c40d184e2028400c80af019317d40bb866f027e5a4c23a80e281731ad43438b9e815f00241aa8271015e55ec5cc40af80120d541388b9728622e4c05080190b322e4427780930ac21c140a9840f0a662064406943d040e2b42004c00901720004abd8bb0801305dc05780b901920354a1880d10002074c0a480090ac206445d5816d175103562cc80190291034600080c90142081c56940c9817205dc06a866f017202bc0bb80a1001215840c886fb00022ebc08b868703ae2eb205cc17702f902be0008b86814300040bb8ccc8117504c0b5849b006102268e7825280df0bb41484069811621ca02ecde90a9e3a72025cf830a4e3efa022c22f045a56c48bf402f8e021c145d840278b0a1f7a010c6ff0d0e462c2e68b9480331c8c3378005001246ec5c393d5003200245c94019804e017c0488021001200641108a22804f00245cf401980420064b1a93d5237605dc02f81f902ee054c207857300de405c9788fe280131c8c3378091001201140644009a3764f5400c8021004e0114b1a96e10012043c2dd8207063605145d5840f1fc615cc01e4009808a00bc01091bb0012043c0248bae80134f5401091bb17ca299c6b88585001217346b74045805e009c1fc86ef0042006439193d52376012c10681ff021e01741ce80450b82053c02480e10cfe3552022c0451ae2358c267857729a10116022825e80bb2c8c0248b248097009c07a87230126009c0ff93d52c6a5b8430b820d0d4a46ec104804b017203c43b381ed05560cc41ee808880971c8c04993d5004200bc34386ef0636195c38f86f11636012c3408b7d00922de2017c05d27aa0284017856b183500be0178c2c80bb00bc01383f900421c8c32b93d5012630b460d84cf02b6117c300402f80ba081c9ea9635004e5b84017831b003246ec10680af009e4bc40a0802b00d2405c1998335214a0b8483240af9fc601a61aa806880bb4f5410685bb0ad100be8dd8bb6804f009c8dd802f176d015e26c84e6805f1a9402f8021004e1bbc8dd802f0092015c05780210d0e1c8c32b871f0de246ec02e804a815f0e6c512820718a901763528681117616f462a4057a3761a94b1a861f00ae515472287dc80af08c405791b9030d012e39289911092276a017c02727aa46ec5d54027a37658d438f80210d4a009c2fa80190dca4f5404984cf005e306c2b5840f0096210c8648fe320ca44cc98a9750805f0084352809306361a1c017980f0c3d00beb1a93d52376015c01740278d4a0c6c01080190e3e1bc437193d500be0d5402e80eb01a2009c6038c13081e06fc2b295d481d7058c61640d1841a03261aa803c80bb1a9402f8021003258d49ea91bb00ae00bc34383b300be00bc06480d100ba0cc4319830b0b1a04247ed86591fc5034688286768193017c064805d023e041407580d1202d047e2078069041a) (ReplayFast.packedGroup 6 0x41ab8bac811f2a941aa8d648107355c1aa8a9681035a745bd407f95fe2e7203ec001131d01ee0778b9080e707cc0fa4061899a19fc30f861b07f2195c10d825b2835012e3768730804333cc58c808f1891000e00088f300060d6c47e8001000a000c479835711d9000e010800311f90086025802111d1012e055839900fe01f40dd891f0006012c16d813501560e6403f808300fa02043c1877d0f4246640308239052e1a0c4828199121a4ddc484406181020004479877d246e441c47b835322be23b2025c00111e602ac1cc807f00fa02041a988ed124a0e9c0e883db11ee1f4c8d7877f023a06da010c04b000601fc041807d004227dc47289ad073201844ee84f11045018648f80210096239400189ad073227dc03f808300fa473c4f684f310450086010891f000601fc041807300c2268c4f7807b180e025c3be9199279e2794384800112e20d64a1f88b6812f0084030807300064df44d1407b93de000c4d1839900fe020c03e850126ee025c4168787096e06f41088b9680c301cc48f804b000601fc041807d000e027c4cf89a700f64ddc416882b0f0e223c25b893d00c216f4032877112c22454638897e80f7001c00189a7133e247c03f899900f616646d096350d0e245204fc0732a3602cc057809f123e16eca1889ce813f02cc1cc80070096000c03f808300fa0204376937709e220b48cc80ed0f0e1f1425b81bd0b7a047404f86b901421dc44a940b38732001c025807f00fa02044f885bb13a21bb42de89c50d7219fc91b90432792253c3b8898a815f01fc04184f300fa0e64411409f80fe01f42de809f130612dc8d78942813f16f42dd89c080f7247c0018999239e2672039c07b10560004039407b923e012c46e807f01064ddc9e788d7239e236a039c04b118e000c46687c3111e01cc3f6959c8043012c001807b119a239446e80af004101ee0258003013e0e4c1cc839d12fe26b44cf893d06124e1c11183a1237e01ec4b0409f800602cc05a89ad013e256a05ac0b300fe020c05a937d0efa46649d3894f06a600044b640b5923e000c03f808300fa24f44cf93a7105220b43ff87870f8a12dc88b899912fe09f42e0899726fe269c25a84648167000c03f808300fa02cc05a899f274e20b43c381bd023a46fc8d78961055a25fa05ac0b300fe020c9be877d23324e9c48640b3923e000c03f808300fa27dc4d6937d0efa208c8cc80c309da13c427985b5061227744f685c90e1200042c7943f0af2156204fc353013d02ae02588c0814301fc040898d2792269a039c04b000601fc04088c927922332032c2452bed012e48f80030b7e000403288fd014201cc9ea800100ca23f40258083015602cc4be8b55124e24dc4b585cd0dde13cc06986830b8a2592059c0af06a6256a057c3a700f502ae03f8083140625c4a1389e480e7170c03940a192da0d4c4a7407b80fe020c9d392512e4901ce2b0800100ca23f4025808300e601ec2cb85c5014202ac49789d113c226cc48e89c4815701fc0418727015e02e441586ef2a3a21fc0558683125a30fc49540ab86a62592050c07f010627bc60389b7187e271a03dc07f0106227c51f88b32ee222b439393770b8a20ac454868310fd01ce004806580020194184832700ca0c24b77406580020194025807f010601f41e480730142264c4ae83a700f50286025806500e60f2403f808300fa02844be83a300f50286025806500e60f2403f808300fa0e9403dd02f038e3ec2039c07f010624a44bf89ad134625841c8886b0f8620ac9d3899e80cb012c03f80650b9201cc000807b125225fc4b0839110d6496c2d9407b800201cc03285c900fe020c04088f727920de43e186d70dfe20ac2dc896c80e70194a948001132626b403f807d079225f41d181cd1f1501960e280730ce6012c03f807d01423e4481e807b00ca40dc05582f9205a1abc06840a180e6012c83d80b3014101962598064816701fc03e881d0cda073448a8af91f0e3e4c3198f8c81571b2c6f0926880f7012c03d40a18096028403dc0fb00f5028605080d10d9637848cb40a1815602844d685cd133d02ae49985cd125d028603e808102be030c3cf407b80fe01f404089a314062f0c49889fb27921f040af4073839a0792032c48d01e61392025c07b016602d40d2807b00fa012c06d80d9097e12ec1e680b7015606c465994e308d21ba4039870b0e0e032448a910501aa0192025c0b5034a01ec02580b703ca01f404081e71f361714040807d03ca06c47bb8fa5225e01cc396852d014102de03d81e5034a02dc92f82a6816f01f403d80811f4e02d47d281e5034a3e6c05b85c500e502ae05a81a500f601fc03e8f911f263e2c39989ad13260e8c04fc00112f9012e33985c5016a069403d807d225e51e4237802d017e06c49b880730192028406a8ecd1f063efc7dc804b0a56027c05589a2813f020c06188350bf210bc04f89ad1396264c4fb838d08fa034a04fc0c31016170c04f89b281ab028403e80b71f8214b47c240c980fa3ecc7d78f790a5a27944f685cd13c102fe03d8896816f1ccc0508a030b9627da05ac1e3034a01eca6f91550f3632cc83e86e8816707143cd40ab94060e945e140a1933a27b41d2898880f701ec6f6829f27b5027e03f8083274e1734416882b0f8a223c04f897f1332445c2d984f1127a)))) (q (q (ReplayFast.packedGroup 6 0x36007800d00f61c540b3827f0de61c64437883d0126025c06f85c10d6658e4050c5cd00250036007827f0de61c6400680df014a004a006c00f0e2a003204bc20d01e1003e38a8093000a05e40ed809704061bcc00782510afa1c64432910f0142008c00380ab13f21a1433b847f202102ae0498005001e09442be8203012e02aa050c097000a080c049800f04a215f405080aba35e04743138012814300140ac809704061bcc0498715001e09442be871910ca443c43487252826076c0bc86eb13f2040434286772b5a404405085bf0452105c3cb40a183b609240639137000a080438a809308fe04ec2e287d125060fc41f680c9160a19c2007c0050406080404b81db04820924a09817901261fe42e191a50b8216ec50083c9217a003c17a81590f4a03cc5af820e801f001410081390406076c38a800f0c2e147c4b180130ac2236411540978126195c32f800f02a90196374915910c2213418c81130ca1004e0328bd5000a004c046c1ff01e1020600280f080cb024c0468015012e0f4c0508065010219ac0008013121e044447381048143025c612800107a6023400980ab121e0e9c1ac8015027600f400e953323621f44050824507921b9404082bb2db203ca04bcb9506a602aa047c65b01250236611808d012e00145ca408d80025b446114083861203e2024c4cb0125004e055801306a62f5400080830092308a041c0970027004c5ca404981060064024859f011a005455e40838106006404980490b3e16642c98c251d1602ba041c019012601242cf85990b263094057808f0092309407d8093016a00642cf85990b2602bc2de8082815f004c07d8cf91a0a02d42de8cec8093307406991b5012602bc02480152af63a1c61283d71d4d0126612809301a630748da957b1822012460f40afa36a02cc73180152af639cc0578e7081a700f4046c013001102060408c20802703dc1229443002603dc07e808d01fe034c75640ff811a0054088408d81ee0914a218c5d01ee024c000800501fe04240468c04821319fc5fb40ff8cae5de2046c6ed184a1c9407d8849111203dc07f8065011a393c6ab94bd1bd5023637684cb07f6346ca2882d9011a5cd207fc0fd184503de07f80fd0222308c0028bd5000a020407b80ff0002024c082cc250f4a2fdc5d684cb0dfe0e9c20c86850d0e055c60f40f7800a000407f80fd184a03ec6118b7b02222eb45ea86810dfe0e9c1ac803d016e301437682bd1322307c342866b01ed03fe07e8015184503f600280012da103ee07d8bd507322b8207dc00515c20e745ca40f98fa2045207bc1e929ba19dcad68e7a80e30014000807117b903ce049882f09c6420a077c001000a2f7403a867081db10fc04940eb8896024a071c4470125038619996a8801f05e4000800506d6003a06ac06f2ef20382069c06f2ef103461ac8bd0810b0494b6b405f8d4a172c0d6805e80db19c4036407580e20f4c0b34071800e2ed403883b70126308c5748c39074e30ac2e682ad01a62f24b6191a508c501c6bbc83d3001f01c4101807500e25f6c0078685000e024c5eb8bd90b061974737911080eb01c4bed800f0d0a000403a800701260d6c5d88baf0cba160c68f911080eb080c038d7db001e1a1430c83f9002a01c461c8015004606140038001176a30ac5748b83074e56744448891111e1ff43eb883d07b60b6436784c70c02060426096c280e32f7400ac0150cde001c2f480e30e450056077866f00e258f4075800527b6186400a80ed0816005c03a82e903ee26d433780ef00e20054075800501da58f430c840b0b8a0fe49ed82392bca052c336842900ea03dc00c8561000e024c06a80d1010a113c18087d9025503c6004803c81df19bc03a80eb2fb6465a071c59701dd01d6337872301c601d4075866f0d9e03b423284950a2e060c20540758cde1b3c00380f108ca168c002840500e903c6337800701df163cb4940e38cde1b3c26386c909721a1400394a92bca0974336941301de038c8d7871d016e047409486f10eb21c8c62886192fb61584bb496a307f20f3c13c80d501260344285880b221e205c078840f09de414c29940f197a6567460d40ef81c603ac33786c90d9e02dc17182410c11038e33794130d9e03f433780e281db474c30d40eb80de186c122805101c7001c352800101ba09d4391816f0e1202145e9835301a9034e6188c2b08a630e2042c0070d4a034c5cb406f8cde01440b4806f18d6036404240e180a2059a042c05104ed01be042806f0cde01440b3827317ba5cd4a20915f05b209ac0e88bc880df01bc337805102ce019c252406f8cde0144a53816680a30004a9c806f27060144003827d0cea477c245406f80a219cc167953903c200cc1e8405180a20edc03782ed054e124c33d405185da0a9c003815d092e0142009d4a7068a14fc00940d991024fa206ac0070d4a2eac0b78bae81a705bc5c9400f801e1b22068c007180e1a940b78c02819b186c003913901f20982064c5a1196d000e001823280a7000c0294077986e01dc5c240c3a46e46640cd81ef27010306262914c817324d4bc040a185ea028494880b90fc2529a05fd1b5041502e605c8c47047a224a05cc24327e902dea1f813927d502d639280fe8167167400c40af80923092055c0011759028606080cd05f5027e2cc8018812f) (q (ReplayFast.packedGroup 6 0x34079406583a606140f3887710be443c3a2824302be03f435b959d0cae03ec165861a80c303fc1849605038a200a02cc1c501fe0c2402c96cb2b86220c403405980e203fa026cb97015a07ea015c2a9092219ea006c0590c360184006808912c6100c20480130b22170c02c91cf0b76170403781db09c600ac11f8a0d02ca05840d580cb10f640e487485af21bd00ae030804d001a02244b184090b8601648e785bb0b8201bc0ed84e3288e3f1c03280051cfa092c01581af030606d481c406583a60bd48494061801a02244b1806f239e13d4a09806100ca088c0f3870d2f9a14fcb124065a82600340448963080610242c8806f239e000427a822303ce1c340324061a826003404489630806164403785bb239e13d40b5822302c2079c38683c7084645742ac404d801a02244b184030812473c2c880590b76170403781db09c613d47f68fe9282608647f08061009a2832030c61b00b3473c00680590c2e033202cc06100b2187a030d1cf0b82043a02cc0cf0cae022c8e7801300de16ec0008059038204840aa814b0ce20ab438680e9027101661fc91cf00b2004c39385bb0b8201bc0ed867f00c22e5c377839d03224f8416c82aa80c3473c02c80130e4e170c2dd85c100de076c271806101fe0aac377839d014d018639381a900420182067d1cf00b2004c2e186570b76170403781db000204040c080f702f205f437781130cfe1c9c2e686ff2316018434281e1272206a2045c61f0b861704252405982ba0162037c08900261c9c045806f239e008c2e080cf0c2e0fe42dd924d0089033e00689630111022e00691cf011603364b182528117473c045859104a5022e00685c1239e094c06681970b76414420491cf0b82094c30d802302c2033c2379413049a022ca2d40cf8026008c828872707f2033c563816b0089032e072915b0bdd01160f2822e801b003400091fa801b473c28c800d0a3a186430f85bb09ea19c438683c702a2156408684a30846032a015c02b0089003628e96070c3e170c30c806f001a09040f8822d02ce07dc1048236801b003483b41c38e4a057a0d6c321060203ea065c0cb0bdd046e08d81c30391015642f80610ffe08e424188cb00a906461188186823f047c092812682774ce42da819b01bd044609d867f0271019e08786830cfe059c08880670209048e0d68b968107171401180830b7e004c2e180f3048e070c0eb800503b6048c1cd816302be1bb439382050b9a4992091c19129ee048c1288b96810703f400080fb06a6020c07f41ad835a07ea0e2d3d10389096600280fe849b00c414097b30ced06668e9967c82af081c0e1815902ae1714052819882af070c0ab85c50331055e0e181570026170c0ad8159049a09462e680b52d1d09362e181c30ea5092608c965a848f04140e1d39b01fe070c00d4233a332443c0aa81bd0466117433a86850a8e052a055c155272202ac0a5424381221a1c0af40a9815e02a204fc123024a044a040c09f040e0014040823d00ff01fc0c1423d8b3e006204fc09f044108ce0aa9103037908c6a298158845f043c08280ff2fba060a059c0b30101088e0478090838f071c0a085cb028501d600a807484430834129409388ae024a10dc42f0125086621e809284231134049420f8862024a105c40f012508162bb809281ab005406a41f3800209920a8c70d02a1078e0f181f284070054011412fa82604ba0d6c4cd0321008637780211d9505a609f81690756049a073cba9176e039c5d7412b82560d4c0d6407580ea03f20f1c11b00a2078a055c685015508062e6880483470ab409340ef8346024a006c00d01dd01c6006807083f3003446a4075801a01d2010c00d004101fe006807e80bb003402e41f3801a098a0f7c00d04e5077600681dc83db003414441e9801a08620f3c00d186104b6006812c83cb0034b5e4035801a00d2031c00d00c5046e006811a83c700345a641a9801a06a20f0c00d0ec50616006818483b700341b841d7801a0d9a0eac00d0ec1074e0068772839b00346ce41c9801a585a0e3c00d2c25071600689568383003450441bf801a39aa0dec00d1d3106ee0068d76836f00346e441b3801a3a420d8c00d1a1906b60068da283430034721419f801a357a0ccc00d190506460068cf2831b00347254187801a39620c1c00d15d106060068b4682fb00345ae4179801a2d9a0b7c00d195505b60068d4a82d300346b54163801a30aa0afc00d18710576006892082b700346434159801a32320abc00d192d05560068eb882a700346c3414f801a38520a5c00d1d8505260068e60828b00346ee4143801a3a720a0c00d1d7904fe0068e82827700346dd4139801a376a095c00d1a75049e0068dc2824700346954121801a363a08fc00d1671045e0068bc8822700345b4410f801a2ffa085c00d191504260068c18820b00345c14101801a2c6207fc00d173903f60068bdc81f700345da40f9801a2d4a07bc00d165503ce0068c0c81bf00345a540d3801a3a02036d41300d90036000800c819310a48ab96dc816b0fec04940af8aca024a055c4f30a8e222441286f900650296264809280fb001418491af02165aea035c06b012501ee01e8baf06b22f5a026c1610aa6214a007c3f505ad003603d800f0126003432f865d009a041c03e407b8e2a003c0b380971625) (ReplayFast.packedGroup 6 0x5c0038139178606dc0a28021815a04640e5825b2c750076007800d03b6022c08880210cfe052c0de801d02410086007800d031a05240cf801d823204ca00bc01d0036005c07f8083001e003400393910d0a0084015839d00e2044a010c017006611749c88685001e006c07f86ef001a000402e8007006200d401081430046004a010c00f001a008201ac00f001a022c33f818d0292076c0e54031801e00340de80ab0025008609b81c70025005e00e800703b60084003801d03ae006c04181a9002e003c006814b037a03bc0aa4021803a020c003801b0041005e00d8083000e005c010c6ef0246095c2718020802f043c0af81a9020a1c940b180550305001e003800f07b2005a011c1c716c5005e028801b004606a400b4007800e0144007800d0ce2379c01c4017801e003407f810502be0424087816303ca1bbc34180ee800f003c01a8007008a17041db875f0036012c30f801b006a01141db800f000e00348e980171cfa185c21480570b820934021805b00d600c407f405b8d7e08d433a40318dde1584018405984165f7a018c01b0352003c00680730062058c489815e80af003c01a801b23a6516c2e097b108de410433b4045803600d4007875f0c320fe400385c100460112025c3f9008900d6007800d0ce2012c02d80352dc21872025c00f001a006c8e984290073007401ac1e7044619c4007800d048607b404490db00ae433200ec5c1001d006e007840d04a5003e00d82590096045c007839d006a060a007c06302c600d4377800f00b2000418d827d003a01940f480390dfe018200ec059006a1bbc007875f0e621ecc424888903de0c0419082390026067400e83a12e4a057a030c0a1026d01663af806900c600d4377831b001e06a40ac806127ae0162034c0f30096045c142806906360184039406980c613bc01a800f02c6158c0e189690305018e18d80970035012e0258253041a006a025c38f001e018c0008141180e054c37f83ab0095018e01a81830dde003c1c7872910ee46640af80f308c2004a02cc0350636056c0ee8c5f021500d600d831b011900ae0fd81e3073a0e6c0ab81788037006c079802b045203f4015800f006a018c02c839902be042439280a880c71bb4007839900c500d61cc86ed001e00d4031c1d50e621f140f7815f022e5e1c0819106806b04748d780fe80570004041802b063600d40e7404b8e521bbc0254035839a00d4394802b0636046c377800f00c605b40a786ff0097012c4c887c50d0a191c97d406380560d4c07d4035825600ae0158083022d00ae07e80ff06da0f240e6802b001e00d46268114806b074c17a8ed3093d00ae00781ef01fa03cc0af86ff074e1bb439280d5020a0e5c015804b0f8a26443428035022e01840314035872e191c182402b840603f406a8105072e057c39280f30dda07bc0078229109220dc015811700c216f411595352a9e058a015c1890025003e015800f006203540584031820a1a0c087402d81c21ce2007c0310026057c0078061005a171401a800700d2049c5e1811f0b9a08142d8942508ba202cb6e8675221e4f040f3406982be00b42e28007030600040b182ad01f500d6016803501fd01660378058801f16f4009802b00da05540de85cb1cd2034c2d0807507f218640078233106a17e410d806880eb06f44f38233101501b600385a12a6a00c401a81990192004c034806d0002041a036c1e7041601ca034c1c70bd2434201ac001000a041c03a403181aa00b6048802b813617d403495350d4a504c04d803500fe00ac00985c52a8e04bc0348085005a00c404a85f51a8a081439d81a301bd00b6016806c810b1714aa385610bea02ec6a28e0d040a1b9c06f8127055a1cec45084212ee501fe034809b0cfe08140d040698cfe043c00986a5282600d404980ff0b8a04bc04d809d00d2049c08f828d028901a6a098035012603fc2e2809b013e01a43df87c3105604ec2e68085101e1ebca098035012603fc2e2872f01be01fca6940858336076409f40698136027404f963b282600d401586a5012603fc2e29547025e028c034808501be06fc3c2809502d1021601a94130136027404f809301fe171427893ab0226030c04240a38136027404f9413006a024c07f85c50cf609ac9c0819b01be13c49d58112813f0274a098035012603fc2e2809b0e5e117433d826b013e1f0c3d89381033616bc06f968f00ff0fe430f823900fd027e22e867b04d60274a098035012603fc04d8813107a17e42e685af0b5a4e043df87af282600d404980ff0b8a1cbc03f82390c3e0fe4282813e813b02b404d407f800201fc0d6408f93ce095404740678d4a1714045820700cd026e04d85bd02c5026e33f810e806b1a9401a4093848a0362015c299047e09ec015408f8416023c049408b82aa19fc0c3408981220124087407182fa03e405681ca803b09f41c18315062e4e4401984bf00e2007404e8068803b028c00e846e80e309f41c18317070e03140d5406f80364e6c07f4061810601bc0038061001a0c6c03f800d01e6004c0b1815f040a06e2037c09100021d7c0378061063606a4377800d020a1a0404d887d10261ebc00981ad0472187c1fc903f01e501be030831b001a01fa032c09f027d018607f800500b3016409a80ff00b201840e2806f0dda070c01a806480df))) (q (ReplayFast.packedGroup 6 0xc5ec8ba3042602440f9868720d2439c19a8331203a42a40f592d4801b001c002800300420034a188bd1040a0372010c00517a602bc00d8bd0803300942e986c2802b001c2ce801a80271c740034011800a000c109400b8bb2004a004c24f1751001600180f1000e002c00480190ac200148da823d0022304c56f8c1b180604940104011800e001400b80190ac2008c0088c09181e063c0144011800e008c00b800b001200642b0802718be553400a801115d62b9415c8090804f001c01180190ac2009c014c0150121009e4068837015a1802012c817221e174c0164023800e00943828005047a005c00c8561184e008c6038c2d041613bc283880b221e205c2998015066655040484025800e08f411d8007004a005c005800900321584002800117522edc5d88ad3005e174c10583752a99009600391b503e9008e040800b0012001434d4011810200240028091015a1a6a005c1ff003d00260038003001608f45cb8011171e02940118005172200245c980190ac20054abd8091011e2e62011c0110006001483a401f800603c2008c01103fe002a008c017000e002400c85610006004400f80250b7a2e5c00980271a1e008c60a4027800e02b400c85610006017c1248b151a4a066c0fe87ed1979009600380090032158400180150b7a342c6908d29172e1c042e980130aea016200fc007001200642b08003000a33dc67e80150b7a33fc5cb818f1a05004600180051722001c00a80070dda002400c8561000602445cf8b9917262dac58d86810e4a13bc587842501022e5a005c003004d00260038003001202fa002c0b3000d000e0008007000600a4012800502ee01ec00f8003001a002c2bd8011023a00860dc8012803f2f7c1ac81a680231d540bb800500420f2400883270a360c3461e400b81a2087a001c0330006077c0054017aaf6001a005c00302ea4c54b974003800e00140088025006a00f4001800b03e61d540c9832b126a544c8ec80c701b60b4c33684e90122007c00b8031261255d2018d08121421abc84e401f9e563c743578f26802f084401d80e3215a190c851400b806a00f40018005004a158405c80c701ae085c09889df2a65000e0038025006a00f405b8011003e000c02280388007001c00f8011000a00d401e80b700823fcc00591af1fa2000c00b8c03177e00c41008012806300447e885610a06065c07a8ffe802f001c0088005006a00f405b80411fe6007c00591af1fa2005c001c03d17be2edc5e58c1b181e0cdc2b184ef2006065477d8037029a0e342ea85d100060f6c0e887d5056e20f4baa80528017001c00f8041002200d401e80b7000a00940988193135e002c8a69005006226ec60d4031800e02dc2e98c5b1805007e003804100223fcc01a803d016e00140128c13175e301c197801f032602bc005401f800e0094609803d016e301c2778c2d2d8e00447688ff3064e1b9401885c9018245344278ffd003e18c4613403180624012020c0250022011c0218047008200140128df5135e50047fc80318062004a023c041000e009401a803d016e011400289af229a3fe42928c03040a304a022cbab175e158c5d44041806a00f40989533008215844ef4041804a0044020804380722eba020c02500220cd400985e90062415a01ccbab1b962eda01ac17719760044012800502ee05fc28d8215027a168a019c005006900960088007000a000401294310066167cb6c8b170e0e00843aa83c90c2e0b5c01c80411e4a03ac8524041841e00ec7944039a13e3c8c076909a80670004019803580420f22019c001000e0094a18803d006a4bc43088032806b05cc920851a806701040bf4025800e00942cc801a804b0004002915f017a001c01980050eaa00048af83c9286200d42df8024806b0ca418681710a3600f2012c033000a00048af826f1b7200946238047009e529c136803d0792577c141828f00f100ce2538006806300c44438c128063172c2ec8c2c802300840084023815a0da2010d1af00420c240008005236204a4aac96ba80430014000807d2cae16ec10a401d8cd6001a00dc0070e46001c00d85bb0032062a00dc007002a001c00e801918da170c2dd85c10042006c30b817a804313e427b851102d6187a00ec0070cae16ec00680190bd200845eb8007003200345e980130b7617042e58119002a001c00c84e3003a438a010c007001a004c2dd85e9016e170c00c8af30ed61704011802b09c60bd401080a50062438c8488119013100c617a85cd0b96089c03b82f71d3500ae00a80068047001c2dd80b700320372010c00700322bcc2f1800700320bd411280ad010e423c08c8c7e803b02940568dee803716ec2e0801b000e0054271401b8b76147c2e180070e3e1c1c0068041000e006403589af0855003e8a58007801e001c0b340178dfa0464358400f802e170c0074017801e001c08a91a502be045c0968013001e003408487990305001e110801b001e00340038001002e004c0118021036206cc0a181bb03f21bbc1c7821d0b8a0072010c0230026001c0108141029602b4124819b04a607fc08940218046003c0068013038e005c0ea800100ba001c00d802b0dde0e3c010815502a60eac2d98799111205f40338848804300c4010812080630464100402b972e05bc02681191bf5008e007800d0026) (q (ReplayFast.packedGroup 4 0x6400580af00360022005c00b21a100d6306802080670064002820b2ed200b408c85d31fca4342010c00f0006001c00c80010022310c0068021015e002401585c10122012400b402180160014105802b01220124abc80171116170440d97530011005e00b8b8f06a62e9a004c0090041003e00e800e80470244056802c803300640114005800a00fa018c0050a6d00b600280dc800f4f5400340298b3e001a013c597000d00963838006804700145e94021800a2f4200bc005179d00562ce8006801b000c00680170012005400f40198002051a00bc007003e46d40028007001a005c0018353173e0e9c00f8001172602bc1f280dd0b3e5b643838b990042009200bc00300022e1c0038005003202bc00182130a42005c006801f0002008c2cf957b00422ec4012c20b2191008e0028213072a140400080e701ba1a04aa483e516da2b4c0d290bc8033005c00f8005000e00040018213175650c4af280dd040a001c000866b01421dbc5d840178052001a004c001001100360028007002e007c006859d17a2165c5e984ef0ac200ac0018023003200941094019800a00046a480191c250096002800100320ae46a34023800e001400f800d0006167c06e400d800e58d40064021800a4d9c585842b21ce438c28987aa801b0014006802b0002) (ReplayFast.packedGroup 2 0x8003004a004c00e8003801a002c003800301e200140138019041600bc2e28003000e03c40138019002a00240168561002e02d48ca85d300210036015800b0006008c018800c8017001c014801e800f008400780072ed200040088003003200141058033006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39352 : (runProg 6 (evenMask 217) (s39352,get4 s39352 0) p39352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h80 h84 h94 h100 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s39352 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,Z7258,(R u1 Z4 1)⟩,⟨(R u80 Z797 80),(R Z4670 u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u114 Z1744 114),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5620,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,Z7697,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1067 117),(R Z4838 u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),Z5263,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2787 62),Z5786,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z387,(R (R (R Z4142 u20 20) u84 84) u100 100),Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z4936 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z5380,Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z6759,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4375 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1490,(R (R Z5070 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2258,(R (R Z5487 u109 109) u127 127),Z2258,Z2258⟩,⟨Z3454,Z6913,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,Z7285,(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z4751 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,(R (R (R Z5169 u20 20) u84 84) u109 109),Z1805,Z1805⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z5669 u100 100),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z294,Z3986,Z7775,Z294⟩,⟨Z1114,(R Z4858 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z5317,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2864 117),(R Z5820 u109 109),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z453,(R (R Z4184 u20 20) u84 84),Z453,Z453⟩,⟨Z1313,Z4956,Z1313,Z1313⟩,⟨Z2189,Z5409,Z2189,Z2189⟩,⟨(R (R Z3121 u92 92) u122 122),Z6835,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z621,Z4441,Z621,Z621⟩,⟨Z1553,(R (R Z5088 u20 20) u84 84),Z1553,Z1553⟩,⟨(R Z2289 u100 100),Z5516,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3531,Z6977,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,Z7508,(R u65 Z63 65)⟩,⟨(R u114 Z899 114),Z4769,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1828,(R Z5196 u100 100),Z1828,Z1828⟩,⟨Z2648,Z5712,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4051 u20 20) u84 84),Z7809,(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R (R Z4882 u109 109) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z5338,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2911,(R Z5868 u127 127),Z2911,Z2911⟩⟩,⟨⟨Z487,(R Z4267 u100 100),Z487,Z487⟩,⟨Z1384,(R Z4995 u100 100),Z1384,Z1384⟩,⟨Z2223,Z5433,Z2223,Z2223⟩,⟨Z3326,Z6867,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z679 80),Z4515,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1585,(R (R (R Z5107 u20 20) u84 84) u109 109),Z1585,Z1585⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5546,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3594,Z7021,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,Z7608,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u84 84),(R Z4801 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1894 u53 53),Z5226,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2689 u20 20) u50 50),(R Z5752 u127 127),(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R u7 Z335 7),Z4114,Z7838,(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z4913 u20 20) u84 84) u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2076,(R Z5356 u100 100),Z2076,Z2076⟩,⟨(R u57 Z2948 57),Z6713,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z523,Z4319,Z523,Z523⟩,⟨(R u28 Z1407 28),Z5048,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2242,(R Z5463 u127 127),Z2242,Z2242⟩,⟨Z3386,Z6889,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4591 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1659,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1659,Z1659⟩,⟨Z2426,(R Z5589 u100 100),Z2426,Z2426⟩,⟨Z3642,Z7153,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,Z7264,(R u1 Z12 1)⟩,⟨(R u80 Z801 80),Z4724,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u114 Z1758 114),(R (R Z5152 u20 20) u84 84),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2485,(R (R Z5631 u109 109) u127 127),Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,Z7708,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z4842 u100 100),Z1079,Z1079⟩,⟨Z1951,(R Z5277 u109 109),Z1951,Z1951⟩,⟨Z2842,(R Z5794 u109 109),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4151 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R Z4940 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),Z5385,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3047 121),Z6799,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z576,Z4387,Z576,Z576⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5074 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2262,(R Z5493 u127 127),Z2262,Z2262⟩,⟨Z3489,Z6920,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,Z7289,(R u65 Z30 65)⟩,⟨(R u1 Z828 1),(R (R Z4755 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1815 u100 100),(R (R Z5175 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2620,(R Z5673 u100 100),Z2620,Z2620⟩⟩,⟨⟨Z298,Z4007,Z7787,Z298⟩,⟨(R (R Z1127 u94 94) u118 118),Z4863,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),Z5324,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2881,(R Z5830 u109 109),Z2881,Z2881⟩⟩,⟨⟨Z469,Z4203,Z469,Z469⟩,⟨(R (R Z1339 u94 94) u122 122),Z4963,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2200,(R Z5416 u127 127),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6852,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z646,Z4462,Z646,Z646⟩,⟨Z1563,(R (R Z5092 u20 20) u84 84),Z1563,Z1563⟩,⟨(R Z2293 u100 100),(R Z5523 u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3547,Z6983,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,Z7547,(R u65 Z67 65)⟩,⟨(R u114 Z910 114),(R Z4776 u109 109),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1832,Z5206,Z1832,Z1832⟩,⟨Z2658,Z5720,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),Z4067,Z7823,(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z4888 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z5342,Z2041,Z2041⟩,⟨(R (R Z2926 u118 118) u128 128),Z6057,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z491,Z4278,Z491,Z491⟩,⟨(R Z1388 u92 92),Z5016,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2228,Z5440,Z2228,Z2228⟩,⟨Z3341,Z6875,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z689 80),Z4548,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1601 u127 127),(R (R Z5113 u20 20) u84 84),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2401,Z5557,Z2401,Z2401⟩,⟨Z3609,Z7031,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z163,Z3860,Z7623,Z163⟩,⟨Z969,(R Z4805 u109 109),Z969,Z969⟩,⟨(R u117 Z1900 117),(R Z5234 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u114 Z2693 114),Z5758,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4123 u20 20) u84 84),Z7846,(R u7 Z341 7)⟩,⟨Z1217,(R (R Z4919 u20 20) u84 84),Z1217,Z1217⟩,⟨(R Z2081 u100 100),(R (R Z5362 u100 100) u127 127),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z6726,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨Z535,Z4334,Z535,Z535⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5056 u127 127),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2246,Z5470,Z2246,Z2246⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),Z4614,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5599,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3649,Z7163,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,Z7268,(R u1 Z16 1)⟩,⟨(R u80 Z805 80),Z4736,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1779,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1779,Z1779⟩,⟨(R u110 (R u80 Z2493 80) 110),(R Z5646 u127 127),(R u110 (R u80 Z2493 80) 110),(R u110 (R u80 Z2493 80) 110)⟩⟩,⟨⟨Z268,Z3886,Z7724,Z268⟩,⟨Z1095,(R (R Z4848 u100 100) u127 127),Z1095,Z1095⟩,⟨Z1957,Z5305,Z1957,Z1957⟩,⟨Z2850,Z5800,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4162 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z4944 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u110 Z2167 110),(R Z5390 u109 109),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u121 Z3060 121),Z6810,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4418 u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u62 Z1509 62),(R (R Z5078 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2272,(R Z5507 u127 127),Z2272,Z2272⟩,⟨Z3503,Z6929,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3755,Z7366,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z4759 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R (R Z5185 u20 20) u84 84),Z1820,Z1820⟩,⟨Z2626,(R (R Z5682 u100 100) u109 109),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z306 7),(R Z4018 u109 109),Z7792,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z4869,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z5328 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2890,(R (R Z5837 u109 109) u127 127),Z2890,Z2890⟩⟩,⟨⟨Z478,Z4227,Z478,Z478⟩,⟨(R u28 Z1346 28),Z4969,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2212,Z5421,Z2212,Z2212⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6858,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4478 u100 100),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1574,(R (R Z5097 u20 20) u84 84),Z1574,Z1574⟩,⟨(R Z2316 u46 46),(R Z5530 u100 100),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3569,Z7003,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,Z7563,(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z4785,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,Z5212,Z1836,Z1836⟩,⟨(R Z2662 u113 113),(R Z5729 u109 109),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4075 u100 100),Z7827,(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R Z4905 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2049,Z5347,Z2049,Z2049⟩,⟨(R u57 Z2936 57),Z6197,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z500,Z4294,Z500,Z500⟩,⟨(R Z1392 u92 92),Z5024,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2234,(R Z5452 u100 100),Z2234,Z2234⟩,⟨Z3355,Z6879,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4559 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),(R (R Z5117 u20 20) u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2406,Z5567,Z2406,Z2406⟩,⟨Z3614,Z7044,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3864,Z7630,(R Z188 u84 84)⟩,⟨(R Z1047 u53 53),Z4811,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1924,Z5242,Z1924,Z1924⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z5763 u109 109),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4130 u20 20) u84 84),Z7851,(R u71 Z363 71)⟩,⟨Z1228,Z4923,Z1228,Z1228⟩,⟨(R u57 Z2089 57),Z5370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6740,Z3018,Z3018⟩⟩,⟨⟨Z543,Z4343,Z543,Z543⟩,⟨Z1459,(R (R Z5060 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2250,Z5474,Z2250,Z2250⟩,⟨Z3441,Z6898,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z785 80),(R Z4639 u109 109),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2452 u127 127),Z5606,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3656,Z7168,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7275,(R u65 Z21 65)⟩,⟨(R u80 Z809 80),(R Z4743 u109 109),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1790,(R (R Z5163 u20 20) u84 84),Z1790,Z1790⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R Z5655 u100 100) u109 109),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z289,Z3975,Z7729,Z289⟩,⟨Z1102,Z4852,Z1102,Z1102⟩,⟨(R u110 Z1968 110),Z5313,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2855 117),Z5814,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4178 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z4950,Z1282,Z1282⟩,⟨(R u110 Z2175 110),(R (R Z5396 u109 109) u127 127),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R Z3092 u64 64),Z6815,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z599,Z4431,Z599,Z599⟩,⟨(R u62 Z1516 62),(R (R Z5083 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2280,Z5511,Z2280,Z2280⟩,⟨Z3519,Z6968,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,Z7390,(R u1 Z38 1)⟩,⟨Z864,(R (R Z4765 u20 20) u84 84),Z864,Z864⟩,⟨Z1824,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1824,Z1824⟩,⟨Z2644,(R Z5691 u100 100),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z314 7),Z4038,Z7801,(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R Z4876 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R Z5332 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2902 u64 64),Z5850,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z482,Z4258,Z482,Z482⟩,⟨Z1358,Z4977,Z1358,Z1358⟩,⟨Z2219,Z5428,Z2219,Z2219⟩,⟨(R Z3234 u64 64),Z6862,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4494 u100 100),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1580,(R (R Z5102 u20 20) u84 84),Z1580,Z1580⟩,⟨Z2321,Z5539,Z2321,Z2321⟩,⟨Z3585,Z7013,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,Z7603,(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z4790,Z943,Z943⟩,⟨Z1842,Z5219,Z1842,Z1842⟩,⟨Z2671,Z5736,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z331 71),Z4086,Z7831,(R u71 Z331 71)⟩,⟨Z1182,(R (R (R Z4909 u20 20) u84 84) u100 100),Z1182,Z1182⟩,⟨Z2055,(R Z5352 u100 100),Z2055,Z2055⟩,⟨(R u57 Z2941 57),Z6673,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z517,(R Z4310 u127 127),Z517,Z517⟩,⟨(R u28 Z1400 28),(R Z5034 u109 109),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2238,Z5457,Z2238,Z2238⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),Z4584,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1617 28),(R (R Z5122 u20 20) u84 84),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2413,(R Z5580 u127 127),Z2413,Z2413⟩,⟨Z3620,Z7115,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3874,Z7656,(R (R Z192 u84 84) u100 100)⟩,⟨Z1054,Z4827,Z1054,Z1054⟩,⟨Z1931,(R Z5248 u100 100),Z1931,Z1931⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z5771,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4136 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1232,Z4928,Z1232,Z1232⟩,⟨(R u121 Z2119 121),(R Z5374 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),Z6751,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4362,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1471,(R (R Z5064 u20 20) u84 84),Z1471,Z1471⟩,⟨Z2254,(R Z5480 u127 127),Z2254,Z2254⟩,⟨Z3447,Z6908,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z791 80),Z4654,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1712,(R (R Z5141 u20 20) u84 84),Z1712,Z1712⟩,⟨(R (R Z2475 u46 46) u64 64),Z5615,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3670,Z7224,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,Z7261,(R u1 Z5 1)⟩,⟨(R u80 Z798 80),(R Z4671 u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u114 Z1746 114),(R (R Z5148 u20 20) u84 84),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u110 Z2481 110),Z5623,(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,Z7700,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R Z4839 u100 100),Z1070,Z1070⟩,⟨(R Z1948 u46 46),Z5266,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2792 62),(R Z5788 u127 127),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4146 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z4937,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z5381 u127 127),Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z6760,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4379,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5071 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2259,Z5489,Z2259,Z2259⟩,⟨Z3455,Z6914,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,Z7286,(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R Z4752 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1808,Z1808⟩,⟨Z2613,(R Z5670 u100 100),Z2613,Z2613⟩⟩,⟨⟨Z295,Z3990,Z7777,Z295⟩,⟨(R Z1123 u94 94),Z4859,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z5318,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2876 u127 127),(R Z5821 u109 109),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z456,(R (R (R Z4186 u20 20) u84 84) u127 127),Z456,Z456⟩,⟨Z1322,Z4957,Z1322,Z1322⟩,⟨Z2194,Z5410,Z2194,Z2194⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6848,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z625,Z4443,Z625,Z625⟩,⟨Z1554,(R (R Z5089 u20 20) u84 84),Z1554,Z1554⟩,⟨(R Z2290 u100 100),Z5519,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3534,Z6978,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,Z7513,(R u65 Z64 65)⟩,⟨Z907,(R Z4772 u100 100),Z907,Z907⟩,⟨Z1829,Z5201,Z1829,Z1829⟩,⟨Z2649,Z5715,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z319 71),Z4058,Z7810,(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z4884,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z5339 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,(R Z5872 u127 127),Z2914,Z2914⟩⟩,⟨⟨Z488,Z4271,Z488,Z488⟩,⟨Z1385,(R Z5000 u100 100),Z1385,Z1385⟩,⟨Z2224,(R Z5435 u109 109),Z2224,Z2224⟩,⟨Z3328,Z6868,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z680 80),Z4519,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1590,(R (R Z5108 u20 20) u84 84),Z1590,Z1590⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5549,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3595,Z7027,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7613,Z141⟩,⟨(R Z966 u84 84),Z4802,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1895 u53 53),Z5228,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z2690 u20 20) u50 50),(R Z5753 u109 109),(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4118 u127 127),Z7843,(R u7 Z337 7)⟩,⟨Z1206,(R (R Z4914 u20 20) u84 84),Z1206,Z1206⟩,⟨(R Z2077 u100 100),(R Z5358 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2956 121),Z6723,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z525,(R Z4322 u100 100),Z525,Z525⟩,⟨(R u28 Z1410 28),Z5049,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2243,Z5464,Z2243,Z2243⟩,⟨Z3388,Z6890,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4594,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1663 1),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2427,(R Z5591 u100 100),Z2427,Z2427⟩,⟨Z3644,Z7154,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,Z7265,(R u1 Z13 1)⟩,⟨(R u80 Z802 80),(R Z4727 u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1760 u100 100),(R (R Z5154 u20 20) u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u80 Z2487 80),Z5635,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,Z7713,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z4844 u100 100),Z1082,Z1082⟩,⟨(R u110 Z1952 110),Z5283,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2843,(R (R Z5795 u109 109) u127 127),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4154 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z4941,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2162 u46 46),Z5387,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3048 121),Z6801,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4391 u109 109),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R Z1499 u125 125),(R (R Z5075 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2264,Z5500,Z2264,Z2264⟩,⟨Z3498,Z6923,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,Z7290,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u100 100),(R (R Z5176 u20 20) u84 84),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2621,(R Z5678 u100 100),Z2621,Z2621⟩⟩,⟨⟨(R u7 Z302 7),Z4010,Z7788,(R u7 Z302 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4866,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),Z5325,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,(R (R Z5831 u109 109) u127 127),Z2884,Z2884⟩⟩,⟨⟨Z470,(R Z4207 u100 100),Z470,Z470⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z4964,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2204,(R Z5417 u127 127),Z2204,Z2204⟩,⟨(R u62 Z3183 62),Z6855,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4466 u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1566,(R (R Z5093 u20 20) u84 84),Z1566,Z1566⟩,⟨(R Z2294 u100 100),(R (R Z5524 u100 100) u109 109),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3550,Z6987,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,Z7548,(R u65 Z68 65)⟩,⟨(R Z911 u84 84),Z4779,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1833,(R Z5207 u127 127),Z1833,Z1833⟩,⟨Z2659,Z5723,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z324 71),Z4070,Z7824,(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z4895,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z5343,Z2042,Z2042⟩,⟨(R (R Z2928 u118 118) u128 128),Z6081,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z492,Z4279,Z492,Z492⟩,⟨(R Z1389 u92 92),Z5019,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2230,Z5441,Z2230,Z2230⟩,⟨Z3351,Z6876,Z3351,Z3351⟩⟩,⟨⟨(R u110 (R u80 Z691 80) 110),(R Z4551 u127 127),(R u110 (R u80 Z691 80) 110),(R u110 (R u80 Z691 80) 110)⟩,⟨(R Z1602 u127 127),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2402,(R Z5561 u109 109),Z2402,Z2402⟩,⟨Z3610,Z7032,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,Z7624,(R Z164 u20 20)⟩,⟨Z1023,Z4806,Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z5235 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u114 Z2694 114),Z5759,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4126 u20 20) u84 84),Z7847,(R u7 Z344 7)⟩,⟨Z1222,(R (R (R Z4920 u20 20) u84 84) u127 127),Z1222,Z1222⟩,⟨(R Z2082 u100 100),Z5363,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6727,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z538,Z4335,Z538,Z538⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R Z5057 u20 20) u84 84),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2247,Z5471,Z2247,Z2247⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),(R Z4618 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u109 109),(R Z5600 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3651,Z7164,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,Z7271,(R u1 Z17 1)⟩,⟨(R u80 Z806 80),(R Z4739 u100 100),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1787,(R (R Z5158 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u110 (R u80 Z2495 80) 110),(R Z5651 u127 127),(R u110 (R u80 Z2495 80) 110),(R u110 (R u80 Z2495 80) 110)⟩⟩,⟨⟨Z270,Z3911,Z7725,Z270⟩,⟨Z1098,Z4849,Z1098,Z1098⟩,⟨(R u110 Z1959 110),Z5310,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z2851 u53 53),(R Z5801 u127 127),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4170 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z4945,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u110 Z2169 110),(R Z5392 u109 109),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R Z3069 u127 127),Z6811,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u80 Z585 80),(R Z4419 u127 127),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u62 Z1510 62),(R (R Z5079 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2274,(R Z5508 u127 127),Z2274,Z2274⟩,⟨Z3505,Z6931,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7372,Z35⟩,⟨(R u65 Z851 65),(R (R (R Z4760 u20 20) u84 84) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1821,Z1821⟩,⟨Z2632,(R (R Z5684 u100 100) u109 109),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z307 7),(R Z4019 u109 109),Z7798,(R u7 Z307 7)⟩,⟨(R u7 Z1137 7),Z4871,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z5329,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2897,Z5844,Z2897,Z2897⟩⟩,⟨⟨Z479,(R Z4251 u127 127),Z479,Z479⟩,⟨(R u28 Z1347 28),Z4970,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2213,(R Z5423 u109 109),Z2213,Z2213⟩,⟨Z3231,Z6859,Z3231,Z3231⟩⟩,⟨⟨Z652,(R (R Z4483 u100 100) u109 109),Z652,Z652⟩,⟨Z1577,(R (R Z5099 u20 20) u84 84),Z1577,Z1577⟩,⟨(R Z2318 u46 46),(R (R Z5531 u100 100) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3570,Z7006,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,Z7598,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R Z4787 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,(R Z5214 u109 109),Z1837,Z1837⟩,⟨(R Z2663 u113 113),(R Z5730 u109 109),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u71 Z328 71),Z4079,Z7828,(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z4906 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2052,Z5349,Z2052,Z2052⟩,⟨(R u57 Z2938 57),Z6497,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z503,Z4303,Z503,Z503⟩,⟨(R u28 Z1395 28),Z5027,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2235,(R (R Z5453 u100 100) u127 127),Z2235,Z2235⟩,⟨Z3357,Z6880,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),Z4562,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R (R Z5118 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2407,Z5570,Z2407,Z2407⟩,⟨Z3615,Z7048,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3866,Z7631,(R Z189 u100 100)⟩,⟨(R Z1049 u53 53),(R Z4812 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1925,Z5244,Z1925,Z1925⟩,⟨(R u117 Z2761 117),(R Z5765 u109 109),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4131 u20 20) u84 84),Z7852,(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z4924,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),Z5371,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),Z6741,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z544,Z4350,Z544,Z544⟩,⟨Z1461,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1461,Z1461⟩,⟨Z2251,Z5476,Z2251,Z2251⟩,⟨Z3443,Z6899,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z787 80),(R Z4642 u109 109),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1700 65),(R (R Z5138 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5607 u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3661,Z7218,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7278,(R u65 Z22 65)⟩,⟨(R u80 Z810 80),Z4746,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1791,(R (R (R Z5164 u20 20) u84 84) u127 127),Z1791,Z1791⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z5661 u100 100),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z290,(R (R Z3978 u20 20) u84 84),Z7769,Z290⟩,⟨Z1103,Z4854,Z1103,Z1103⟩,⟨(R Z1973 u118 118),Z5314,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2857,(R Z5815 u127 127),Z2857,Z2857⟩⟩,⟨⟨Z436,(R (R Z4180 u20 20) u84 84),Z436,Z436⟩,⟨Z1288,(R Z4951 u127 127),Z1288,Z1288⟩,⟨Z2177,Z5400,Z2177,Z2177⟩,⟨Z3105,Z6824,Z3105,Z3105⟩⟩,⟨⟨Z609,Z4434,Z609,Z609⟩,⟨(R u62 Z1518 62),(R (R Z5085 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2281,Z5512,Z2281,Z2281⟩,⟨Z3521,Z6973,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,Z7392,(R u1 Z39 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z4766 u20 20) u84 84),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1825,Z5193,Z1825,Z1825⟩,⟨Z2645,(R (R Z5692 u100 100) u127 127),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z315 7),Z4042,Z7802,(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z4878 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z5333,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2903 u64 64),(R Z5851 u127 127),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z483,Z4262,Z483,Z483⟩,⟨Z1378,(R Z4978 u127 127),Z1378,Z1378⟩,⟨Z2220,Z5429,Z2220,Z2220⟩,⟨(R Z3235 u64 64),Z6864,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4506 u100 100),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1581,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1581,Z1581⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5540,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3589,Z7017,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,Z7604,(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,Z4792,Z954,Z954⟩,⟨Z1844,Z5222,Z1844,Z1844⟩,⟨Z2672,Z5744,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z332 71),Z4087,Z7832,(R u71 Z332 71)⟩,⟨Z1197,(R (R Z4910 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2059,(R Z5353 u100 100),Z2059,Z2059⟩,⟨(R u57 Z2943 57),Z6675,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z518,(R Z4311 u127 127),Z518,Z518⟩,⟨(R u28 Z1401 28),Z5037,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2239,Z5459,Z2239,Z2239⟩,⟨Z3382,Z6885,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R Z4586 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5124 u20 20) u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2415,Z5584,Z2415,Z2415⟩,⟨Z3632,Z7145,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z7662,Z194⟩,⟨(R u117 Z1056 117),Z4828,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1934,(R Z5251 u100 100),Z1934,Z1934⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z5772,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4138 u20 20) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1233 u84 84),Z4930,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2123 121),Z5375,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),Z6755,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4366 u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1472,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1472,Z1472⟩,⟨Z2255,(R Z5483 u109 109),Z2255,Z2255⟩,⟨Z3449,Z6909,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z794 80),Z4663,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1723,(R (R Z5143 u20 20) u84 84),Z1723,Z1723⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5616 u127 127),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3671,Z7225,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,Z7262,(R u1 Z6 1)⟩,⟨(R u80 Z799 80),Z4702,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u114 Z1755 114),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u110 Z2482 110),(R Z5624 u127 127),(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,Z7701,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z4840 u100 100),Z1076,Z1076⟩,⟨(R Z1949 u46 46),Z5270,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2825,(R Z5791 u109 109),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4147 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z4938,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u46 46),(R Z5382 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3034 57),Z6761,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 Z566 28),Z4383,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5072 u20 20) u84 84) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2260,Z5491,Z2260,Z2260⟩,⟨Z3456,Z6916,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,Z7287,(R u65 Z28 65)⟩,⟨(R u1 Z825 1),(R (R Z4753 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u100 100),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2616,(R (R Z5671 u100 100) u127 127),Z2616,Z2616⟩⟩,⟨⟨Z296,Z3994,Z7778,Z296⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4860 u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1987 7),Z5320,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2878,(R (R Z5822 u109 109) u127 127),Z2878,Z2878⟩⟩,⟨⟨Z459,(R (R (R Z4187 u20 20) u84 84) u127 127),Z459,Z459⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z4959,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2196,(R Z5411 u127 127),Z2196,Z2196⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6849,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z628,Z4450,Z628,Z628⟩,⟨Z1557,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1557,Z1557⟩,⟨Z2291,(R Z5520 u127 127),Z2291,Z2291⟩,⟨Z3545,Z6979,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,Z7518,(R u65 Z65 65)⟩,⟨(R u114 Z908 114),Z4774,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1830,Z5203,Z1830,Z1830⟩,⟨Z2656,(R Z5716 u127 127),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),Z4059,Z7813,(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z4886,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R Z5340 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2923,Z6029,Z2923,Z2923⟩⟩,⟨⟨Z489,Z4274,Z489,Z489⟩,⟨Z1386,Z5007,Z1386,Z1386⟩,⟨Z2225,Z5436,Z2225,Z2225⟩,⟨Z3335,Z6869,Z3335,Z3335⟩⟩,⟨⟨(R u110 (R u80 Z682 80) 110),(R Z4523 u109 109),(R u110 (R u80 Z682 80) 110),(R u110 (R u80 Z682 80) 110)⟩,⟨Z1591,(R (R Z5110 u20 20) u84 84),Z1591,Z1591⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z5550 u127 127),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3596,Z7028,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z156,Z3858,Z7614,Z156⟩,⟨(R Z967 u84 84),Z4803,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1897 u53 53),Z5230,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2691 u20 20),Z5754,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4119 u127 127),Z7844,(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),(R (R Z4916 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2078 u100 100),(R Z5360 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2957 121),Z6724,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z526,Z4327,Z526,Z526⟩,⟨(R u28 Z1413 28),(R Z5050 u127 127),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2244,(R Z5465 u109 109),Z2244,Z2244⟩,⟨Z3390,Z6892,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),Z4595,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,(R Z5596 u100 100),Z2432,Z2432⟩,⟨Z3645,Z7155,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z7266,(R u1 Z14 1)⟩,⟨(R u80 Z803 80),(R Z4730 u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1765,(R (R Z5155 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u80 Z2489 80),Z5636,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z247,Z3884,Z7714,Z247⟩,⟨Z1083,(R Z4846 u100 100),Z1083,Z1083⟩,⟨Z1954,Z5296,Z1954,Z1954⟩,⟨(R Z2848 u53 53),Z5797,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4159 u20 20) u84 84) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z4942,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z5388,Z2164,Z2164⟩,⟨(R u121 Z3058 121),Z6802,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 Z579 80),Z4411,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u62 Z1504 62),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2267,(R Z5502 u127 127),Z2267,Z2267⟩,⟨Z3500,Z6925,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,Z7350,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4757 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1817,Z1817⟩,⟨Z2623,(R (R Z5679 u100 100) u127 127),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z304 7),Z4011,Z7789,(R u7 Z304 7)⟩,⟨Z1129,(R Z4867 u127 127),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z5326 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,(R Z5835 u109 109),Z2885,Z2885⟩⟩,⟨⟨Z472,Z4215,Z472,Z472⟩,⟨Z1341,(R Z4965 u127 127),Z1341,Z1341⟩,⟨Z2207,Z5418,Z2207,Z2207⟩,⟨(R u62 Z3190 62),Z6856,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4467 u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1568,(R (R (R Z5094 u20 20) u84 84) u109 109),Z1568,Z1568⟩,⟨Z2306,(R Z5525 u100 100),Z2306,Z2306⟩,⟨Z3563,Z6988,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,Z7557,(R u65 Z69 65)⟩,⟨Z917,Z4782,Z917,Z917⟩,⟨Z1834,Z5209,Z1834,Z1834⟩,⟨(R Z2660 u113 113),(R Z5725 u109 109),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u71 Z325 71),Z4071,Z7825,(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z4897 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z5344 u109 109),Z2044,Z2044⟩,⟨(R Z2929 u128 128),Z6089,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z493,(R Z4282 u109 109),Z493,Z493⟩,⟨(R Z1390 u92 92),(R Z5021 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2232,(R Z5444 u100 100),Z2232,Z2232⟩,⟨Z3352,Z6877,Z3352,Z3352⟩⟩,⟨⟨(R u110 (R u80 Z693 80) 110),Z4554,(R u110 (R u80 Z693 80) 110),(R u110 (R u80 Z693 80) 110)⟩,⟨(R Z1603 u127 127),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2404,(R Z5564 u109 109),Z2404,Z2404⟩,⟨Z3611,Z7035,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3862,Z7625,(R Z165 u20 20)⟩,⟨Z1044,Z4808,Z1044,Z1044⟩,⟨(R u117 Z1909 117),Z5237,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2697,(R Z5760 u127 127),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4127 u20 20) u84 84),Z7849,(R u71 Z361 71)⟩,⟨Z1223,Z4921,Z1223,Z1223⟩,⟨Z2083,(R Z5365 u109 109),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6731,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z540,(R Z4339 u109 109),Z540,Z540⟩,⟨Z1447,(R (R Z5058 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2248,(R Z5472 u127 127),Z2248,Z2248⟩,⟨Z3428,Z6896,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z749 71),(R Z4619 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5601,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3653,Z7165,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,Z7273,(R u65 Z19 65)⟩,⟨(R u80 Z807 80),Z4741,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1788,(R (R Z5160 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u80 Z2498 80),(R Z5652 u127 127),(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z271,(R Z3927 u100 100),Z7727,Z271⟩,⟨Z1100,Z4850,Z1100,Z1100⟩,⟨(R u110 Z1961 110),(R Z5311 u127 127),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2852 117),Z5808,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4171 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z4947,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R Z5394 u109 109),Z2171,Z2171⟩,⟨Z3071,Z6813,Z3071,Z3071⟩⟩,⟨⟨(R u80 Z590 80),(R Z4422 u100 100),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u62 Z1513 62),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2275,(R Z5509 u100 100),Z2275,Z2275⟩,⟨Z3506,Z6950,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z7378,(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R Z4761 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R (R Z5190 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2637,(R (R Z5685 u100 100) u109 109),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z308 7),Z4022,Z7799,(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z4874,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z5330,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2899 u64 64),Z5845,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z480,Z4254,Z480,Z480⟩,⟨(R u28 Z1349 28),Z4972,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2214,Z5424,Z2214,Z2214⟩,⟨(R Z3232 u64 64),Z6860,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z657,(R Z4486 u100 100),Z657,Z657⟩,⟨Z1578,(R (R Z5100 u20 20) u84 84),Z1578,Z1578⟩,⟨(R Z2319 u46 46),Z5535,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3581,Z7011,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,Z7601,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),Z4788,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1838,Z5215,Z1838,Z1838⟩,⟨(R Z2665 u113 113),(R (R Z5731 u109 109) u127 127),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u71 Z329 71),Z4082,Z7829,(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R Z4907 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2053,Z5350,Z2053,Z2053⟩,⟨(R u57 Z2939 57),Z6513,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z514,Z4306,Z514,Z514⟩,⟨(R u28 Z1397 28),(R Z5029 u109 109),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2236,Z5455,Z2236,Z2236⟩,⟨Z3359,Z6881,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),Z4570,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1607 28),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2408,Z5578,Z2408,Z2408⟩,⟨Z3618,Z7049,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3868,Z7634,(R (R Z190 u84 84) u100 100)⟩,⟨Z1050,Z4821,Z1050,Z1050⟩,⟨Z1927,Z5245,Z1927,Z1927⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z5766 u109 109),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4134 u20 20) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1230 u84 84),(R Z4925 u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5372 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3020 57),Z6743,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z545,Z4359,Z545,Z545⟩,⟨Z1469,(R (R Z5062 u20 20) u84 84),Z1469,Z1469⟩,⟨Z2252,Z5478,Z2252,Z2252⟩,⟨Z3445,Z6900,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4646 u109 109) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1703 65),(R (R Z5139 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z5608,Z2454,Z2454⟩,⟨Z3663,Z7220,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7283,(R u65 Z23 65)⟩,⟨Z811,Z4749,Z811,Z811⟩,⟨Z1802,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1802,Z1802⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z5663 u100 100),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z292,(R (R Z3979 u20 20) u84 84),Z7771,Z292⟩,⟨Z1105,Z4856,Z1105,Z1105⟩,⟨Z1977,(R Z5315 u100 100),Z1977,Z1977⟩,⟨Z2858,(R Z5816 u127 127),Z2858,Z2858⟩⟩,⟨⟨Z440,(R (R Z4182 u20 20) u84 84),Z440,Z440⟩,⟨(R u28 Z1300 28),Z4952,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u110 Z2180 110),Z5401,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6830,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z615,Z4435,Z615,Z615⟩,⟨(R u62 Z1519 62),(R (R Z5086 u20 20) u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2284,(R Z5513 u109 109),Z2284,Z2284⟩,⟨Z3524,Z6974,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,Z7396,(R u1 Z42 1)⟩,⟨Z895,(R (R (R Z4767 u20 20) u84 84) u127 127),Z895,Z895⟩,⟨Z1826,Z5194,Z1826,Z1826⟩,⟨Z2646,(R Z5705 u100 100),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z316 7),(R Z4046 u127 127),Z7804,(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z4880 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z5335,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2904 u64 64),(R Z5852 u127 127),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z485,Z4263,Z485,Z485⟩,⟨Z1379,Z4981,Z1379,Z1379⟩,⟨Z2221,(R Z5431 u100 100),Z2221,Z2221⟩,⟨Z3318,Z6865,Z3318,Z3318⟩⟩,⟨⟨(R Z677 u46 46),(R Z4508 u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1582,(R (R Z5104 u20 20) u84 84),Z1582,Z1582⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5542,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3591,Z7018,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3831,Z7605,(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z4794,Z958,Z958⟩,⟨Z1871,(R Z5223 u100 100),Z1871,Z1871⟩,⟨Z2674,(R Z5746 u127 127),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z333 71),(R Z4091 u109 109),Z7834,(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),(R (R Z4911 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2064,(R Z5354 u100 100),Z2064,Z2064⟩,⟨(R u57 Z2945 57),Z6677,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,Z4315,Z519,Z519⟩,⟨(R u28 Z1404 28),Z5040,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2240,Z5461,Z2240,Z2240⟩,⟨Z3384,Z6887,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4587 u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5125 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2420,(R Z5586 u127 127),Z2420,Z2420⟩,⟨Z3633,Z7147,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,Z7668,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),Z4829,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1936,(R Z5256 u100 100),Z1936,Z1936⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z5773 u127 127),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4139 u20 20) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1234 u84 84),Z4932,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2125 121),Z5377,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),Z6756,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z555,(R Z4367 u127 127),Z555,Z555⟩,⟨Z1484,(R (R Z5066 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2256,(R Z5485 u109 109),Z2256,Z2256⟩,⟨Z3451,Z6911,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z795 80),Z4666,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1735 u50 50),(R (R Z5145 u20 20) u84 84),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5617 u109 109),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3672,Z7226,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7263,(R u1 Z7 1)⟩,⟨(R u80 Z800 80),(R Z4706 u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u114 Z1757 114),(R (R Z5150 u20 20) u84 84),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u110 (R u80 Z2484 80) 110),(R Z5630 u109 109),(R u110 (R u80 Z2484 80) 110),(R u110 (R u80 Z2484 80) 110)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,Z7707,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R Z4841 u100 100) u109 109),Z1077,Z1077⟩,⟨(R Z1950 u46 46),Z5275,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2830,(R Z5793 u109 109),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4150 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z4939,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2159 u46 46),Z5383,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3046 121),Z6774,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z573 80),Z4386,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5073 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2261,Z5492,Z2261,Z2261⟩,⟨Z3458,Z6919,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,Z7288,(R u65 Z29 65)⟩,⟨(R u1 Z827 1),(R (R Z4754 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1814 u100 100),(R (R Z5173 u20 20) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2619,(R (R Z5672 u100 100) u109 109),Z2619,Z2619⟩⟩,⟨⟨Z297,(R Z4002 u100 100),Z7779,Z297⟩,⟨(R (R Z1126 u94 94) u118 118),Z4861,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),Z5322,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2879,(R Z5829 u109 109),Z2879,Z2879⟩⟩,⟨⟨Z467,Z4195,Z467,Z467⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z4961,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2198,Z5415,Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6851,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z631,Z4459,Z631,Z631⟩,⟨Z1560,(R (R Z5091 u20 20) u84 84),Z1560,Z1560⟩,⟨(R Z2292 u100 100),(R Z5521 u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3546,Z6981,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,Z7535,(R u65 Z66 65)⟩,⟨(R u114 Z909 114),Z4775,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1831,Z5205,Z1831,Z1831⟩,⟨Z2657,(R Z5717 u109 109),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),Z4063,Z7814,(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z4887,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z5341,Z2030,Z2030⟩,⟨(R (R Z2925 u118 118) u128 128),Z6031,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z490,Z4275,Z490,Z490⟩,⟨Z1387,Z5010,Z1387,Z1387⟩,⟨Z2226,Z5438,Z2226,Z2226⟩,⟨Z3337,Z6874,Z3337,Z3337⟩⟩,⟨⟨(R u110 Z687 110),Z4527,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1600,(R (R Z5112 u20 20) u84 84),Z1600,Z1600⟩,⟨(R u110 (R Z2396 u109 109) 110),Z5554,(R u110 (R Z2396 u109 109) 110),(R u110 (R Z2396 u109 109) 110)⟩,⟨Z3606,Z7029,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,Z7615,(R Z162 u20 20)⟩,⟨(R Z968 u84 84),Z4804,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1898,Z5233,Z1898,Z1898⟩,⟨(R (R Z2692 u20 20) u50 50),Z5756,(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4122 u20 20) u84 84),Z7845,(R u7 Z340 7)⟩,⟨Z1210,(R (R Z4918 u20 20) u84 84),Z1210,Z1210⟩,⟨(R Z2079 u100 100),(R Z5361 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z529,Z4330,Z529,Z529⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5054,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2245,Z5468,Z2245,Z2245⟩,⟨Z3422,Z6893,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),Z4602,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5130 u20 20) u84 84) u100 100) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,(R (R Z5597 u100 100) u127 127),Z2434,Z2434⟩,⟨Z3647,Z7158,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7267,(R u1 Z15 1)⟩,⟨(R u80 Z804 80),(R (R Z4733 u20 20) u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1773,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1773,Z1773⟩,⟨(R u110 Z2491 110),Z5645,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨Z267,Z3885,Z7723,Z267⟩,⟨Z1088,(R Z4847 u100 100),Z1088,Z1088⟩,⟨(R u110 Z1955 110),Z5304,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2849 u53 53),Z5799,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z4943,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,(R Z5389 u127 127),Z2166,Z2166⟩,⟨(R u121 Z3059 121),Z6809,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z581,Z4414,Z581,Z581⟩,⟨(R u62 Z1507 62),(R (R Z5077 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2271,Z5506,Z2271,Z2271⟩,⟨Z3501,Z6926,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,Z7364,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z4758 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R (R Z5184 u20 20) u84 84),Z1819,Z1819⟩,⟨Z2625,(R (R Z5680 u100 100) u109 109),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z305 7),Z4014,Z7791,(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z4868 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5327,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,(R (R Z5836 u109 109) u127 127),Z2888,Z2888⟩⟩,⟨⟨Z476,(R Z4223 u109 109),Z476,Z476⟩,⟨(R u28 Z1343 28),Z4966,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2210,(R Z5419 u100 100),Z2210,Z2210⟩,⟨(R u62 Z3192 62),Z6857,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4474 u100 100),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1569,(R (R Z5095 u20 20) u84 84),Z1569,Z1569⟩,⟨Z2310,(R Z5529 u100 100),Z2310,Z2310⟩,⟨Z3566,Z7002,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7561,(R u65 Z70 65)⟩,⟨Z935,(R Z4783 u127 127),Z935,Z935⟩,⟨Z1835,Z5211,Z1835,Z1835⟩,⟨(R Z2661 u113 113),(R Z5727 u109 109),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4074 u100 100),Z7826,(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R (R Z4904 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,Z5345,Z2047,Z2047⟩,⟨(R (R Z2930 u118 118) u128 128),Z6151,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z499,(R Z4283 u109 109),Z499,Z499⟩,⟨(R Z1391 u92 92),Z5022,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2233,(R Z5447 u100 100),Z2233,Z2233⟩,⟨Z3353,Z6878,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4555,Z705,Z705⟩,⟨(R Z1604 u127 127),(R (R Z5116 u20 20) u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2405,(R (R Z5565 u109 109) u127 127),Z2405,Z2405⟩,⟨Z3613,Z7040,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3863,Z7627,(R Z166 u20 20)⟩,⟨(R Z1046 u53 53),Z4810,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1919 u109 109),Z5240,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u114 Z2703 114),(R Z5761 u109 109),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4128 u20 20) u84 84),Z7850,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1224,Z4922,Z1224,Z1224⟩,⟨(R u57 Z2086 57),Z5368,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6739,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z541,Z4342,Z541,Z541⟩,⟨Z1450,(R (R Z5059 u20 20) u84 84),Z1450,Z1450⟩,⟨Z2249,(R Z5473 u109 109),Z2249,Z2249⟩,⟨Z3430,Z6897,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z751 71),(R Z4623 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5605,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3654,Z7167,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7274,(R u65 Z20 65)⟩,⟨(R u80 Z808 80),Z4742,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1789,(R (R Z5162 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u114 Z2602 114),(R Z5653 u100 100),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z287,Z3974,Z7728,Z287⟩,⟨Z1101,(R Z4851 u109 109),Z1101,Z1101⟩,⟨(R u110 Z1965 110),(R Z5312 u127 127),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2854 117),(R Z5810 u127 127),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4172 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z4949,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2173 110),(R Z5395 u109 109),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u28 Z3091 28),Z6814,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z596 u92 92),Z4427,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1515 62),(R (R Z5081 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2278,Z5510,Z2278,Z2278⟩,⟨Z3517,Z6955,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7389,(R u1 Z37 1)⟩,⟨(R Z859 u113 113),(R (R Z4763 u20 20) u84 84),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1823,(R (R (R Z5191 u20 20) u84 84) u127 127),Z1823,Z1823⟩,⟨Z2638,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z309 7),Z4023,Z7800,(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z4875 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z5331,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2900 u64 64),(R Z5846 u127 127),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z481,Z4255,Z481,Z481⟩,⟨(R u28 Z1350 28),Z4974,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2217,Z5426,Z2217,Z2217⟩,⟨(R Z3233 u64 64),Z6861,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z673 u16 16),(R Z4487 u100 100),(R Z673 u16 16),(R Z673 u16 16)⟩,⟨Z1579,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1579,Z1579⟩,⟨(R Z2320 u46 46),Z5537,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3583,Z7012,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,Z7602,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),Z4789,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1839,Z5217,Z1839,Z1839⟩,⟨Z2666,Z5733,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z330 71),Z4083,Z7830,(R u71 Z330 71)⟩,⟨Z1177,(R (R Z4908 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2054,(R Z5351 u127 127),Z2054,Z2054⟩,⟨(R u57 Z2940 57),Z6515,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z515,Z4308,Z515,Z515⟩,⟨(R u28 Z1398 28),(R Z5031 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2237,(R Z5456 u109 109),Z2237,Z2237⟩,⟨Z3372,Z6882,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),Z4582,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1611 28),(R (R Z5120 u20 20) u84 84),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2411,Z5579,Z2411,Z2411⟩,⟨Z3619,Z7050,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3873,Z7639,(R (R Z191 u84 84) u100 100)⟩,⟨(R u117 Z1053 117),(R Z4826 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,(R Z5246 u127 127),Z1928,Z1928⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z5767 u109 109) u127 127),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4135 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),Z4927,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2117 121),Z5373,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),Z6744,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z546,Z4360,Z546,Z546⟩,⟨Z1470,(R (R Z5063 u20 20) u84 84),Z1470,Z1470⟩,⟨Z2253,Z5479,Z2253,Z2253⟩,⟨Z3446,Z6905,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z790 80),(R (R Z4647 u109 109) u127 127),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R Z1706 u113 113),(R (R (R Z5140 u20 20) u84 84) u109 109),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2459,Z5610,Z2459,Z2459⟩,⟨Z3665,Z7223,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,Z7284,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4750 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1803,Z1803⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z5665 u100 100),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z293,Z3983,Z7772,Z293⟩,⟨Z1108,Z4857,Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5316,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2863 117),(R Z5818 u109 109),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z452,(R (R Z4183 u20 20) u84 84),Z452,Z452⟩,⟨(R u28 Z1302 28),Z4953,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2186 u122 122),(R Z5402 u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6834,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z620,(R Z4439 u109 109),Z620,Z620⟩,⟨(R u62 Z1520 62),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2287,Z5514,Z2287,Z2287⟩,⟨Z3527,Z6975,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z7503,(R u65 Z62 65)⟩,⟨(R u114 Z897 114),Z4768,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1827,Z5195,Z1827,Z1827⟩,⟨Z2647,(R (R Z5707 u100 100) u127 127),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4050 u20 20) u84 84),Z7808,(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z4881 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z5337,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2910,(R Z5867 u127 127),Z2910,Z2910⟩⟩,⟨⟨Z486,(R Z4266 u100 100),Z486,Z486⟩,⟨Z1381,Z4989,Z1381,Z1381⟩,⟨Z2222,Z5432,Z2222,Z2222⟩,⟨Z3322,Z6866,Z3322,Z3322⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4510 u100 100) u127 127),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1584,(R (R Z5106 u20 20) u84 84),Z1584,Z1584⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z5543 u109 109),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3593,Z7019,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,Z7607,(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,Z4797,Z961,Z961⟩,⟨Z1893,Z5225,Z1893,Z1893⟩,⟨Z2683,Z5750,Z2683,Z2683⟩⟩,⟨⟨Z334,Z4102,Z7835,Z334⟩,⟨(R Z1204 u20 20),(R (R Z4912 u20 20) u84 84),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2072,(R (R Z5355 u100 100) u109 109),Z2072,Z2072⟩,⟨(R u57 Z2947 57),Z6683,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z522,Z4318,Z522,Z522⟩,⟨(R u28 Z1406 28),(R Z5041 u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2241,Z5462,Z2241,Z2241⟩,⟨Z3385,Z6888,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4590 u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5126 u20 20) u84 84) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2425,(R Z5588 u100 100),Z2425,Z2425⟩,⟨Z3635,Z7148,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,Z7682,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1064 117),Z4836,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,Z5259,Z1937,Z1937⟩,⟨(R u62 Z2786 62),Z5781,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4140 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z4935,Z1235,Z1235⟩,⟨(R Z2131 u109 109),Z5379,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3031 57),Z6757,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4371,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1487,(R (R Z5068 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2257,(R Z5486 u109 109),Z2257,Z2257⟩,⟨Z3452,Z6912,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z796 80),Z4667,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1736 u50 50),(R (R Z5146 u20 20) u84 84),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5618,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3675,Z7257,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39352 ok39352)
