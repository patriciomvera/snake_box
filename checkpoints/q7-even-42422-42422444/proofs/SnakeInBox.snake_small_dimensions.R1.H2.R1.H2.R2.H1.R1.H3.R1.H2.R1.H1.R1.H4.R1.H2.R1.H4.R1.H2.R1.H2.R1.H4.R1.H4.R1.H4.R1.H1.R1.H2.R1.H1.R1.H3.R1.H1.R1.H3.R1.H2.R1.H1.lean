import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s39559 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 8043618178033072422952) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 116561924366468) (lf 116561923440716) (lf 116561924366468) (lf 116561924366468)) (node (lf 123710025179297) (lf 7231817312605183361044) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695889) (lf 3440993) (lf 1695889) (lf 1695889)) (node (lf 1035923583082487970) (lf 8412670155297269645356) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 112713499443340) (lf 9150593986731289870426) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584161895) (lf 7305793441184017317910) (lf 7584161895) (lf 7584161895))) (node (node (lf 7822122132367603810436) (lf 94568200896536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 8855446060660679245876) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 5460866824533992112136) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192058031) (lf 8191291205416773091360) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404368998033204142098) (lf 7527082315773431414812) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 135801968320663) (lf 125356808634426) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026649) (lf 8781695088973470040072) (lf 136903762026649) (lf 136903762026649)) (node (lf 16712130793) (lf 8560226103384309628990) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 8412670153098246389800) (lf 2886000675) (lf 2886000675)) (node (lf 4765294601) (lf 8855473095452583051340) (lf 4765294601) (lf 4765294601)) (node (lf 15504007331) (lf 8781415872393642328084) (lf 15504007331) (lf 15504007331))) (node (node (lf 9731940489) (lf 3162479) (lf 9731940489) (lf 9731940489)) (node (lf 11879653543) (lf 8855464070661142249516) (lf 11879653543) (lf 11879653543)) (node (lf 16040730831) (lf 126458870415456) (lf 16040730831) (lf 16040730831)) (node (lf 136905372803303) (lf 7231844337501482516506) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 100615985504407) (lf 117657945423896) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695639569) (lf 116560447045686) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441748119) (lf 7231817306008113594376) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312604388730732592) (lf 7674728331454972461094) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 981886983952621714) (lf 116558702215196) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120508441) (lf 119860995244116) (lf 8120508441) (lf 8120508441)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371)) (node (lf 2040033) (lf 8560262135479863541828) (lf 2040033) (lf 2040033)))) (node (node (node (lf 92919001391241) (lf 3260743) (lf 92919001391241) (lf 92919001391241)) (node (lf 12148121769) (lf 131952670539816) (lf 12148121769) (lf 12148121769)) (node (lf 7047159817) (lf 8486511196778003169364) (lf 7047159817) (lf 7047159817)) (node (lf 57731273252903) (lf 8781587009179482718228) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 102816082665643) (lf 7822257255745224917044) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085573325) (lf 9150666050922397696102) (lf 123709085573325) (lf 123709085573325)) (node (lf 109412288176133265261412394) (lf 8191327230915257237530) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 48930482233367) (lf 8412670144302153367576) (lf 48930482233367) (lf 48930482233367)) (node (lf 1080961229026295952) (lf 8265105215404137693238) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061571222) (lf 8560036922513145774088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811091) (lf 7674638261661448142890) (lf 811091) (lf 811091))) (node (node (lf 87971467575444) (lf 8412670146501176623132) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094124085) (lf 123159932829786) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 8560009903114404757516) (lf 6241755165) (lf 6241755165)) (node (lf 3260685) (lf 8781587038866296668234) (lf 3260685) (lf 3260685)))) (node (node (node (lf 95118293049477) (lf 3424597) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368103) (lf 117659287601196) (lf 1368103) (lf 1368103)) (node (lf 128657491853515) (lf 8265123247394833252438) (lf 128657491853515) (lf 128657491853515)) (node (lf 135805726941383) (lf 6494019608349008805910) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 99516071190675) (lf 85772107743256) (lf 99516071190675) (lf 99516071190675)) (node (lf 59926672416811) (lf 8855355988668131672116) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430150867) (lf 972865488697360416) (lf 14430150867) (lf 14430150867)) (node (lf 7584194605) (lf 7305766425083811184672) (lf 7584194605) (lf 7584194605))) (node (node (lf 119307817394327) (lf 9150611964845915668504) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 117660227125306) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 8191237149027105013768) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 7674737344151785357360) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829783) (lf 128653330300956) (lf 10805829783) (lf 10805829783)) (node (lf 105015844126878) (lf 1867876) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008928926708973774) (lf 7969930265536739541004) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3195163)))) (node (node (node (node (lf 548883) (lf 3244331) (lf 548883) (lf 548883)) (node (lf 123705863954589) (lf 117659019165736) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 8855419052257054507084) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 8559982885914686996500) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 113261375897744) (lf 3391845) (lf 113261375897744) (lf 113261375897744)) (node (lf 1384489) (lf 8412679162496524402732) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 9150621008329054142554) (lf 5436465223) (lf 5436465223)) (node (lf 7584161893) (lf 8781532967083465801750) (lf 7584161893) (lf 7584161893))) (node (node (lf 7822230220957885309060) (lf 8633886957998994522136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 8634103146174271488052) (lf 16040468655) (lf 16040468655)) (node (lf 117112082825364) (lf 5534689829625983565832) (lf 117112082825364) (lf 117112082825364)) (node (lf 1080995317913796782) (lf 8560262115688654241824) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 120407194837147) (lf 8412526031313100505116) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107986125593821334) (lf 131953878499386) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9150593986187843240088) (lf 6124985642184786214924) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136905708339416) (lf 8781695118660283990078) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 10000375941) (lf 10000375941)) (node (lf 1859747) (lf 117659019165736) (lf 1859747) (lf 1859747)) (node (lf 7047159879) (lf 9150639015030982262860) (lf 7047159879) (lf 7047159879)) (node (lf 107598678076773038304280644) (lf 7674638249566820237332) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10805715081) (lf 3342703) (lf 10805715081) (lf 10805715081)) (node (lf 128104984289447) (lf 126455380754476) (lf 128104984289447) (lf 128104984289447)) (node (lf 14966972615) (lf 131956428636256) (lf 14966972615) (lf 14966972615)) (node (lf 132506789388457) (lf 7969741122048971030554) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 118209782145171) (lf 126454038577176) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124826914795094032) (lf 125356540198966) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415303) (lf 7231844327605877866504) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194321) (lf 8191246172719034187814) (lf 16175194321) (lf 16175194321))) (node (node (lf 15944730714125) (lf 125354795368476) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 128657088397396) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 7674521151578461880332) (lf 122060489179290) (lf 122060489179290)) (node (lf 3252619) (lf 8781560015069509140550) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92369178402948) (lf 3457353) (lf 92369178402948) (lf 92369178402948)) (node (lf 15369412777) (lf 8855247897879028072492) (lf 15369412777) (lf 15369412777)) (node (lf 58829979623499) (lf 8634103163766457532500) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118569510) (lf 7231844335302459260950) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178579089) (lf 131957099724906) (lf 132505178579089) (lf 132505178579089)) (node (lf 131407411765419) (lf 7969741125347505913888) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 18143619751945) (lf 9150539907251877609496) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 119858981978166) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 7305703361494888349704) (lf 1777753) (lf 1777753)) (node (lf 2023651) (lf 7969885246033140170794) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 9150539909450900865052) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 136354072559706) (lf 4094074909) (lf 4094074909)) (node (lf 52232909938719) (lf 7010555458514021908492) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244303) (lf 8560262142076933308496) (lf 3244303) (lf 3244303)))) (node (node (node (lf 774704907479523460) (lf 3359063) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 10847144907794660253730) (lf 126455380754476) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 44535388921869) (lf 8855446079352376918102) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394310) (lf 7010555464011580047382) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136283283) (lf 8412417942723020161048) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686285) (lf 8412670159695316156468) (lf 11879686285) (lf 11879686285)) (node (lf 14430134419) (lf 1071944680097038368) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 7305793446681575456800) (lf 1957999) (lf 1957999))) (node (node (lf 119307280490633) (lf 126454038577176) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170901) (lf 131953878499386) (lf 12148170901) (lf 12148170901)) (node (lf 66526426865689) (lf 8191246156226359771144) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798647) (lf 7969930285327948841008) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 94569274638376) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1884262) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 8560262104693537964044) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391773)))) (node (node (node (node (lf 1335443) (lf 3522861) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 128654135607336) (lf 123705863905425) (lf 123705863905425)) (node (lf 127008023109831) (lf 8486511192379956658252) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859683) (lf 7969714097152671875092) (lf 1859683) (lf 1859683))) (node (node (lf 3288473613) (lf 3539301) (lf 3288473613) (lf 3288473613)) (node (lf 2751782921) (lf 117659287601196) (lf 2751782921) (lf 2751782921)) (node (lf 6375989323) (lf 9150666044325327929434) (lf 6375989323) (lf 6375989323)) (node (lf 7047258153) (lf 8781541974282720559126) (lf 7047258153) (lf 7047258153))) (node (node (lf 10256632915856673923090) (lf 100065759117336) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 5903633718300100444168) (lf 52232775720983) (lf 52232775720983)) (node (lf 1076488969238724782) (lf 7305676356389798494246) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 102815008776339) (lf 7527091322972686172188) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691421721) (lf 119860458373196) (lf 3691421721) (lf 3691421721)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 8781541999571487998020) (lf 1007725) (lf 1007725)))) (node (node (node (lf 13221666949) (lf 3162431) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 8855446054063609479208) (lf 12013887651) (lf 12013887651)) (node (lf 7047094341) (lf 136353133035596) (lf 7047094341) (lf 7047094341)) (node (lf 13134604257418583777348) (lf 7305793440084505690132) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 14027071633) (lf 3457393) (lf 14027071633) (lf 14027071633)) (node (lf 15637749897) (lf 9150666019036560490540) (lf 15637749897) (lf 15637749897)) (node (lf 1712209) (lf 8855491123045232099428) (lf 1712209) (lf 1712209)) (node (lf 1080992019110461608) (lf 7674728324857902694426) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 963870386017198226) (lf 1245208) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 97318390276241) (lf 136351656640566) (lf 97318390276241) (lf 97318390276241)) (node (lf 122609976631447) (lf 8191075019440519381000) (lf 122609976631447) (lf 122609976631447)) (node (lf 132506789224625) (lf 8781587019075087368230) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85837127663781805736280084) (lf 136349911810076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911276699) (lf 119861129461846) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 7231817308207136849932) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 8781587036667273412678) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9887652997286160605188) (lf 3342667) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 15369347205) (lf 8043600165833586163756) (lf 15369347205) (lf 15369347205)) (node (lf 12175328519692063694914) (lf 8855473099850629562452) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 135805726957799) (lf 8191075027137100775446) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837765199746654370) (lf 126455917625396) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1080978823360118928) (lf 666609718516678668) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 130857655943338) (lf 7010555469509138186272) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 2214797321) (lf 117657945423896) (lf 2214797321) (lf 2214797321)) (node (lf 12148170915) (lf 123157516910646) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603545) (lf 7231979435594699227144) (lf 48934106603545) (lf 48934106603545)) (node (lf 1859763) (lf 8560262121186212380714) (lf 1859763) (lf 1859763))) (node (node (lf 6375612447) (lf 9150566931048665137180) (lf 6375612447) (lf 6375612447)) (node (lf 1432179320012783646) (lf 128657893703776) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 12913148743045081579550) (lf 8560081960708442816524) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227925) (lf 8560289168072744091736) (lf 3227925) (lf 3227925)))) (node (node (node (lf 253969) (lf 3391835) (lf 253969) (lf 253969)) (node (lf 127004935774371) (lf 1409068) (lf 127004935774371) (lf 127004935774371)) (node (lf 100344827939107644646129676) (lf 125358687682646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266164902) (lf 7969786155846221561878) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190661) (lf 85772107743256) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288719399) (lf 9150539922645040398388) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632900) (lf 936856482887630916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110620845065368920025317422) (lf 8560172043696106668064) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 972865490711134356) (lf 136349643374616) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4228309015) (lf 112162668904506) (lf 4228309015) (lf 4228309015)) (node (lf 123709622509781) (lf 8560199052099731406856) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130743) (lf 8781623053369664536624) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966841503) (lf 7527082322370501181480) (lf 14966841503) (lf 14966841503)) (node (lf 6778626117) (lf 136355548954736) (lf 6778626117) (lf 6778626117)) (node (lf 53332690018337) (lf 5903633724897170210836) (lf 53332690018337) (lf 53332690018337)) (lf 3211553)))) (node (node (node (node (lf 1409359877) (lf 3260721) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837821505680) (lf 7822338313941447966760) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 126458200178887) (lf 8486529206778466173004) (lf 126458200178887) (lf 126458200178887)) (node (lf 15504023779) (lf 8560036929110215540756) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957257) (lf 3441003) (lf 5435957257) (lf 5435957257)) (node (lf 7046832169) (lf 8855446056262632734764) (lf 7046832169) (lf 7046832169)) (node (lf 7449862223) (lf 8855464099248444571744) (lf 7449862223) (lf 7449862223)) (node (lf 8121032745) (lf 8781587010278994346006) (lf 8121032745) (lf 8121032745))) (node (node (lf 10256777044239291965458) (lf 100065759117336) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1450033) (lf 136351522422836) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 7969669054559328321544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856716849) (lf 7969849215037097885734) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 837756402579759250) (lf 7822257242551085383708) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120623129) (lf 131955086458956) (lf 8120623129) (lf 8120623129)) (node (lf 104576584825608357357961242) (lf 7969660049559096819724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 892989) (lf 8191291225207982391364) (lf 892989) (lf 892989)))) (node (node (node (lf 2751668233) (lf 3350935) (lf 2751668233) (lf 2751668233)) (node (lf 15369314467) (lf 125355600674856) (lf 15369314467) (lf 15369314467)) (node (lf 7046995977) (lf 9150548947436481200212) (lf 7046995977) (lf 7046995977)) (node (lf 127558718603460) (lf 7969885233938512265236) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (node (lf 58827831877675) (lf 7527091336166825705524) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965261) (lf 131956697071716) (lf 7583965261) (lf 7583965261)) (node (lf 1925227) (lf 8560181047596826542106) (lf 1925227) (lf 1925227))) (node (node (lf 18143619768341) (lf 112160387203096) (lf 18143619768341) (lf 18143619768341)) (node (lf 797232803100295312) (lf 112162400469046) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804653068439) (lf 7231871349203642138632) (lf 135804653068439) (lf 135804653068439)) (node (lf 974947) (lf 8781695105466144456742) (lf 974947) (lf 974947))) (node (node (lf 88521223397517) (lf 8855355975473992138780) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454618) (lf 128657222615126) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510321741) (lf 7231844329804901122060) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 8560289158177139441734) (lf 3293449) (lf 3293449)))) (node (node (node (lf 112709673787525) (lf 3490125) (lf 112709673787525) (lf 112709673787525)) (node (lf 1026915284316078212) (lf 100067101294636) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 129207314800843) (lf 128657088397396) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608413863) (lf 7305658333195195957270) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944579064422562) (lf 1474612) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1728595) (lf 720657312494387220) (lf 1728595) (lf 1728595)) (node (lf 7315742797) (lf 7969786161343779700768) (lf 7315742797) (lf 7315742797))) (node (node (lf 88520954929301) (lf 9150593950447406153752) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388627) (lf 131953610063926) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 7305793433487435923464) (lf 8120901719) (lf 8120901719)) (node (lf 958565) (lf 7969849220534656024624) (lf 958565) (lf 958565))) (node (node (lf 4228112407) (lf 9150593952646429409308) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309471) (lf 126459138850916) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025162959) (lf 8781532961585907662860) (lf 123710025162959) (lf 123710025162959)) (lf 3277079))) (node (node (node (lf 647215) (lf 3318163) (lf 647215) (lf 647215)) (node (lf 127005338427555) (lf 8633995055385167888428) (lf 127005338427555) (lf 127005338427555)) (node (lf 112713566560397) (lf 128657222615126) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755045) (lf 7674701301061115166742) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117108525670533) (lf 6715389545532692463640) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243499) (lf 117659824472116) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400518164) (lf 1044949471014486096) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192090855) (lf 8191246169420499304480) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269787) (lf 92369446043676) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 9150566947541339553850) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509721) (lf 8191327221019652587528) (lf 123709622509721) (lf 123709622509721)) (node (lf 1117028512710705334) (lf 7969876249829001691198) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 53328528777241) (lf 7527091329569755938856) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 8265096220299510841420) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517664) (lf 7674521155976508391444) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162407))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 286725) (lf 286725)) (node (lf 10625756950164884619280) (lf 8633913988392851816488) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125358017388676) (lf 8855401037858544992332) (lf 125358017388676) (lf 125358017388676)) (node (lf 15101321425) (lf 7305604288900155785236) (lf 15101321425) (lf 15101321425))) (node (node (lf 1433759) (lf 3490145) (lf 1433759) (lf 1433759)) (node (lf 1035927981128999074) (lf 8486457131592242069548) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114362968211596) (lf 123159932829786) (lf 114362968211596) (lf 114362968211596)) (node (lf 8121032807) (lf 7453367393773962166294) (lf 8121032807) (lf 8121032807))) (node (node (lf 7822230220957885309074) (lf 8043591147639215128600) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702699) (lf 9150593965840568942644) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708356) (lf 5682227753418909384712) (lf 118761551708356) (lf 118761551708356)) (node (lf 131407411994831) (lf 8560226086891635212320) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10404369013426501148690) (lf 7822230220953321111580) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 855784546461073558) (lf 8855491099955487916090) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930329) (lf 5534689831825006821388) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130777) (lf 8781587032269226901566) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 8855392010868080934952) (lf 1368227) (lf 1368227)) (node (lf 5973352519) (lf 9150621000632472748108) (lf 5973352519) (lf 5973352519)) (node (lf 15772442787) (lf 7010555462912068419604) (lf 15772442787) (lf 15772442787))) (node (node (lf 10805715085) (lf 3260783) (lf 10805715085) (lf 10805715085)) (node (lf 11342766217) (lf 9150611975841031946284) (lf 11342766217) (lf 11342766217)) (node (lf 13893198023) (lf 9150639026026098540640) (lf 13893198023) (lf 13893198023)) (node (lf 132506789404841) (lf 7305631313796454940698) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 118208171548823) (lf 119856968712216) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215841098488869093392) (lf 117659958689846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 7674539163777948139528) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194345) (lf 7969876236634862157862) (lf 16175194345) (lf 16175194345))) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 1405152774043533336) (lf 123159530176596) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 120410684874907) (lf 7231799293808627335180) (lf 120410684874907) (lf 120410684874907)) (node (lf 1974497) (lf 8781623064364780814404) (lf 1974497) (lf 1974497)))) (node (node (node (lf 756688309946753156) (lf 3293511) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11611218053) (lf 98967589650476) (lf 11611218053) (lf 11611218053)) (node (lf 12101532535098593296452) (lf 8855446078252865290324) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 61029808136231) (lf 8191327227616722354196) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 129204361732267) (lf 8633913994989921583156) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178595533) (lf 131956831289446) (lf 132505178595533) (lf 132505178595533)) (node (lf 109412288167125515646877738) (lf 8560262112390119358490) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1677910025) (lf 8486457120597125791768) (lf 1677910025) (lf 1677910025)) (node (lf 1080961228892078224) (lf 8855401025763917086774) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076770979996205891734) (lf 8781397851398063046664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811059) (lf 7969786166841337839658) (lf 811059) (lf 811059))) (node (node (lf 87971467575436) (lf 8486457122796149047324) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094124077) (lf 125358956118106) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 7969741114352389636108) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 8560262138778398425162) (lf 3293453) (lf 3293453)))) (node (node (node (lf 112710479093893) (lf 3473749) (lf 112710479093893) (lf 112710479093893)) (node (lf 56628003282983) (lf 119858310889516) (lf 56628003282983) (lf 56628003282983)) (node (lf 128657491869899) (lf 119861129461846) (lf 128657491869899) (lf 128657491869899)) (node (lf 135805726941351) (lf 7305676347593705472022) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117108257235091) (lf 7822122132363240767512) (lf 117108257235091) (lf 117108257235091)) (node (lf 11068532865973856059404) (lf 112162266251316) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14698586323) (lf 999887086058979360) (lf 14698586323) (lf 14698586323)) (node (lf 7315693645) (lf 7674701306558673305632) (lf 7315693645) (lf 7315693645))) (node (node (lf 119307280507017) (lf 125354526933016) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557187605) (lf 123157785346106) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332377) (lf 8560172030501967134728) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147479) (lf 7969885249331675054128) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819112095) (lf 136349911810076) (lf 12819112095) (lf 12819112095)) (node (lf 105015575691422) (lf 128658296356966) (lf 105015575691422) (lf 105015575691422)) (node (lf 8265145767599913156766) (lf 8560226075896518934540) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3260715) (lf 548899) (lf 548899)) (node (lf 88521223381137) (lf 123156577386536) (lf 88521223381137) (lf 88521223381137)) (node (lf 5839118407) (lf 9150566957436944203852) (lf 5839118407) (lf 5839118407)) (node (lf 15101272225) (lf 7231844334202947633172) (lf 15101272225) (lf 15101272225))) (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (node (lf 3288670247) (lf 8634040091381441675308) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 126458467762266) (lf 6376005711) (lf 6376005711)) (node (lf 62129454227497) (lf 7674737329858134196246) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1237015) (lf 8855247886883911794712) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 8855464075059188760628) (lf 11745452199) (lf 11745452199)) (node (lf 118761551593620) (lf 5682263782215928414216) (lf 118761551593620) (lf 118761551593620)) (node (lf 8855513644349823500462) (lf 8781623044573571514400) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 102814874558611) (lf 9150395794262824747036) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220062870) (lf 136351925076026) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117012018962530456) (lf 6272559594774731063308) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1007723) (lf 7674737355146901635140) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1155205) (lf 3309881) (lf 1155205) (lf 1155205)) (node (lf 11476983971) (lf 8486484150990983086120) (lf 11476983971) (lf 11476983971)) (node (lf 5973270537) (lf 128656551526476) (lf 5973270537) (lf 5973270537)) (node (lf 13134604257418583777378) (lf 7969786154746709934100) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 11879456905) (lf 3375473) (lf 11879456905) (lf 11879456905)) (node (lf 128104447402121) (lf 8855491092258906521644) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714439) (lf 136354475212896) (lf 16040714439) (lf 16040714439)) (node (lf 136904835899561) (lf 8560036932408750424090) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 118209782210711) (lf 128653061865496) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526761) (lf 126456051843126) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441649815) (lf 7305631303900850290696) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194289) (lf 8560181054193896308774) (lf 16175194289) (lf 16175194289))) (node (node (lf 18143888187405) (lf 126454307012636) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665770) (lf 131955623329876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 120410617757850) (lf 7969669056758351577100) (lf 120410617757850) (lf 120410617757850)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92369178460297) (lf 3490121) (lf 92369178460297) (lf 92369178460297)) (node (lf 15369314437) (lf 98967589650476) (lf 15369314437) (lf 15369314437)) (node (lf 12175256455500821782594) (lf 8855464092651374805076) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 131407277777123) (lf 7305631311597431685142) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (node (lf 132506252353681) (lf 136355146301546) (lf 132506252353681) (lf 132506252353681)) (node (lf 129207851638955) (lf 8560036935707285307424) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214797333) (lf 116558433779736) (lf 2214797333) (lf 2214797333)) (node (lf 3959873587) (lf 8412724203990356328502) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 7674638242969750470664) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023635) (lf 8781541985277836836906) (lf 2023635) (lf 2023635))) (node (node (lf 2214846491) (lf 116558702215196) (lf 2214846491) (lf 2214846491)) (node (lf 4094009373) (lf 1785946) (lf 4094009373) (lf 4094009373)) (node (lf 105784551419033653416149022) (lf 7305703363693911605260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260687) (lf 8781623070961850581072) (lf 3260687) (lf 3260687)))) (node (node (node (lf 918820095555379332) (lf 3408215) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10847144912193109426215) (lf 128654404042796) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 42336231399437) (lf 9150593984532266614870) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394278) (lf 7231916392896497319958) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 86321931657349) (lf 8486204919017992585240) (lf 86321931657349) (lf 86321931657349)) (node (lf 96768634470540) (lf 8486457135990288580660) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569875) (lf 891806192560029738) (lf 14698569875) (lf 14698569875)) (node (lf 62129856929895) (lf 7674728328156437577760) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 119307817394313) (lf 8855491081263790243864) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148162708) (lf 136351925076026) (lf 12148162708) (lf 12148162708)) (node (lf 8120967257) (lf 8560181037701221892104) (lf 8120967257) (lf 8120967257)) (node (lf 7986667575) (lf 8560226095687728234544) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579355) (lf 8855211866882985787432) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 131957099724906) (lf 5033746499) (lf 5033746499)) (node (lf 1004422578034032798) (lf 8781623033578455236620) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490077)))) (node (node (node (node (lf 10872832132) (lf 3178801) (lf 10872832132) (lf 10872832132)) (node (lf 725166411895472272) (lf 131952670539816) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14362984647) (lf 8634085144969901506636) (lf 14362984647) (lf 14362984647)) (node (lf 6913040483) (lf 8560009907512451268628) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957261) (lf 3359079) (lf 5435957261) (lf 5435957261)) (node (lf 7046766631) (lf 119858310889516) (lf 7046766631) (lf 7046766631)) (node (lf 7449731147) (lf 131956025983066) (lf 7449731147) (lf 7449731147)) (node (lf 8121098345) (lf 7674755344256643710998) (lf 8121098345) (lf 8121098345))) (node (node (lf 10256777031044749778962) (lf 7527091320773662916632) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040452263) (lf 8855491096656953032756) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 7231799291609604079624) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974385) (lf 7010555472807673069606) (lf 1974385) (lf 1974385))) (node (node (lf 120407194820755) (lf 8412535038512355262492) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120623157) (lf 123158993305676) (lf 8120623157) (lf 8120623157)) (node (lf 51133398212635) (lf 7305577262904345001996) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007709) (lf 7674755369545411149892) (lf 1007709) (lf 1007709)))) (node (node (node (lf 1613957) (lf 3244351) (lf 1613957) (lf 1613957)) (node (lf 15235113123) (lf 123156577386536) (lf 15235113123) (lf 15235113123)) (node (lf 5436383241) (lf 8265105231896812109908) (lf 5436383241) (lf 5436383241)) (node (lf 15638241507) (lf 7969876226739257507860) (lf 15638241507) (lf 15638241507))) (node (node (lf 14027202705) (lf 3482023) (lf 14027202705) (lf 14027202705)) (node (lf 128104984289417) (lf 131952938975276) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465229) (lf 9150639028225121796196) (lf 5436465229) (lf 5436465229)) (node (lf 1117020816129425576) (lf 8560172040397571784730) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 963870386419859607) (lf 8265060162915189489688) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 132503030833321) (lf 1490998) (lf 132503030833321) (lf 132503030833321)) (node (lf 118211661586583) (lf 8560009900915381501960) (lf 118211661586583) (lf 118211661586583)) (node (lf 16174948529) (lf 8560262118987189125158) (lf 16174948529) (lf 16174948529))) (node (node (lf 85837127663780156267462668) (lf 1277980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015911211163) (lf 123159664394326) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869901) (lf 7305604284502109274124) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 8191327255104513048646) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9887797112474236461060) (lf 3391821) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15369412741) (lf 8264961094718503436332) (lf 15369412741) (lf 15369412741)) (node (lf 120410416455883) (lf 9150621005030519259220) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407277777095) (lf 8560009908611962896406) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 128654940913716) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8855446076609906966672) (lf 666609718919331852) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 129207784521898) (lf 7231916398394055458848) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 48930482233353) (lf 119856968712216) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148170899) (lf 8634103147273783115830) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 7305766411889671651336) (lf 6510288983) (lf 6510288983)) (node (lf 1728691) (lf 8781623050071129653290) (lf 1728691) (lf 1728691))) (node (node (lf 2080595991) (lf 119857237147676) (lf 2080595991) (lf 2080595991)) (node (lf 1432179319744348190) (lf 131956428636256) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025195735) (lf 8781442889593360089100) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162391) (lf 8781650096957661364312) (lf 3162391) (lf 3162391)))) (node (node (node (lf 647185) (lf 3490139) (lf 647185) (lf 647185)) (node (lf 100617059377319) (lf 7896125292435443646508) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114897932) (lf 8855473100950141190230) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870067985174806694) (lf 8560081966206000955414) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108257235077) (lf 92369177608216) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228259887) (lf 116560312827956) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632852) (lf 972886379418288198) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503521126143666798638) (lf 8781532972581023940640) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 972861642219094152) (lf 6346436651858344083484) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3691307031) (lf 116560715481146) (lf 3691307031) (lf 3691307031)) (node (lf 136903762043093) (lf 7969930263337716285448) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577781975) (lf 8781695110963702595632) (lf 16577781975) (lf 16577781975))) (node (node (lf 8191210140627843104918) (lf 8264952085320225423400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6778691653) (lf 1966192) (lf 6778691653) (lf 6778691653)) (node (lf 53332689952801) (lf 6493929535256949604372) (lf 53332689952801) (lf 53332689952801)) (lf 3244321)))) (node (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821472912) (lf 8265060171711282511912) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436399685) (lf 8634103159368411021388) (lf 5436399685) (lf 5436399685)) (node (lf 15772459235) (lf 6494019607249497178132) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288604689) (lf 3457387) (lf 3288604689) (lf 3288604689)) (node (lf 57727649128457) (lf 9150593961442522431532) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448523) (lf 125359358771296) (lf 14027448523) (lf 14027448523)) (node (lf 132506789404901) (lf 8191327228716233981974) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 87421443301523) (lf 102264782405656) (lf 87421443301523) (lf 87421443301523)) (node (lf 26941055115281) (lf 102266795671606) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215052822) (lf 8191029983444245594120) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129454063665) (lf 8191210143922015158310) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 981871590655615122) (lf 8264979100320919928860) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3557105689) (lf 136353133035596) (lf 3557105689) (lf 3557105689)) (node (lf 104576584816600607743361050) (lf 8191020978444014092300) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 761917) (lf 8560226106682844512324) (lf 761917) (lf 761917)))) (node (node (node (lf 9740061028098951421956) (lf 3547567) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12148121763) (lf 8855473075661373751336) (lf 12148121763) (lf 12148121763)) (node (lf 7047159889) (lf 117661971955796) (lf 7047159889) (lf 7047159889)) (node (lf 1892455) (lf 8560181044298291658772) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 8264961099116549947444) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 62128917192781) (lf 136354743648356) (lf 62128917192781) (lf 62128917192781)) (node (lf 61030076604459) (lf 8781541976481743814682) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1677910037) (lf 7896161310237346398232) (lf 1677910037) (lf 1677910037)) (node (lf 1080961229026328744) (lf 8265096208204882935862) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804116066455) (lf 7305658325498614562824) (lf 135804116066455) (lf 135804116066455)) (node (lf 974931) (lf 7010555475006696325162) (lf 974931) (lf 974931))) (node (node (lf 86322065875085) (lf 9150503880653881835548) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155389082) (lf 131955757547606) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510321693) (lf 7305631306099873546252) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 8781650087062056714310) (lf 3178765) (lf 3178765)))) (node (node (node (lf 95118293082253) (lf 3342673) (lf 95118293082253) (lf 95118293082253)) (node (lf 1026919682362589316) (lf 102266124582956) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 119860593524939) (lf 9150666041026793046100) (lf 119860593524939) (lf 119860593524939)) (node (lf 131407143526599) (lf 7969741119849947774998) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (node (lf 1417261) (lf 8043699249423435006004) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 891800695001890848) (lf 5839167571) (lf 5839167571)) (node (lf 7315742765) (lf 8560081971703559094304) (lf 7315742765) (lf 7315742765))) (node (node (lf 84122774184073) (lf 123155503644696) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824099) (lf 136351656640566) (lf 12550824099) (lf 12550824099)) (node (lf 5973401625) (lf 7453367386077380771848) (lf 5973401625) (lf 5973401625)) (node (lf 958549) (lf 8560145030894435418160) (lf 958549) (lf 958549))) (node (node (lf 6375596055) (lf 125354795368476) (lf 6375596055) (lf 6375596055)) (node (lf 860289795624386718) (lf 128658162139236) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025162911) (lf 7674737324360576057356) (lf 123710025162911) (lf 123710025162911)) (lf 3293463))) (node (node (node (lf 1216014783430770704) (lf 3342687) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 127005875298467) (lf 8855355984270085161004) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724033677) (lf 131955757547606) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047274597) (lf 7969849206241004863510) (lf 7047274597) (lf 7047274597))) (node (node (lf 117110136348821) (lf 94568200896536) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 8634058110177997701172) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 999917872384557144) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192090831) (lf 8560181050895361425440) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 50031738724379) (lf 94568469331996) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 119859250413626) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043033) (lf 8560262102494514708488) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 7674737351848366751806) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777233) (lf 8264961092519480180776) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311429) (lf 8486457149184428113996) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944727638820388896) (lf 7969669061156398088212) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211559))))) (node (node (node (node (node (lf 548869) (lf 3424553) (lf 548869) (lf 548869)) (node (lf 10625756950164750401552) (lf 112161460944936) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125358554259588) (lf 117661435084876) (lf 125358554259588) (lf 125358554259588)) (node (lf 123710025113761) (lf 7674539170375017906196) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695903) (lf 3514795) (lf 1695903) (lf 1695903)) (node (lf 1035927981531660455) (lf 8634031084182186917932) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1695823) (lf 8855464095949909688410) (lf 1695823) (lf 1695823)) (node (lf 7047274537) (lf 7674728322658879438870) (lf 7047274537) (lf 7047274537))) (node (node (lf 7822230218758660702340) (lf 8412526029114077249560) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 123157382692916) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708308) (lf 5903588682303826657288) (lf 118761551708308) (lf 118761551708308)) (node (lf 131407411994799) (lf 8781587015776552484896) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 87421711769747) (lf 8043591149838238384156) (lf 87421711769747) (lf 87421711769747)) (node (lf 1107989974220161190) (lf 9150639005135377612858) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867454570708) (lf 5682263784414951669772) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775456473) (lf 8560262132181328658494) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1122437) (lf 3522869) (lf 1122437) (lf 1122437)) (node (lf 1400995) (lf 116559507521576) (lf 1400995) (lf 1400995)) (node (lf 7047094343) (lf 126457528238156) (lf 7047094343) (lf 7047094343)) (node (lf 1053968771944571042) (lf 7231916391796985692180) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 11879456909) (lf 3285391) (lf 11879456909) (lf 11879456909)) (node (lf 15637749927) (lf 8855473077860397006892) (lf 15637749927) (lf 15637749927)) (node (lf 14966972619) (lf 128657893703776) (lf 14966972619) (lf 14966972619)) (node (lf 136904835915945) (lf 7674566195271317061658) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 118209782161559) (lf 123155503644696) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494582086001678942224) (lf 119858981978166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653084887) (lf 7969687068957837836296) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074449) (lf 7674737338654227218470) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888236565) (lf 119857237147676) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405189058061467672) (lf 125358553464916) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 122060489244874) (lf 7305586270103599759372) (lf 122060489244874) (lf 122060489244874)) (node (lf 16644964576) (lf 8560289157077627813956) (lf 16644964576) (lf 16644964576)))) (node (node (node (lf 83572548509828) (lf 3342663) (lf 83572548509828) (lf 83572548509828)) (node (lf 15369347241) (lf 7527082324569524437036) (lf 15369347241) (lf 15369347241)) (node (lf 12101532535098593280008) (lf 9150593983432754987092) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 108203214782563847118798918) (lf 8781623037976501747732) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (node (lf 102815948431523) (lf 112162266251316) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353741) (lf 136354877866086) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411962059) (lf 8560289133987883630618) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 48929945346057) (lf 8634031073187070640152) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 7969759126551875895304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 679987) (lf 7674728333653995716650) (lf 679987) (lf 679987))) (node (node (lf 86321998758028) (lf 8634031075386093895708) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094124061) (lf 126458467762266) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 6494019602851450667020) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 8781695125257353756746) (lf 3162383) (lf 3162383)))) (node (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628540153895) (lf 123156845821996) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 8486511197877514797142) (lf 1679437) (lf 1679437)) (node (lf 131407143297191) (lf 7969759134248457289750) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516339626131) (lf 7895909108658213191704) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 8043735278220454035508) (lf 11879686315) (lf 11879686315)) (node (lf 14295916691) (lf 999887086461632544) (lf 14295916691) (lf 14295916691)) (node (lf 7315693613) (lf 8191210140623480274976) (lf 7315693613) (lf 7315693613))) (node (node (lf 88520954912905) (lf 8634112137980363456536) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094074901) (lf 125356808634426) (lf 4094074901) (lf 4094074901)) (node (lf 8120901717) (lf 7674737322161552801800) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 8560181059691454447664) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966595743) (lf 6715389554328785485864) (lf 14966595743) (lf 14966595743)) (node (lf 860289795624386718) (lf 131956831289446) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708973726) (lf 8781587004781436207116) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3293467)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 125355600674856) (lf 123705863938201) (lf 123705863938201)) (node (lf 6912925767) (lf 119860458373196) (lf 6912925767) (lf 6912925767)) (node (lf 15101206689) (lf 7305631310497920057364) (lf 15101206689) (lf 15101206689))) (node (node (lf 1140957193) (lf 3457381) (lf 1140957193) (lf 1140957193)) (node (lf 26940786663433) (lf 8855401020266358947884) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 9150639022727563657306) (lf 7449747535) (lf 7449747535)) (node (lf 8121032805) (lf 7969885235038023893014) (lf 8121032805) (lf 8121032805))) (node (node (lf 47830836387863) (lf 9150395792063801491480) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 5903624711100845686792) (lf 1761367) (lf 1761367)) (node (lf 1080995317913600174) (lf 8560289137286418513952) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 120407060603027) (lf 98966515908636) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570648) (lf 6493920523659648335884) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007707) (lf 7969885260326791331908) (lf 1007707) (lf 1007707)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 8634058103580927934504) (lf 12013854883) (lf 12013854883)) (node (lf 7047012361) (lf 9150666036628746534988) (lf 7047012361) (lf 7047012361)) (node (lf 13134604255219359170628) (lf 8560081965106489327636) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 14026940553) (lf 3408241) (lf 14026940553) (lf 14026940553)) (node (lf 11879653513) (lf 9150638997438796218412) (lf 11879653513) (lf 11879653513)) (node (lf 16040845519) (lf 8855473108646722584676) (lf 16040845519) (lf 16040845519)) (node (lf 136905372803241) (lf 6494019610548032061466) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 819742003801809042) (lf 131951596797976) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 132503030849709) (lf 128655075131446) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415255) (lf 7674566185375712411656) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175145169) (lf 7969930279830390702118) (lf 16175145169) (lf 16175145169))) (node (node (lf 51129505521677) (lf 128653330300956) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178115550791936065562) (lf 136353669906516) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999919527894007962) (lf 8559964867118130970636) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 8191291226307494019142) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (node (lf 12148121733) (lf 100067101294636) (lf 12148121733) (lf 12148121733)) (node (lf 12175328513094859710530) (lf 9150611997831264501844) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 128108608643271) (lf 7674566193072293806102) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 123157382692916) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080987069898670284) (lf 136355548954736) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 130857656139978) (lf 6494019613846566944800) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1677893641) (lf 8265105198911463276568) (lf 1677893641) (lf 1677893641)) (node (lf 12282405043) (lf 8855446061760190873654) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 7969786148149640167432) (lf 5973401685) (lf 5973401685)) (node (lf 2023603) (lf 7674755355251759988778) (lf 2023603) (lf 2023603))) (node (node (lf 2214846487) (lf 8855401011470265925660) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 125359358771296) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 7674638245168773726220) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 8560289163674697580624) (lf 3293455) (lf 3293455)))) (node (node (node (lf 918828891648401540) (lf 3424599) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10847144912193109418018) (lf 131952938975276) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535388872717) (lf 123159664394326) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 7305703369191469744150) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 99516339658901) (lf 8633778871607937433624) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 8634031088580233429044) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 891809491497566256) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 62129856897103) (lf 7969876233336327274528) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 720660063086346376) (lf 128653061865496) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1499191) (lf 1523770) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 8781541966586139164680) (lf 6510288921) (lf 6510288921)) (node (lf 16712130791) (lf 8781587024572645507120) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819095703) (lf 94569274638376) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 136355146301546) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 8560289126291302236172) (lf 1843297) (lf 1843297)) (lf 3522845)))) (node (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 8264866511433774596240) (lf 136350717116456) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15436726471) (lf 9150593979034708475980) (lf 15436726471) (lf 15436726471)) (node (lf 7181475939) (lf 7305658332095684329492) (lf 7181475939) (lf 7181475939))) (node (node (lf 2214731785) (lf 3457383) (lf 2214731785) (lf 2214731785)) (node (lf 57727112241161) (lf 8486511174787770613804) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989319) (lf 136354072559706) (lf 6375989319) (lf 6375989319)) (node (lf 66528037642281) (lf 7969930271034297679894) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10256777044238889312274) (lf 8264961083723387158552) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 16040583343) (lf 128654940913716) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 7305586267904576503816) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129856913489) (lf 7969786164642314584102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120409073901723) (lf 100066027552796) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691323417) (lf 125358016593996) (lf 3691323417) (lf 3691323417)) (node (lf 52232909840411) (lf 7453151215494289850380) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007677) (lf 8560199085085080240196) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (node (lf 11611218083) (lf 8486529186987256873000) (lf 11611218083) (lf 11611218083)) (node (lf 7047159877) (lf 8634040113371674230868) (lf 7047159877) (lf 7047159877)) (node (lf 15369789637) (lf 8781532965983954173972) (lf 15369789637) (lf 15369789637))) (node (node (lf 7674638256168252833928) (lf 3359091) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1044931881915957384) (lf 136350985551916) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192783) (lf 128658162139236) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117024664621465768) (lf 7674737332057157451802) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 963870386419851410) (lf 8412634115505134338072) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 132503030833297) (lf 8265060179407863906358) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068487) (lf 6494001586253917896712) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367650955440) (lf 8560289140584953397286) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85837127663781805736230924) (lf 7822338307344378200092) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 102816351084699) (lf 125358687682646) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869853) (lf 7674539165976971395084) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 8560262136579375169606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9887797121270329483268) (lf 3440973) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 810742502202294404) (lf 8412535047308448284716) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 129206509478091) (lf 126458065109076) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407277777063) (lf 8781370837496880168982) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944579064430763) (lf 131953475846196) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1080987069898670224) (lf 720652914045222924) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584194667) (lf 7305703374689027883040) (lf 7584194667) (lf 7584194667))) (node (node (lf 5972959257) (lf 8634085116382599184408) (lf 5972959257) (lf 5972959257)) (node (lf 12550856883) (lf 126456051843126) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 7969849198544423469064) (lf 66526963769431) (lf 66526963769431)) (node (lf 135255098540210) (lf 8781695107665167712298) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 4228112411) (lf 8486511165991677591580) (lf 4228112411) (lf 4228112411)) (node (lf 11732412989545260630046) (lf 136354475212896) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 7305793435686459179020) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 8781695132953935151192) (lf 3211543) (lf 3211543)))) (node (node (node (lf 385055) (lf 3162463) (lf 385055) (lf 385055)) (node (lf 127005338443943) (lf 8265060173910305767468) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082885) (lf 9150621006130030886998) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 8781442895090918227990) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 8264898033328603856920) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 8043744285419708792884) (lf 7449485359) (lf 7449485359)) (node (lf 102762974708232082422267924) (lf 1044943973456347206) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13503521126143398363182) (lf 7674737335355692335136) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 972865490711134344) (lf 6715371533333206204444) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638307581975) (lf 8265105217603160948794) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764505) (lf 8191291192222633558024) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577781943) (lf 7305793463174249873470) (lf 16577781943) (lf 16577781943))) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 2031736) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 7231799298206673846292) (lf 53332287299617) (lf 53332287299617)) (lf 3277089)))) (node (node (node (node (lf 1409392645) (lf 3375413) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837687255184) (lf 8412634124301227360296) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5973270597) (lf 8855464088253328293964) (lf 5973270597) (lf 5973270597)) (node (lf 15369789603) (lf 7305676346494193844244) (lf 15369789603) (lf 15369789603))) (node (node (lf 5436088337) (lf 3506539) (lf 5436088337) (lf 5436088337)) (node (lf 7046766601) (lf 123156845821996) (lf 7046766601) (lf 7046766601)) (node (lf 14027448519) (lf 8855473106447699329120) (lf 14027448519) (lf 14027448519)) (node (lf 136904835916005) (lf 8560262110191096102934) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 100615582834835) (lf 112160387203096) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672361) (lf 102266795671606) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110882003) (lf 8559964864919107715080) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488510992464) (lf 8560145025396877279270) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 981886983952629915) (lf 102265050841116) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120606761) (lf 1671244) (lf 8120606761) (lf 8120606761)) (node (lf 122610245066955) (lf 8559955859918876213260) (lf 122610245066955) (lf 122610245066955)) (node (lf 14020074998952721350716) (lf 8781587035567761784900) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 92918464454789) (lf 3211591) (lf 92918464454789) (lf 92918464454789)) (node (lf 15369347235) (lf 9150620980841263448104) (lf 15369347235) (lf 15369347235)) (node (lf 5973352457) (lf 8265123246295321624660) (lf 5973352457) (lf 5973352457)) (node (lf 61029942616135) (lf 8781541973183208931348) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (node (lf 10994736874783114616866) (lf 100067638165556) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 7584096337) (lf 9150639029324633423974) (lf 7584096337) (lf 7584096337)) (node (lf 109412288176133265261609034) (lf 7969930273233320935450) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 18143619768329) (lf 8043735262827291246616) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855234388183685070992) (lf 8412670160794827784246) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571270) (lf 7674593206973476683784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007715) (lf 7231916403891613597738) (lf 1007715) (lf 1007715))) (node (node (lf 88521223348365) (lf 8043735265026314502172) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816283967642) (lf 136353804124246) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820749) (lf 7674566187574735667212) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 8781695123058330501190) (lf 3195149) (lf 3195149)))) (node (node (node (lf 112710479126669) (lf 3375445) (lf 112710479126669) (lf 112710479126669)) (node (lf 1026919682631024772) (lf 112161729380396) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 128656686547147) (lf 131955623329876) (lf 128656686547147) (lf 128656686547147)) (node (lf 131407143526567) (lf 8191102048734865047574) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538393350187) (lf 8265060178308352278580) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107603027) (lf 891800695404544032) (lf 6107603027) (lf 6107603027)) (node (lf 7584194661) (lf 8781442900588476366880) (lf 7584194661) (lf 7584194661))) (node (node (lf 119307280507029) (lf 8634103130781108699160) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824083) (lf 112162668904506) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882073) (lf 7674728314962298044424) (lf 66526426882073) (lf 66526426882073)) (node (lf 958517) (lf 7674728336952530599984) (lf 958517) (lf 958517))) (node (node (lf 6375858207) (lf 126454307012636) (lf 6375858207) (lf 6375858207)) (node (lf 105015844192430) (lf 131956697071716) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610245099727) (lf 7969885229540465754124) (lf 122610245099727) (lf 122610245099727)) (lf 3326231))) (node (node (node (lf 1302673) (lf 3375457) (lf 1302673) (lf 1302673)) (node (lf 127005875364007) (lf 9150503889449974857772) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260804) (lf 136353804124246) (lf 114362968260804) (lf 114362968260804)) (node (lf 57731273498665) (lf 8191210135125922136086) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117110136283269) (lf 7822194189957278826520) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243495) (lf 9150566944242804670516) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 1044953869060997208) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192090799) (lf 8781541979780278698016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50031738740763) (lf 9150359765465805717532) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322663) (lf 123157785346106) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930389) (lf 8781623031379431981064) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121032793) (lf 7969885257028256448574) (lf 8121032793) (lf 8121032793))) (node (node (lf 10625473221738958618640) (lf 8633895973994342301736) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377182341) (lf 8855392030659290234956) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179345) (lf 8559964871516177481748) (lf 123710025179345) (lf 123710025179345)) (lf 3227943))))) (node (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 88521357631641) (lf 116559507521576) (lf 88521357631641) (lf 88521357631641)) (node (lf 1026937276964839556) (lf 8265123241897275113548) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15101272273) (lf 7969687075554907602964) (lf 15101272273) (lf 15101272273))) (node (node (lf 1695919) (lf 3375461) (lf 1695919) (lf 1695919)) (node (lf 1035927981531652258) (lf 116559775957036) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436465227) (lf 125358956118106) (lf 5436465227) (lf 5436465227)) (node (lf 66528037642341) (lf 8560172038198548529174) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7822230220957683957892) (lf 8486313005409049673752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 8486529193584326639668) (lf 12819243183) (lf 12819243183)) (node (lf 972894631594852500) (lf 7969624018563054534664) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1080995317913796814) (lf 8191327234213792120864) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 102815008792731) (lf 8264952078723155656732) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989974220161174) (lf 128655343566906) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008925627905638552) (lf 5903624713299868942348) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16712016089) (lf 8781623061066245931070) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 13221568645) (lf 3227961) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 8265105207707556298792) (lf 1466531) (lf 1466531)) (node (lf 5436399625) (lf 8855491109851092566092) (lf 5436399625) (lf 5436399625)) (node (lf 1876069) (lf 7305703368091958116372) (lf 1876069) (lf 1876069))) (node (node (lf 14026940557) (lf 3309935) (lf 14026940557) (lf 14026940557)) (node (lf 97318121824393) (lf 9150620983040286703660) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714443) (lf 9150666047623862812768) (lf 16040714443) (lf 16040714443)) (node (lf 136905372803301) (lf 7969714100451206758426) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 100615985488019) (lf 125354526933016) (lf 100615985488019) (lf 100615985488019)) (node (lf 11216124826914795126800) (lf 123157516910646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881943) (lf 8559982879317617229832) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074417) (lf 7969885243834116915238) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143888236557) (lf 123155772080156) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 126458065109076) (lf 1531963) (lf 1531963)) (node (lf 122060489244826) (lf 7453160222693544607756) (lf 122060489244826) (lf 122060489244826)) (node (lf 3187075) (lf 7674755370644922777670) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92368641532036) (lf 3408201) (lf 92368641532036) (lf 92368641532036)) (node (lf 12148088965) (lf 8633886968994110799916) (lf 12148088965) (lf 12148088965)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 6493974572352735019030) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403111059) (lf 3506553) (lf 10403111059) (lf 10403111059)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (node (lf 123709085556881) (lf 9150666053121420951658) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407411962027) (lf 8781695098869074690074) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5972893719) (lf 8855392002071987912728) (lf 5972893719) (lf 5972893719)) (node (lf 3691421747) (lf 8265123229802647207990) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 7231916385199915925512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 7674737340853250474026) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87971467526284) (lf 8855392004271011168284) (lf 87971467526284) (lf 87971467526284)) (node (lf 4094074925) (lf 131956025983066) (lf 4094074925) (lf 4094074925)) (node (lf 53332690001999) (lf 8781415867995595816972) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211535) (lf 8191327260602071187536) (lf 3211535) (lf 3211535)))) (node (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (node (lf 10846928735012546469922) (lf 125355869110316) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 44535388921925) (lf 8634085150467459645526) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805189808295) (lf 8781415873493153955862) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117108525670547) (lf 8043483061248158040088) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234445) (lf 8265096207105371308084) (lf 11611234445) (lf 11611234445)) (node (lf 14698602707) (lf 1044923082735419424) (lf 14698602707) (lf 14698602707)) (node (lf 7315497005) (lf 8560145022098342395936) (lf 7315497005) (lf 7315497005))) (node (node (lf 119307817394325) (lf 8855473066865280729112) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363716799950764785684) (lf 128655343566906) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5973385241) (lf 7969885227341442498568) (lf 5973385241) (lf 5973385241)) (node (lf 7986798679) (lf 8781541988576371720240) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579287) (lf 6862963506918730334248) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 136354877866086) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708908190) (lf 8191327223218675843084) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326235)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 126455112319016) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854511682) (lf 8412724216084984234060) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1013431976446263456) (lf 7674566191972782178324) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 2214731789) (lf 3506533) (lf 2214731789) (lf 2214731789)) (node (lf 57727649128487) (lf 9150548925446248644652) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 128657491050586) (lf 5302214727) (lf 5302214727)) (node (lf 66527500738601) (lf 8560181045397803286550) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 47832447000599) (lf 98966247473176) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 9150620987438333214772) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 7969660047360073564168) (lf 52232775721031) (lf 52232775721031)) (node (lf 1080995317645164718) (lf 8781695102167609573408) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 120409073885339) (lf 100066027552796) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691421737) (lf 117661435084876) (lf 3691421737) (lf 3691421737)) (node (lf 1117015867454554264) (lf 7010429357724455305228) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1007675) (lf 8560181070686570725444) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1220741) (lf 3506491) (lf 1220741) (lf 1220741)) (node (lf 15235080355) (lf 8634085125178692206632) (lf 15235080355) (lf 15235080355)) (node (lf 5973352517) (lf 131955086458956) (lf 5973352517) (lf 5973352517)) (node (lf 13134604257418382426180) (lf 8781442893991406600212) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 11879587985) (lf 3441009) (lf 11879587985) (lf 11879587985)) (node (lf 15637815465) (lf 128654404042796) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125297862) (lf 9150621013826612281444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664621465828) (lf 8560081968405024210970) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 963857191877664914) (lf 136349643374616) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 132503030849705) (lf 131953610063926) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976631495) (lf 7969714090555602108424) (lf 122609976631495) (lf 122609976631495)) (node (lf 16175145137) (lf 8560226090190170095654) (lf 16175145137) (lf 16175145137))) (node (node (lf 33537050976269) (lf 131951865233436) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911276715) (lf 1736788) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321755) (lf 8781325796003048243212) (lf 6510321755) (lf 6510321755)) (node (lf 3482023) (lf 8560226107782356140102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217805837) (lf 3260747) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369412781) (lf 7527091331768779194412) (lf 15369412781) (lf 15369412781)) (node (lf 12175328519692063703115) (lf 125358553464916) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 128108608643239) (lf 7969714098252183502870) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14161240211) (lf 3375485) (lf 14161240211) (lf 14161240211)) (node (lf 129205167022243) (lf 125356405981236) (lf 129205167022243) (lf 129205167022243)) (node (lf 1008921229322190992) (lf 882780302010253320) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 130857656139946) (lf 8781415878990712094752) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5972893717) (lf 9150548914451132366872) (lf 5972893717) (lf 5972893717)) (node (lf 12550840499) (lf 9150593966940080570422) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 8560081958509419560968) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 8781587021274110623786) (lf 1859795) (lf 1859795))) (node (node (lf 4228128799) (lf 8265123215508996046876) (lf 4228128799) (lf 4228128799)) (node (lf 11732412989545260630046) (lf 126458870415456) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393488019486) (lf 7969786150348663422988) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326223) (lf 8781695128555888640080) (lf 3326223) (lf 3326223)))) (node (node (node (lf 918828892453707908) (lf 3359067) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 100616656707747) (lf 136350985551916) (lf 100616656707747) (lf 100616656707747)) (node (lf 100344827939109294114947140) (lf 8855464093750886432854) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076843046387410583718) (lf 7674638250666331865110) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117108525703317) (lf 9150287705672744402968) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 8855392017465150701620) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 891820486613844036) (lf 46734814781461) (lf 46734814781461)) (node (lf 13503521126143666995278) (lf 8191237162221244547104) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7969714099905612644488) (lf 131951596797976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228309031) (lf 7822338323837052616762) (lf 4228309031) (lf 4228309031)) (node (lf 8120901657) (lf 7674755336560062316552) (lf 8120901657) (lf 8120901657)) (node (lf 16712130775) (lf 8560262124484747264048) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (node (lf 5704884293) (lf 1917034) (lf 5704884293) (lf 5704884293)) (node (lf 53332690018385) (lf 8781695091172493295628) (lf 53332690018385) (lf 53332690018385)) (lf 3178785)))) (node (node (node (node (lf 872488965) (lf 3244337) (lf 872488965) (lf 872488965)) (node (lf 1008894837821505688) (lf 1376296) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15436792007) (lf 123158993305676) (lf 15436792007) (lf 15436792007)) (node (lf 7181492323) (lf 7969741118750436147220) (lf 7181492323) (lf 7181492323))) (node (node (lf 3288473609) (lf 3359083) (lf 3288473609) (lf 3288473609)) (node (lf 3288670217) (lf 8634085127377715462188) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 8634103170363527299168) (lf 7449731143) (lf 7449731143)) (node (lf 7584161833) (lf 8560226081394077073430) (lf 7584161833) (lf 7584161833))) (node (node (lf 10256777044239291973655) (lf 8412535036313332006936) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8781505959783715651750) (lf 131953475846196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 7674521149379438624776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913457) (lf 8560081975002093977638) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120409073868947) (lf 102265050841116) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120623145) (lf 126457528238156) (lf 8120623145) (lf 8120623145)) (node (lf 104576584825608357357961290) (lf 7674512144379207122956) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 893021) (lf 7969930296323065118788) (lf 893021) (lf 893021)))) (node (node (node (lf 2751602697) (lf 3309887) (lf 2751602697) (lf 2751602697)) (node (lf 12148088995) (lf 9150611973642008690728) (lf 12148088995) (lf 12148088995)) (node (lf 5973254153) (lf 8855401042256591503444) (lf 5973254153) (lf 5973254153)) (node (lf 15638241477) (lf 7674737328758622568468) (lf 15638241477) (lf 15638241477))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 9150666049822886068324) (lf 6510223437) (lf 6510223437)) (node (lf 1117024664621449384) (lf 7969885237237047148570) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1253401) (lf 8855355973274968883224) (lf 1253401) (lf 1253401)) (node (lf 132503030800529) (lf 8633995060882726027318) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976533143) (lf 7010510420318724866056) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007735) (lf 8781650069469870669862) (lf 1007735) (lf 1007735))) (node (node (lf 88521223397525) (lf 8265060165114212745244) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155454634) (lf 126458199326806) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321749) (lf 7969687071156861091852) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 8781623065464292442182) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9887797121271134814221) (lf 3457357) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1026919682631073954) (lf 8633895976193365557292) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 129207314784459) (lf 8855491114249139077204) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805324288199) (lf 6494001593950499291158) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944578930204834) (lf 136351522422836) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1080987069898653840) (lf 720652914447876108) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7315742821) (lf 7674638256163890004000) (lf 7315742821) (lf 7315742821))) (node (node (lf 5972893705) (lf 8855446045267516456984) (lf 5972893705) (lf 5972893705)) (node (lf 12282388643) (lf 128655075131446) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348761) (lf 8560145008904202862600) (lf 53332287348761) (lf 53332287348761)) (node (lf 991349) (lf 7674701315354766327856) (lf 991349) (lf 991349))) (node (node (lf 6375596059) (lf 8855446047466539712540) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309487) (lf 1835104) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195679) (lf 7969876222341210996748) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 8781695136252470034526) (lf 3227927) (lf 3227927)))) (node (node (node (lf 647199) (lf 3277151) (lf 647199) (lf 647199)) (node (lf 127005875314855) (lf 8412634126500250615852) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082829) (lf 126458199326806) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243941) (lf 7231979443291280621590) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516339626117) (lf 92369177608216) (lf 99516339626117) (lf 99516339626117)) (node (lf 3154468903) (lf 8412679166894570913844) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 972891876976427088) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13503516619794991923246) (lf 7969885240535582031904) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 972865490711117960) (lf 6862945485923151052828) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015642841255) (lf 117660227125306) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930391) (lf 8560226073697495678984) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 7674728344649111994430) (lf 16577650871) (lf 16577650871))) (node (node (lf 53328528793629) (lf 100066832859176) (lf 53328528793629) (lf 53328528793629)) (node (lf 125908377247941) (lf 8043735291414593568844) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 7305586274501646270484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293473)))) (node (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 1335331) (lf 8265096200508301541416) (lf 1335331) (lf 1335331)) (node (lf 7047012421) (lf 9150611993433217990732) (lf 7047012421) (lf 7047012421)) (node (lf 15772475619) (lf 7969759133148945661972) (lf 15772475619) (lf 15772475619))) (node (node (lf 5436219409) (lf 3539307) (lf 5436219409) (lf 5436219409)) (node (lf 10920940892388331929608) (lf 8634103141776224976940) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14966989007) (lf 9150621011627589025888) (lf 14966989007) (lf 14966989007)) (node (lf 128108608659625) (lf 8781623039076013375510) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672337) (lf 112162400469046) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748167) (lf 5903651732698609958920) (lf 119311441748167) (lf 119311441748167)) (node (lf 13577312605488510992432) (lf 7305793449980110340134) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 981886983818403986) (lf 112160655638556) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120606745) (lf 117661971955796) (lf 8120606745) (lf 8120606745)) (node (lf 122610245066907) (lf 8781316788803793485836) (lf 122610245066907) (lf 122610245066907)) (node (lf 2040049) (lf 8191327254005001420868) (lf 2040049) (lf 2040049)))) (node (node (node (lf 92919001325701) (lf 3227975) (lf 92919001325701) (lf 92919001325701)) (node (lf 15369412771) (lf 128654135607336) (lf 15369412771) (lf 15369412771)) (node (lf 7047094281) (lf 119860995244116) (lf 7047094281) (lf 7047094281)) (node (lf 61029942616103) (lf 7969930269934786052116) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 10994736881380318601250) (lf 102266661453876) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 101553901350691461298487312) (lf 128658296356966) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 109412288176133265261609002) (lf 8560226083593100328986) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 2214797335) (lf 8265096191712208519192) (lf 2214797335) (lf 2214797335)) (node (lf 1080961229026328720) (lf 116560447045686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8191327264458147414166) (lf 7969741112153366380552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007699) (lf 7305703380186586021930) (lf 1007699) (lf 1007699))) (node (node (lf 720662262378037388) (lf 8265096193911231774748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 1753174) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820701) (lf 7969714092754625363980) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 8560226109981379395658) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112711552868493) (lf 3391829) (lf 112711552868493) (lf 112711552868493)) (node (lf 1026919682631073924) (lf 116559775957036) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1053962173398221003) (lf 136353669906516) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 127008828350631) (lf 8560036930209727168534) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 86321931657363) (lf 6715317487938654404632) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941055131661) (lf 8633995059783214399540) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 972865488294707232) (lf 6107619411) (lf 6107619411)) (node (lf 7584194637) (lf 7231979448788838760480) (lf 7584194637) (lf 7584194637))) (node (node (lf 88520954929289) (lf 8855464059666025971736) (lf 88520954929289) (lf 88520954929289)) (node (lf 6863008549520194945170) (lf 116560715481146) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510288981) (lf 7969876220142187741192) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 7969876242132420296752) (lf 2023543) (lf 2023543))) (node (node (lf 10805829787) (lf 9150638988642703196188) (lf 10805829787) (lf 10805829787)) (node (lf 105015844192414) (lf 136354743648356) (lf 105015844192414) (lf 105015844192414)) (node (lf 122610245099679) (lf 8781541968785162420236) (lf 122610245099679) (lf 122610245099679)) (lf 3162395))) (node (node (node (lf 1433745) (lf 3408225) (lf 1433745) (lf 1433745)) (node (lf 819750800968704162) (lf 112161729380396) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 114362968260748) (lf 8855446081551400173658) (lf 114362968260748) (lf 114362968260748)) (node (lf 66528037642343) (lf 8560145016600784257046) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6641530511650192507012) (lf 8043555118842196099096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 119858847760436) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 1044957167193227358) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058063) (lf 7969930276531855818784) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10404224882845128286226) (lf 98966515908636) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 135802505322647) (lf 8634103149472806371386) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622493337) (lf 8560289124092278980616) (lf 123709622493337) (lf 123709622493337)) (node (lf 13872496543863466164312) (lf 7969930293024530235454) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87046200935750735069642768) (lf 102265856147496) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125358554316997) (lf 9150539935839179931724) (lf 125358554316997) (lf 125358554316997)) (node (lf 15101321433) (lf 8781325800401094754324) (lf 15101321433) (lf 15101321433)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p39559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99a872d0e500f545c617b90baa2df02cc8b5516d881a322a466c83d109b2334426516b860602228b4c36f04d90cd619a8088a1cf01ec8738112a2cf0c14044516383aa458a8b2c375218d458e05e916186ea444a8afc28d0652414485d50c1a18201ea3e7c7cf00f5457609e8112a2b71aec22851598f8a01ea888c07b0f8a232c888515784be09a28aac143218d452e8a5807aa2a71cc41a05151827a025414682f1218d453e03e80830dea1c4c1a050c7a1ea21e44008267000e000c86350f58f721f6c87a50e5a1ca09aa8a6c07b07a6452e3e58835914a20d28a4c7310679432e03d90cb0405451e16d8338901b21e44065145810e13528a1c1ef0a4e04ba8a0c25b227f089417548459072211289ec727068144ee43c87e4a203440403d513980560b9c89bc22504a91f1e3e3807aa22f445c0fe513584460952899c07d067144c605e811085770ea415d512f8b5e137c2e28598a20f0c1c1f049c5a1d61fca4a2c0a505d20ce242dc0a505d2441a3d6c7ad10b523b647680d501b22712476c94501b623b2896c30504fd44ae3ce88bf11a62342878c07d21e11ec63d88864a2530c14855487191a621c2460c8c311811f363e6807a90bf234c42f512784ee0e120dec0a3037944960af8048a24712840445121895a179a87fc0230091436605090fea16301f4858480780f643644035059804a416288fc5fd0a854476110864304d9446e03d90e52175446645d87fca22f1fcc3dac8bb0f69445609e81fca22701ec8738118a223204c194510f813e01ea416c8dd1059443605886090435205604283e4864b201c40a83248f7b23343de510ba16a0c927fec7470f3a3ff445a51098c56430e3a390c3110d441e0158068a20b088487c82bd0ff6440e4668806a1cb43943fe51018f8a232c3dd50ff804201a23d6c07b0f5a1f3a87ec7c900f520fe45d883e9087200443c8842a1f712942f550f9844209a287bc3eb0a2a103a825c02320951ea601290128f4f025c14b814300f61f143e487a70f521ecc3eb90f580760004088501b804a406a870d0e100f543ce3de8815919a2052878c023008543be24d8088a1db439c03d50e3a1c601ea875c8bb0fad43a604d90b6a1cf1f5c872c8bb0f91438e3e59047022143863e6881b864e1eae3d5881a837b06f485847d391961f4a859c03b00f642cc3d947e3914a1f8a86fc1d302211fe646587f88fc323343f050dd844a0b6286dc07b0fc2436646687c6a1af1e9c86ac7ef03fd434e177809b219d430686087cca1a30a2c13381fd0ff2232c3f750cf83fa433603d90cba1661fba864c0bf02591f663ec88a50ffd431e088803b218b1f4c46587b2a187237445a50c184ce42fe3d58800a17b0c441c4425f900201ec3d587cc84af095c007825ea177088413350b9818e068285bc323216b01ec40990b391961f12858c02900d142be03e90ad80fe0f92855c22304fd42a618888b184460a023d7c7af1161429e013901287bf12c423e43dd87be020c1ee481d903a20b2117c22d045e1d523d8c7b1118d42960928388a147017424150a18ec21a0c3bf417b82f606c240fc8d3103d427e0769098a13b02c410c509b8ece103428b5099869a0daa84bc1f107c2425604385e8a12740ec009509180560962847c4e10ae6422a846c0ed2111422e07d8504a1130d3c1b550878bee217c469887ea10b082c07781c0a10713842ba908181de141240ec8dd103941fe1a780f506d522de45b874690c3230c430507d819a1d52437c8dd10dd41ee0578338a0f3145c42e886991ba21a283bc3b907760d6c16948219186208283ac0110c4941ce02e820f038541c6119830f05a541be18682d0a0db0c2c169506b87ee11f2440c45708f9135e46088c311011336266808109ad41a63ad854d09b613c2833c00d080141961139063844a0ef2830c3b9077a089482fc30d05a5417629b852f01a1416e05582ad008541661588048a0af128c2315055817e03fa829d0531ae610946b35053a09e35dc2148d64a0a31fe44658812842b02040428214a09f10ec2118d6aa09b10543b98412a09702a40b28044a0932104823c8a50fb1411620a90438c9a195c3aa50418dba40fe3ac8631207b1e7444588c311a940ee11382290ea914fe3b9853f2073128c20a50378946104a81ac4a508c540ce2568088a0630314276502f8e921d3c2a0502d83ca178a815c76d0f1140a6054816b008921d64658874843b02fc0804217843a01f410b50278c0a409624f84d4a0470d04810c0830431407e35b86b10eda1d5280ec0ab055a011a80dc2b1008d4066070823b0025405e184870ea02b128c22d45458a8a1d2c29f45e5893e135403e85e68bc3179404285e0a02702b4023501183ca181424f85e6a01f127420a500d815a0112805c4752013126c22d5007893a104a802c253047e004a801c5b30f1a112436c90018b2e3ffe3ce886f1ffb23744674ffb861e0b527fcc22b05a13fde45f888991a622227fac7530e9609dc1c44ff38f1a16cc224859a9fe31d4c07b836a9fdf19947f34fed819e066a61bcc371886153c6344c378aaa158461b4feb879629b27f4c4e500253f9e115830b050d3f962d7878d0b8a137c2cb4fe38aa612dc7ec4fe18dbe16e42374fdf8ab215ac5d94fdd977a154c5ea477f8eae1dfa7edc4b9097a30527ecc40d0885) (ReplayFast.packedGroup 6 0x4a3e1fb8508a51b214c43f46c1919e225c360528b824a4a263bb8546a50f0d3493a52858eee0e1a941c4e10a0d4a0646a889b0d8549fe3a7927da3ca18e293dc4e10a0949e60c7927788ae16aa93ac777024a0e1a939c2c9077949c602f847ea4df186c366526d88ae1692935c7eb11ad49a6009861d0c71499e43f85f6a4cb063c2d3526390c213ca930c30d07c1497e07c8508a4bb1874009525b8ac213cc27880d307da49660e3848303ea12c42fd525789c6169219ac32d0669491e2d89246841f083c1048088a4ab0b243675253919e0d2441683aca4a344ac3bf524f869e0eda926c3490759492e11282d2a4931854361524789ba166a922c83f21f9490e0518088a483003412a51f3816247ca91fc099011a025c6e64dc985ea0c046e44f839eda0bcc7c1523d83ca02c488050498a2a236c8248118a477007404780511197232c3e987ba80a306ac028523985e60f3a91bc61f0d99452e179914aa46b007c3eb52338bba139c2d2523183ce031c0cc522f8b3e3fb2916c61f0e1945261579148a4570dc40885229860e0ce20ffc05123be07fa913c0cd069e0662906c0ab004e4832912c6370805488e27385d30b49488609681350a4e05da90fc0c103be06dc0cc521d84ae09641a8836aa43706640ce80cf0b49430617e81d52181202617b822107520dd4404521983c6086a90bc50d0b9d485631180128cc3196c3308754a4270dd48d25211860e0cfa403c2f90752201a898c37522621f64133520f89c2140a906c2b3008d202640482bea3b3072c8ec51538166454a905c4a9083148262458884a40f07b404452058c0a086a901c1ef0259480638986f0a1ab1f4c86a51ff8c3618e28fec83707a50f4641a83d0a3f70dbc8b851f98f460d028fbc087099d47d62c88182a3e7181410c51f1875207540bf51ef87c60d541de47c180a21f043fa81fca3db0c1c0f891788fa307c43e851eb8e1e1c3430f86d2a3d31bec04451e7817e04d28f2c0330801467e0f6919ea3c718ec20a51e183fe014c8efc7bd0fe147760128046a3b7003402251d9802e069c88b51d7895a46fa819c2f10c7e1c5c37847d1862a40ca06ec05101ba1f443df51d58c3e19ba8e9c7d904d5474638c86f2a39f12a420951cd86e6437a319c6330ea90eae1a483aaa39718d43aa51c988da014a8e3c537082547162918412a38740ec12c51c18a2a04628dfc3150e1d46f60728237002546ee369861b0c4609728dcd03b04b946de25584149013454440451b583da43228d9c315236312ac044432585de0c9415e51af862a0f828d6c01101920dac12e51aba2e21f6486f51a98142011a3efc0bd03961efc3dd90eb0fbe04440bf836d074e0f6a00cc1cb034a006488b51a7814e11ec036518d804a1f2a862c03b218a437a8b9c31507c5458e46b88830bed457e1d2867f1fc1457605884cea2b300940225151a23245c28a7c12f07171ddc1c2438387061d341c551058efa0e9287bc8352349434624c914ea0a7026c868504f80460112811c09522e54066178915e8a7f14fc2a04feb81e240627f0c2f306513f7624c85d091bb0bf48b148db892243da46cc67520a5234e057902291a33f7c7ee48cb839a4632461c1cd22b922ee0e69150916f0bdc88248b5887a413a360c78b0d811b0e3c586c28d7f1e2c35f46bd8f161af22cbc78d0b2d18b63ac862c8c5f1d6431748b389763f821b3c75d06cd13d63ad84f489f31d6c27c44f78eb613da279c75b09e50eae3c783aa8b371e342cd45998f1a16621d6c78f075913c63ad84f091533fac4d746318eb218c2314c7590c5118ae3ac862a914f230c45b486d918621b2402c8c31009222e461888a9143234c468485391a6214a3f4c8d30fd1209e45d88268fa322ec3e848859196456241dc8cb1141209641d8824902320ec40847ed90761fb2441c885110521ce442887290cb22144324859910a2162425c88510951fae44287ea913722cc44d48959166225242bc8b310ad21264598848911b22cc44648a591ba22d244bc8dd112d224e46e8892907320e4454487b907221ea43cc879114d20ae43c882a90ef229443b4829914a20a23fac8a50fe91e7646d879c91af23643ce48d191a21e72467c8cf0f39235646b879c917323543ce474791721d1a45ac8b50e8d445e04a9116a34b0ea40ea82f9079d437e05e90dea25f1e3489750278162409a8d1c0ad203540a60139028a34300840508044a33f0c548915117a22e00ea8cec1e102b24322418c8cb10620f4a8cdc20d0f49466630d86d2a32f07840af812ca32b026c191519386de1ff28c8c9c503f944c60ea83752261452e8a583d4a31f182426a51558c02085a86bc28d21ad44ee2f385e9221f139c2d5483790f220da86bc09722a91ff617e87fc900344ec40050bb86e6431a3fec1d5075242ec1ea87fd117620ca428c83910a1416e012905a8fbf232c3ef47c58136443c2fa90d70f89463605c81390221462e0f59178a313003420251878182004a80ec025203946160f08088a3070474068518184460962403c807057d45fe013900c8f9702a4022407b8f9601ea887c487221d45f6059917b893a02228bcc0b32203127c04447d7a20201523e4c07b0f8a1f2446588bb0f661f5c01d811105120db413f483d8fc220f28bbc9c5040545d61f5915aa2e70544148803b0006)) (q (ReplayFast.packedGroup 6 0x5eaa05c755281318840095407877a0f92a02c653236d41b6115906ca8070bf41b790e4a803054404a803aa32307348c8922aa7ff12942d085e6a3f302bc8fc821aa7fb07b41f1470984460a1a383c707010e1c229fdc7490e9e0aa4117830505014fe60168068a7ef343c0a18dfaa7eb15442ab855d18894fce0138044a7e31b8c31453978c864e5a9f7c5b109ba13c29f0c8bf0b6213749f051e1803a478296bd2d70bf54fb60d192faa7d717f49f4c5910bc54f9e37c866ca7cb16840cd53e3839a026c87347c1811e1f029f0c85f09e136de0d581a51b6d4f7e2bf8212a7bb0fcc2a68f8ca7b74f6c21984391f5d4f6e7c5843f1f1d4f660d5808f00a547860d591e0a7af18e43a78508a7ab34a4696841b1a554f4e20d8d16a77310949dc53d186ea22ea3d6c6190c7112fe3d684be8f631ec43bf53cf8f6213c29e6c097051a0bc444290e70f66000401d53cb885210d46ac53c9a7923e342208f8ea79310dc21c8fb4a78f1084216842b1f414f162158427085a3f229e1c22122ad43e617b90f8a6371ddc98d53c19ad610746b153bf8282073410153378b624cda9ded3bd087a10fc7da53bd9f5611047d753bb914a22f29dcc41f1ab94ede30a86d70c554ed63a787490a854ece42687fa9d47184c314467185fa4592336c6710e9219b26d9cdb31d4606a46dd4db3835606946d953098b4211e40df528f89c24a3a68fc4570d99343603384829a170fac2254d0583a64c22681cd031a1a34040d38d0a9a07340c68281a91a3d340e0d581a51a054ec63728630a137136c84d53af8dba4d229d6c427084a35fa9d5c4271f6548b626d84f09faf19bc91686709a23051c6884f37827e342279acd11027634326f8c151029a050c6f84f299fae3cd4794863d1e6d3f5e7eb8fb90c7e3eea7ebc6410c863f5a9d4c18f03814e9e1728338a74b186433753a3a6ce499a9d0c00f04fd4e7e36486cb0cd148e60e79238a73b0bc48ab50bb828642ea9cdc0cd018607029ccc52b02c604ba9cbc2ff04d14e560138048a72719649875391810a02040b0821aa71f1c0c30f8668a71b020403f8710a71711e422d50cf839e433a2cfc59f03414e26117827ea70f0a6419453858b2a060a9c1c1dd06020f529c0c1d3017a04629bfc1db0f994d060ec80b9027648aa4e0c031002522de0ac812e901f0bdc1364321819614cc09a431f83b2046218dc6bb04420c6c8ab8269116e200c18f88390de10c6e18d82bd101e440c41c87c706421bc218dc31d06364d043784989894e1b1422e494191aa226c35e4905920a250447480d91381250606a80db12812416482898901ae2ba247cc8f9009e237a9bec8bf111218a29bdc7610efd4de6373846ea6ef13849bac7770ea94dae371936aa6e70fcc9b8c6150c514dbe092877726db139c2d290390a8d4dae1f8868d0c514da60f192d4a6cf1b742db855f0d124d961f9929889df1d04277862ea6bb0f2c9ae536388ae12029b0c859111d4d7e30d82c30d9d4d76373804f26b7235442b8472a6b31ddc29e535788aa11fa9aac4830c0e140a9a9c6eb0c2e1af29a8c15102ae17ea9a7c06705d54d362bf929aa69700b4037485d911622ba3b4c85d10d21462234c7690c2e3ff2233c4691b52119c6d1446988d211ac7424f1b9cfa0dcc78d5349a5ae17e23a3c747268f2194278534588923f929a1c57124f54d0643c87cca67f1e743f681b2a67b1854315533b8d1618aa99cc563266f13742795335904a219a999c0170075192e3258754a66323543d7871ca65f2354996c88d0c514cae30c8754a653219427953278f6213ca6dac1ab034a36d2931d26311714c9694f84f0a6471d5c3bf88bf26432224450873d0c5536fe0d48dbea63f0c2c1158280a63b0c1411182a105012886016806c943328841f88a18a637049427093198a82150c98bc4a908294c5611882330ea94c4e3aa823307794c4617787cca61f088c152828089a717a403e84d2919b123c1f5840f119a1142986c6010bd14c2e24983eb0c86103a984c0bd21cd4c1e9588462a60b1244442530385fa077487e5301828a045a97fc5ef0b9d4bf697e85ef0bea3bba97ecf9f0be63bb297dc1e90766066297cc0af03c6022297bc0af03ca022297ac4ab08314bc618182e51e2f08941684d4fa5e2353c1488f16a5e702a402552f185320a2c14b8d40a5df1b7495b52ed8d063f5479986431f694bae2739264a5d315c4845c4e121154b9e30a862ea5cb00cc20252e39b3205146c152e18162028c6cb52df9d1e3a4431f8e58a5bb00bc08252db8cca0a1a96cc07f04354b5e44188d6a5ab0c3404452d38d9e415a968c0b9017a3612967c03300254b363ba8754a597017c17552c9810e0204963c281001e011a962c71906514b0e0f380c702694b06291920aa1db07348768116a57f07a41d9830d07b54af61d9906e86870294036433b868601fc19d52bb80ce071a95cc4ad202d396e1b88e5aa56f184c31552b589b6152c27951098c264422959c0ed06d54ac627385a6821303040cc41038212003408152af8fd221fa956c74f0c714aae18683e2a553138c28152a791162262952c8d50f5e1c82951c0a700d94a86016847908014a7e43288d6a53b16bc2fc529b89c6141294cc85f111218a43a084f0a52f138c284525980ce496294ac0672527063c0e2529189c6) (q (ReplayFast.packedGroup 6 0x1d7465c9281170123be3ae8cb5170e51bc664405f80be250c00948ed8eae1d6c578481d83be02221d6c17908a60eb4476923128ea51e45608b05103a2f541c98383164d207640e879f11dd23b65b988ec92871324484c033090523b615b8447159a2f4447683c9134d23be3ae82b7194a2df49408ca891db2f343ae9468903b0f041e4899a875b0b9c22988ed121248c4a3a947728f226741d6881d09aa11d4394872d0f3e4f2431c82450e9218648ee936d207216140b794711a1e25249768942903b0eb44849477133a114ca3a8ac128f223b440e88ef09a94a0636a925293071e2c94048efa46211d4396879f279218e42af82450ea21d2430c91dd26da0e3481c85851a1e05bc47780db1c722436490840d125120761d6890928ee2674229947528f248c4476881d09a9241e36a88d511364d4c588481d88ea1ca4396879f279218e42af82450e9218648ee936d207216146878173121a4bb448343ad921205e415b8447075a260ca16946a875b111c3ad8ad928c62fbca34947d01b62d941a483ad103a0d9aa32d469161921f6416887c921324245b9c2c5032e2bb61288012921323b422982b7088e2424a3284c915da1d74584cc5929122dca576cae915de2bb458486150d121b0c86ed2a70c55242622390dd121152561ce8978a91b28341ce8bdea8db2fb4508c39d142143763ad82b717de51ec561c3c9136526661e489ac9213065416283b5032e23b42d18453056e111ca328013016202b4264802f0f4a266430887550f061dbc3b8876d286205b4a3689090c2e241a4cccb0915a61b0c44c888b159e242e1f992e691db0adc241948d11da525486e8af3133205e45d58ac318b123b6a469477133a114ca3a92310906168c0bc9495292e41349e490dd1216518c3d282b70f0605c4122804b11d9242e48587a4a1bb4374978949b8c6e1cd286ec30f21b9242e3cf87810f061db40b8855f048a012c687890b120e1a0445a5499917e1dfaa4bd315002603348e55495a8ee1012a49c1f9124d524655f83c512fd523e1878734998f2e146639252a91b0b140cb848329160fec009548ba5ca120aa44cac707922682a43cae915da52163ac9468a9071a248e4548197de51eea348be09c87036c721546b8eba2e945d4946b16bd5186a40946128f552065ef947f87262ca2a30c6d728c151f6a3189a9132e51ac4d6547ba4a62dac1c98b1aa8f308ac18582d8a8ef003c00682d901060662a3ac07f00fa0b640088198933b030408348eda8da25bc2af8e4301b623b436a899ca8e70e0c3bc54719a1225242aa893a933b1d744ce546f8dba494aa36c5631a1d23be46f839311dd51ae36b9252a8cb0b040ca808895871b545614b738f1651945d2499987820f244cc4ac38eba494c5b94ac1861a07a4044498395d2260c5608aed15861d6436b8615078a4a02a34c78b28cb1b5ca324e439c2238fc2f98e42933b494c4ce54678782494aa32c6152501494e3c79252a8c70f041e48996a67f1d6c1e480db267d51865f6945f87262cb2663ccc70dba32caa10c30f0e192c4e56986d7159d2b0e3c7878b15851b063c586c096171e2c58a4b0996262c2436a8b0a96271b7436b8b12a793077c10c535d8b824d72912c033244907fe04781fea44307bc91051bd848e46f2403c1d5100d46b605f91aca3c3023c8f050bb852242ea9c3c2f3270d4b1604f92c489a7127c26952ff89164bfa98dc575263541260ed9048a2630bf489850d785e2435a9e3c0ad209d406604b9018a6771b7499d4dbf8dae36fa9dcc4b1284105ee1e2817aa70b10b49dc5373a78e4f2299cc5b126714c360eb9384a3931b5c9b940938126472297cc30725f148ae0f2930ca29302cc8a44051803a01420a4c1d9245500660a4801885770be415d4fe181363f82a2ec49322b545d624791749fbb07747ee511d85f6447289ac2a32269504e0199412a8b705ac97953ff83d64ffa9f2c1eb27c94f6600e93d8916f078445b52e78dae4b9a9a9c6d526a54bbe33b92eea5b70c4c96d545983e245ca95ac5b7256947ce0f291f28b3f07ac2cf53fb8c9e4fea8d4c021235148be0f5922ea0e31b1c8384ff986163fe2a24d44928a601b2a2bc02b04b951563518414842b058410a5453801e5146169808708b9513e0c785a8a89b063ca25c5a70ea60ef2a24c08108b9511e256830f0111511625491c4a887063ca07544186aa0e1233ec67d0dca4adaa1fc011001a096aa1ec0bf001a49ec202543b84460a0aa1cc6dd0c5150de09e8670a86b1d4c1c45135804a44d2a19c34f077144a61509128a86304cc8f38176901f0884407542f805e041aa16cb5f078a2682753c3c5134536fe1fa92e6983736fc75386df0dba306a753cdbf19621b8c6134dbf8daa1b6436b8c1c9b6f36dc6df8ea69a1f37c468c813b1a1d50ae3b387631989238e49e85b511c534266f88147029f053c6845429816602bc30754278eee1dd420b54258d121a043498caea8470294174833ea843109c9ed53bd8eea186433448d9a77a2362a0fc0ab06814f161de82e520c122d69de8d77116a35ea9ded3c5277950761f88c24a837314c1fa8c22a8331b74318885d0e3d167e067859ea82f1f6408b5191827e02f40d3808f2321505601180bf02b60402a09c2af05ca18dca08c22504b1503e27185a6a81b07ac084417b8b6a) (ReplayFast.packedGroup 6 0x118c24d94a4a9fb0d740094abd921e0e6455e54fb87f20194a7cc4630936120aa4bc0e32305524ea4989a8a8f70fe403284630986120aa3bc08507c5135e2fc84d70efd4a068c3850493332664569525f83be0864663c08108c52b0600694e3033523be27185a711de0634a40899b87f2497a477c4e30b4e23bc1fb85090182525a477cad909c6169ca7a946311de1d742299461246251d4560947902f20adc223947b2502331a477cad909c6169ca7a947728c253dc1fb946309c6169c0bc82b7088e266c47754f78a0614242c080c101fd518627185a729ea48c42299475158251e40bc82b729ee030428483f70f3e2b64a31875d07065182a7bc4e30b4e53d4a3b9480a9eb065c16284e300260fe4a79c02f0a1153c6661867b197153be1e08b5ea9d71dec3d254c58f161d6ca6254e787822da2a66c0112999538e0428462a9a707a41f0526790e2499a27bc3a1121d0eb61d684f729a52c961ce8a1692470f045b646c18f3e2fb227bc6c1075a248c27b8bae920f0e4c59044f789ee2fbc48382c5056e2c94a7194eb24930e7c4984b25888e49245e546c387262c9227bcbaf09ee539c5fa44f797de0adc2238bcb09ee2fcc36a86c2a9db12f434b871ca9d7083495d80eb01be004aa71c2c500ce538aa73c2c500ce1e84a7154df8f422fb2a16c4f909de13c2491c3ad0d82241c16282b729ca2fbc4918baf088e492627b942d0f321b0e361861517c12f0e3cf8bf4961b1b5c9244923858a53945868ba120ae1e8c15b844729be1e645e08bc30ac21854361889924b2136426d8393073e2ec4592928b1245537e3ae82b7088e537a586c79f1791241e16282c1056e241c3cc8b0d29ca53ac58a8aff15e6019c22384dd09ee1b0c39c8b19162e159434994e70efd53aea72949d20ae111ca358af3162a2bfc27b86c30c2e2c42586c9070f320adc2238b1515e62bfc27b86c30c2a2c3227bc4dd00ce111c44c889d10c221cc9238179038a034c27b83ed29c153a61da8754a9a3081c044546584ee19b2585c20b0209241e16282c120ae0adc223946516165394a4e8b15120e1e844768b1929a22bcaa73c8bf10be21c4279924701a605e40e2490796162bcc483946b0f49539603387a329c753841fd846300260204042818b038a070c06f821aa9c33434a43c49b08c5496e45f88c710be220c92d5465856e111ca43875b28ca2c52a48d4632921537ea348c86a9bb22e44108366a9b71dbc29e54d990ca223aa6ac4a708c5534e11294cd85b2021c23149078eb6241a360c6c128632b0c56c46c1975e534c3ae94310d8249ac15b844729aa2fcc5f7878b0daa228445c8983117e218430887390e821594a6654d78cfe4deaa6ac75d056e111c6668ccb0f161b5445c898313c620843a180db06cd534e5798447056e50c436088ed16322c2c58a94d1962e1b544508983117e1ce42b294cf8d261dfaa66c77f09e219d4a65c3ed0c7153260f380c70335531e1c98b2ea98b22e44c194c3904253063a18366a97f02c426a54bd879226c2a4ec4a70e194966430836509e5274e3ae946913511b06a1883ad20ae0adc92c84a70f4249aca358bef088e2b643ae8ac3293a1b045f9875d13a551ae34e8619296149ae15b844728d506d693581b4a96b184c33b86dd265d274e36a89d31306137430b94b513b91eb634e87aca97712f496b54b9915a1c72a5ac6d50eba1e2c1e480db11ae2194a5a49d38eba274c64583c9296f185c4c154b58abe13caa59c3d9070d52c63b68668a95f0f244d7549d8eba32a46508ac3293952b6509838f165d52ae17e90ba91e3036c06c88f0a86350c492c54a980260d74a53c4e90ea950c625384c32861528636b861529424722a18c2e5286123662a3853d023e163a45ac8d911692aee1cb8abaa86350c4a52c2e70905526e64a8cc5293631f2a51c0bf0711526e20685c51f6551be2748129251151ae56c946f17dd50c6a4d92e4a4b30eb42314e4382da16344688d0f123e2384721892496d71cb4241482fa912521a1d6c82f0759266e3ae94691335250e2b084f8905f019c4a1818d105e0894009802f00664aec3068d0c928707142d384eb044a250a417c82f16d6114c0c69258a52b50c40ba5259844a0b64009807f24b149361e0924c91df2e1c1e088ee998f1d745c283c1198d496601984d51a192dae0c782c5252a169c0628943805e004a417c453056e017c4a18179031a20bc112801304a22b1c5af83c128d5250e02f8067038a070c2d380c50f465204007894301d60b6443ec083043520be229805f056e111c0bc818d044a004c0178251048600cc68684c50f3e2b6443e882f078227fc1ce8b6a905f1d6ca348b65249a20bc4419259179921f65c38bd10782493443e92598abe4962a50d2a70d85017e033818f058a4a540e185a7018a1d4c02f936907711b0662e86d50d82527e3758c54a4a7103432243ad875a494c2d384eb088e2fbc56c9497056e518ca16549d8daa1bac3604907920e2c5aa4bc25129030894009547d87e641a2a38c4130ce5494e2d384eb24a62b62a37cac3285b1d74a3d5253858a0adc92952ed93620e4c4c7525395861d74223801304a252025b9c38907c50eb615b8179075a1e8c5b98ad90eba518c5f78bf30daa494c5b6528187260e0c5964b7395b22b0c56c82b7088e2dcc3ae94809337)))) (q (q (ReplayFast.packedGroup 6 0x208ca26879f056e2f545378ad70b6e0f1ca34482390421b5c3c5875b10b225f41e389a70b6e2354446882325cd11c65f787a315b21d14238899908a6017c2238be128a6063c975944d0b4e0adc26c8753161a0ee444c830d10c20b4c0078b0b26d2070c0e0804d01a6227c3cd83c709e6153c530489f961a227c40886d7290a16dc1718a64a8a72f84a29950d878e25eaa29c75b288251462db89a6a8831a34a854b0b80ba070c58581c48e8b1d145f7490b8eee04942a0474595b21d14410878b07921d6c2df86d71172222c48548218f3e2f7a3a2cad90f16036c1e485bf0eb62f8436b88b9104221843a2533f866e0cbc044528ba0da5102464c68d239111c623888c92516513499f528ba89a4a2a238c471175d262e015806e88e32324a268471136525f63cf897c90b31e7c4c5447197de232402f84710f1629c436d88591739512e34d866d0e6a4ef48944c0f8726293a525c7750cd12166a25804f181d1d163ad950b06ce1d143be84f288e3017ca24878b0eb6292c1e588d710b2111c571804f07de11c2a24c6db0db229125b9c3cb148508c6a289453289241b422e818f25d6070c04380850026169c0e2907704621d2c45b8b72a9c70f1c52f54c58eea5102a40c0d3296d51b63a585a69193017c464945180225142464d453290106be31c86a904a9017e0d7805f2896063c3d188c9133b538c5d148c98b6e16fc464405f933a114c0d7805f28da5314a71c5bb13415316a3687a3188d51b60d785bf0b6e2674229805f119126d6a3694c5136a16e44df54c58b7617045fc546d8b7a16dc2df89b680d700ac035499d933a06bc9bdd28b267d27264e485c117fd4cfe5c685c113414a2e2de85bf133d06be3cf81ae9c872eb46dfc907158d06be0d78bae996719e49bd48c98f46269a0d7c7a3119206bc5668bd5048a274e1ce8a0a919317b40d788c9048a51b456948c9919226742f681af048a274c4d8949512fd274e3c581af048a1d6c4648ac113a62e6c56b8a150db2036c1e488d710ca4ad45de84e7196615249ac838f166132ce1f784f893a71e2c122875b0ac22b6406d83c913a61b6446b839d073e0e4c43289f711e64ad42798a0909b24a2a417c397156d06be464899d035e2f444d3882f0f161d6c5668bcd19662e4a607c179267d20be36c86d7181d06be5f788c9133a06bc4d8882f0f161d6c5ef8b9b15ae32ce1e488d5161322346df482f8db21b5c60f41af835e23244ce8ad913661e2c3ad8ac101b60f24721882f19661b6446b947f10ca0fd44a1482fa896168c584882ea96f219427c525f8ec62efa721d44b0b46390c92f929f87262cca92fc3550eaa1ddc417c3c901b61e2c3ad8b9d105e2efa584c7750a7a2c242a34e4384521892659c393163d325e55b839713dd2c26092858e835f06bc162899915d928161e480db2989274e1ce8a04933313ac0cb85a6913b126c22e41af856e23244ce8447035e1d7458481af056e23244ce8447113a26641e489a9133e2c3444c888b1b7d227615b84471c86227427381af056e2324560899d088e274c2a4853d0ede1dcc3d1929f24be32cc2b08c96a4bf1d7492f8bd8a53f307c2b08c0e93a72e545ed875d0f161b644c188d70e82219427980db13a522760d7875d056e23244ce8447161206bc464899d1586227292fc6d9296d227615b8447113a390ea428bee96274a7c27c489d835e23244ce84470f462f6c3ae82b70f16274c06d8bb5179a2e54417d2b50db24a7a0d7c79f0f46111c464899d056e2b5c417875b158a2b3c566897f15a62c4c1fa8b0d0ac251a444c889d10c2216427c81af08e12f263b986689583128c22e499d831e169ca2584eb058a11743d18081010a004c03081c5038603ac10d48c9875a513423b482387e626a223bc47729c62b64a8b950d075a52343cf84771192546441191ef175a0f5c48348c98f4652343cf899d06aa0d7412883e3026a041c03f832d04322324175499d8f4652343cf83bd1582066c92f899d018e2f24175901d1c852f263d188c9848a46a472148239586415ca8c91ef03360cb418a83bd0e6a1d4c1a2874d0cea14f42a489b301b60d9c411882510ca2324279873b09ba1dfc5e45519a0ae51bc231808707c5545e1d68477076e0eec1ad835d1582004a8f7c19b23dd5436a86847729c5545646b88732a272f2c7f28bbeaa230d541ec83b6aa1b0eb4a8683bb077a0d54a46917307c60cb439a8675175e2b645f78ac30eb65442a86c4771582066c5d784630986129c56c801117de2b0c3ad950d0e6a19d4a88d50b17c1543e1db81e9033511de1d684532896065c0ca847725db08f40324477875a512c0ca819708a62b649768476a9131a3ca854477a9122ea43ae833525960194175822708ee0edc18a87350cea542c5d2550d8666096aa46c4770e660baa976c3ad08a6512c0ca8ad9032e05e43cf8335259601941758235044e01341db83d728da5234976550b8f16185436b9509a07a18aaa46c78b267e1b5ca464065866a004c03282ea92831e2c30a86d712814b2e19a92cb0111541e23a849b0a06138c231550591de0eb2a7dc49b09a953363b68672946b1a643418a3491df23bca5294cd29f65202a52c8ef29f60b1493580672a025294a705503873e2492a80cfe90a0a53fe0738012a94b1404009818b038949ae477926b07ee) (q (ReplayFast.packedGroup 6 0x417c1dc406580ca2b62468c1f711a106ce1c9839f1221019603281b308c132ce077924891a3305c2d98c82865b12dc2fb41f78b5e16e45c841b38366189c02f80650f4607dc82b89b324a24dbca3d94a5269e5234395832d06661cbc686825b044608a483283ed25ce0d6c3368179030e221c44683b710de23141f1937711a232cc5e78bc5225e2eda9b7c7a324a21b5c3c5844717ae1d5c1cf8a7112620f1c8419514a4a31e8c928526b8d1a15ac31589ef9fee1dfa0d9c7a300be07dc032925103664dbca52926b269e0ccc4f7536f888e4dbaa1fc0ef27ad4dbe3ab878b14e22f5c1e386db119e0e7c43789312106544a0d9c05f135206cc1229494a5db26942d789a6a4d70fdca70525197ae48d62d78bca97830d549bb498384f619ca4a0c01106b6502c1db877507c507de03281f708c11fae3ab925083ef1e8c0fb80650c2a1b5c1e48757088e1fa44c18941056e1ba43f5948d2a1a0ccc3ab9489142d1fae3f4882e83ef019423081a300be07dc3d187e924d61fac5e0839f28fe249ca2984e501c61422895c43b086a10a47c54bc188f2118c1758087010a0ccca1f83ba91df1d441db47eba8f6068c1fb8245047a3fa42848393073a0e7c4fb88f301c6514a3f4c5b50b762f020fbc05f03462f840d9c3f7290e120c2318087010202149258069001a0eea032cbf500ca017c2718999288606cc0fb83f70a1223bc3d1839d073e1fac2dd88e10fd225e23f5c3f7141624943f4c6a901e649a20fbc05f28861e8c56e41b380ca017c3f581b328c2510c3c5845303ee2c243ab88b911820fdc96584e3289a140a0fbc3f72596138c28185492886169c3ab899915a207dc588912b214107de0ca94f525d906ce032805f0fd60fdc96584e30a12034c28185492886169c2298465032a05e43cc86db2a0a51844bd87a314d229948508683117e231446387e91092220c0d981b1072601340fc808f03ee293424188fb26de12c42648a610bee02242e38fd905da48d2a30c05f09c6510c2d38453032a2664a3092ecaa0b114c02f84e30b4e06544cc8a432a0a4bb2965c6190d3618e23f5c05f288626cc02f84e31332169c560875700ca05e43c58ad907924b2c576845d0936129c46b944b0fd6546494d80d303662e740278a70aa330f243c5875711722304a26c54921422fa2965c6d917392bb611e8aec80cb2fd402f944313661e8c03285bb17ad301e3b9875491df510c965406580ca2b645f0882f8eae301c53846798dae513219ac3ed01a61422032c05f2886019419a86790b7626c233cc7a317a90cd6032867908a6017c27185a7032a510c22388ef291a2b5c3ae8bdf13620f2419a40658cf2114c02f84e30b4e06544cc9443105e4b2c03285bb29ea5462032c7a3032a53d4032823513a54b2e3d1897f0b762b32417c67908a6017c27185a7032a266447792cb105d5466032823529294b2e94f92cb06aa545e1eb83b693df0e74506482f88a60194965835b046a0edc4f783d7105d0cd619a89410dd2543639a86752a1519e633c8bf4a8cb51944dd85b913b151962e085bb182919e656c805f0cf24a7a5c9c4a70e692b7656e8b930b82269a56ec5b90b76267a33cc44728862b043ae8b9d158626cc5f085c112821ba4a8586750cf21a3c5f49465142d261e3ba940a9303260456e85c1130d26062dc85bb13015396271803329e553161aa87710ea926fea6285af0b6a26faa62cc3d0b7626f2a5bc3e3076d017e02f8baea79f1b94450534796e64dc292cc3f323922dce9a3888e96232dcc4bf4b09879254321d6c5bf0759273e308863880bf017c5f749438abe0fcc278447781a60d9a02fc79f00bd0eb62d885b7139d017e3d1805f075a11dc2319057094e1184261944b15b22fd458485650f161d6c5e584dd128629c45f483c70c2e1d8446b8ffd10ca0d8c27949438db629c223bc3ad128611dc5fa4ae389ba1b0223bc05f16122f5c23b8b1115c511dea5b8476962313742b0878b088e2e7436c8b1107de12dc42ad25910aa11ba588c3ef0d812b8e02f8bca9287017c584894320ae263457f8b19160a13742b094b708be2b8c24d84a728962c441f793cf214152de02f823d29c9294e1c98a5294a30e4c528548587ea4a62a34c27729894d661e3950a875b0eb402f9358a8830d8c7fe53598eb62c2456c8a7117c22fd4603c3c7288128162d885bd0b6e301a1d6c05f15b2281458483ad17e92c262d885b719050eb623b83ad269e0ccc5924a0597ea2f5c5f085610b6e2f2c5ce84dd07ea13c4584886292872fbc5e1805f0b7e2b649ac81a308ee111c23180870102021426187a30792036c3c585bf03461d6c53886db1172233c502886110de0adc1dd800d06ba01a41de848302f20fb492389431905514e1aa83bd2a22066aa26c6db14cd4d6602f8460a3df035c48743bb833647bc1dd532ba96e223a992c3d925a92c363b8838496170e4c526497d912622f2238c8c5112a191202fcbaf00be227c23889b2913f063c2d388998ea6418242cc75120c111c63d1847090470d543a2c775071111c65e1805f08e216fc56c83c901b61dec3ad8bef14e22f5c3c586db11ae0e4c4328b33256a0d545df874509ce4d643bb932b207120862d187548e8b163c2c284e726de1ddc99544718f4611c2360c75b264911c6238874500be1b04410875b088e) (ReplayFast.packedGroup 6 0x16dc2d78c3eaa8f07049618170aa8b30cc2ac8c44aa87117c3d2953107f64de4a6b80110c3a13b408287552a8653f43bc8225030e088c1db894122e6021ca9ec4130cd906f61fd92ad29ae0fec1ad8225037a0ef4a9e92c302e9550e1fd869b0ef254aa956d37929ae418411c92c3255955060dc821b099211faa9fc47f00ba0222a9dd53b20620d541fd94d7104a06f4112953d076e0dfc0ba553d87f641840dd94d708fe08e485341bd840e06f410581b708fe53e41de84c325a954ee1aa83fb29ae004430e84ed0eaa0d541128239076e0dfc956c173255a4772851c0b1214554e62a68c6aaa6f154c61c55358eca1d845aa55318bc254c43d25533a4960b2ca6b553188be017c240847d00c61cb4a97c6392a5b1874a6b552b904a535a22fd51508bd421607790851442071222fc45f15b1499e89785c524cd5236281948d0a1154561a7950d81f60daa57ccaff0b8a2be2a7fc50901f253faa39d4730ea9541e11c824b1fd153f67f283b903c6070256fc6e715bd2b6e2dc85af15b553e69bc83b8a9af4de4009818b20bd51362b7855912994de61ad94fca55b082c0e380a102dd49469288391073627da928c911071e23ca801c7650ec62c8a5adc1b316b53f960e081c50146086a65fc78d0f163232647d4f9090131e62408c2b814e13525e0cb270722249222fc45f09c6510c0c785ab094a1e742f48c050a06142429280e701f22f025adcb5b12e130161fb845c9783004c412c35b0c3a1d5222fc45f104a24e450883f724a128465088a7f8db21b6c53f4a11955e1b9c6154939aa1a230636d86d5156520965eb875d118220941f683f707fa234449c8c8f1526303464a95070f160f1c3cf84b718c613349ad8553009a4b5c0fa81c70386039c07784ff0a02061c0098953025e187474a94c5021e2d2249cc75d12722f0450883c7156a541c2a98a9094231e341fb83ed11aa215c508855318092f0666595070aa631e249cc3f70eba24e41e38aaf156a29fc2249507096e2f0249cc78d07ee0fb446a88d710ae220c49c8fe51422301665f83f72a0e3012508cc31156a112425b937892730fdc6658c2b2a0e12dc5084825918220944688bcb0eba4ab42a485030a161384077944d12720f1c5488557120124e62a4850309c2136449c856d12a124e62e28557200624e2a26cc790aae25b2956cbc3255a0f1c5578ab5156629fc94784bb08922f065e08a90a55b2f0c3c6875d11ae220c956944c96b70e445ad52ad8eba4ab47f2c78d119e21bc7f28449173951366658cc918564a3c25d8a1198f217142fb48259182117c1b0848114222d142d7878d24a21d7446b8883104a1714956c7a5251e2efa508c063255a3252460ca1111820fb41fb88d1168a2e745e5878b0eba235442b8cbf889212dc2374bc18b8a499c7f248c1a9d628443c5845f2596494446888c1168b0f1c53848c18eba22e44608cb3289a142a508c75d2a46323c55785af078e22e446b88c1110628441fb83fd185615ac25b90a1178232fc6648b4528bd284664785af2a461d7455783c711ae220c45c88c108be54ac6158a11199212ec5e0c5af0ad6535c2fb8693197e17143bf861918f22f04a8a552b8ef649443d24a7994f21b6436d86d514f530a661486d90db629f2614caad0dce30a2956d4ff255a18e40dd90650d560952a94c69d0f1120968358481096217dc2a48503104a142aa8cc77504ee186434f866aa4a341ac240872d0c721d3c3a8925120c1284650886a90c72092ca7f51278eea449aa7fc74f0c3a53fc284550787fa13842b9927b01ce49743b7801306b61d52a82c7710b021e2242cc8590c71525625084d4a55b142c284878725594a3e27085730a0548d65ea8393164d2d161aa869b0c321dd45e087551fd209ec4cdc66f0cd6226e255841288bf117c25293ff0bce1e7604181f120ed117e1b08a7117ae510c82b8bef0f161d740328447078e1b6c3ce94951136117c253946b11a254a244dc3f72a0a18e43c395070a06142c2418825837622623cec06517de2f5c91a86db078e510c3c5875d088e54ac46a879d119e226c412886f13363f94a8c499ba8860194223952d26a611841fb95050c72266c1a383670726034c9478c7c93372d145aa84e10d3e1dcc4cd9526aa5b2d646668c7b0732420c4b7552b8b5e54663618c94a46b1b6c1e3944320ae1e2c3ae84470f4a5254a8c83d7293a51ac91a952991aa233c44d886f2a524d4c6458fe518ed54a66498fe518f5549e81d8254aa0b1d3ca82459b82f2166a945c355251554961fb94f58b0253d2a91c78d191d54862bd951f8d4a40aaa8ec6750f11546e355878895c71e34571550daa1a3322a8cc3550ee24a2a613c4b726b929e653c8c270dce2aaaa86c6e1155d29e636f86e114f152562709494953f543437086dd153d54563b28b56a16f0bd485b550d99621b94555550587ee14243a8861d20be118c060808526de066aa7ac0ef0a1501965f7879f00c953861e38a68a9b70f1c53254a5808e05d2a4ac57329b5320664085b30b5e3052640cc810b72302aa46c0ef0b194a2e94583b6a9130f1c5375487992a16bc655547b8eea18843aa546187c641da052c029014a01a2032c06517e92766a308c810b6a2762a30c5af0b762742a29c7730b19260e3a7874b13054dbe4cd8012a4a306ec284505f877a))) (q (ReplayFast.packedGroup 6 0x226604181e320ed1afe30a86be8bbb16bc4504231831e226411892eb09ce177422e85aa8463063ca5c874b0ea613ac82f83bd001e41b465f82310f3a17a459a808100da0e2445b81c29133063c44c876f25d6139c2ef931306aa4de4031946127464b640e15313a626417a44cc18f11324d4a118c18f046216a2a5cc18f24ca16ac3ce8940a94b1b5c54f54898f1640f49b85449878e4ec4171881111214e8e075806303894d4e0c785ab24ca114c3ce85e8a5572174390528d897a4e8a923d367297148a60c79060a2e7082c05a50878cf64ada237d28d08dd3fce4238444987b223c4258444981f21a44674bf9a0be0ef400884ed26292dae3ac950a968f53643184b378a82150c25485e690b318e4019825488bf02042f4405f80be2b6422f818f10b12c5604284ce96070e5c48843df888e0f7a578c86515e12bfe353933895e31a9c279490781a6426242cc34f20c1117e22f922910b2017c56c4859aa660d3c42c83bc88bf117c5ce44698a9a159c4a6445f88be017c234834f20c221660c5900490af154c2b6893a8d4f034c1b54469960a2bfc232885515e61194523855f10ad017e1b0805e8893421c9f7405f88be1a9c02f818f10b22bc202fcb450d4e2f5c22f8bef160611245fc805f10aa2f2c53c8baf120e2e72224cb0317de304c3ae845f16d629e442a88cf112e2c545a38bcb14f213745f4875d119e225c2348347089111a6467889708d211265ac844916712c5622f8b1502f2215459b4b6b96061a9c5eb845f12722dac1f68bcb0b5e2ebc2af8ae296d748a4a97405f80be1db430c922910b2061ca9c94d716d6088c8b9866a97f3017c3b6845f17f21864a62845f24fd2fe630c92292a9654e4a9994d716d6088c1eb952a8d4f2d143534b47980230fc62a8c5d089311249a94b378f1629e446b8873175e2e745fc8bca966b0ef495583b89157078ca5246a780be2fbc34e86ab0d4e2f5c22f8939175e1e2c3ae85b7114222b45f98a1717d21baca764893912622aa58ac35520c12bc6578927c96071e7c02f4ae78dd6328242cc85907f6554a56dc31d14152a6e18183b6913f32fc0d7c02b0389017e02f889f035d2a5e3c58cca913f063c44f90610ea6294e2d584a508b929463b187b120d1293e1f79068940b139c4cd4647918a22543234855940a2a5a0d7c1af00be117c5668ae710aa2b2c56d8a47158a215e26e8b1510ad21560d7845f158d06be0d7805f10a9241e26e84490abe215e1f784b709e211bc42b886290ab117c4838a0514a6293c1e38ab5078e29442b083c70f32137454d8aaf07de12dc224885495370f1c6074a4f98261d745278c2911ae219454d8c0b0abe0fbc25b84f925ae4d6c06981f5009a071a54dcc310abe0fbc5714a4f95360e4c52786e70db2295a527cb370db6293a54dc393169215841c98ae307de2ce2529c45f120e29d458183c714a62a6a581ccab18262c0c502875d11ae21941c98b35168e0fbc9f74adf897a2b520d7c1af15b1291ea248adf148d2c562248b14835f017c0d7845f18be3204614875d06aa52247f98c3d2a2132fe0e081c5014601b261eccbf11ae21cc61e4ff398521d7465f88d710e60d541de8c3d82f232549238c310892332a5fcc4dd1fe52fde0078400952f2a5c2dc85af17ed2a5e5fc85b3187906be02f81af07da55545a28a0514222a5c5e5856115c5548e39d86c0a59b186496641af835e0e741258a1698271e2ca914a97940a320ca96856515c529d654b86d90db629d254bcc130dce2a5aaaac45f175d06be0d787a4aa5b0fbc60b41afaa5a06bc11c8b24aaa74194a6b5551a9122b5aaa1c56724d154ae3b9866f0cd6415c20891eaa453018c1fd8c8ea0c70c749524b6ba26e095459dc35b076d241e4838c5e96070e4c2b08b3a837b0e4c4fd405f8f4a2dac02f8af120c21d4c3a683fb03792bc63a8861d20bd25162b58ba2837b4de43aa405f8f4a2dac1fd818f030e062c831805f27fe179c043849f095a004c23f87350472251202fc1bd0f4a2dac1fd805f2a561ddca6b82392a81017e3d2845f00be06f45b583fb20c654cc0c38753076e550ca6b8239044648a423f84c3099202241eb954095cf2b9c581855f15e12b9e2b5856515cd2cee2b28b3aa4531d4c3a587a500ba11ec8d492290e6a45cc1c485331169550e0de87a516d60fec3a9874b0a4254e412a82230712550656c953b16620e3c50a553b873a0e4c4fb55398472535a684cd091a1d54c61ce88f2a4d325642af8948a0c71e9431b8b6ba0c621645b580632a660ef43a8835b035d418e22f818f030e418c2f393ff093e11f2831c18b00be120423e80630e5a49a20dec1bd113e063c3ce85e908a654c41fd85ab09d6004c3a99062aa63127c229847caa23089482f52ad873a281a4a0c4a50bd106f62f0845f2a6216143d28941255a178422f87a500be54c42c281bd2a854ab602f83fb06aa54cc1de818b2a7604124a0c94108be54c42c283fb255a550a4a0d53107f654e4a9985e108be1e9402f858506aa54441de89412a7655024a0c45f07f654cc1aa83bd031613b41db83d72a22178402f81c72a76535c4a0847b2342553e20b88b4aa7318dca985537aa72157c2b59536aa9b3f2478485f31fa1552ea6b801109da2092aa2d379076d4fd6a9c855f0ad625249fa8c38aa7355142b29538aa93) (q (ReplayFast.packedGroup 6 0xbac02d80130112063427585a70bbe1f440f781e5273651ca945c72b269d490e30d9325047a091431c80330da64a2c2539359155e1e949c5861b0eda1c143aa801301864e6c06681c50b4e0794921538ba516186c36993250c7200cc122823d26b21e9455784a70e1e020c009818d0b4e17a43b7875501862a347f25359894e116c9c5934f06120d040578013257603040e15325a51618dc99287ad25961e92992c61b0da6129c99287230e1d4cf61cf9530a64b094411e928b0c361b4c25380830dfa0c2499280130f4a1e1c0c684eb0f02169ca0287550bd203242a15325a69e186c22d86d2a5d70e7450949d393a62f52403c221100d252625b8948a51709143d09073a0e648a65928bf4a0e7093c56c4dbf89d6169a2edc5db0256151a64bc76118ed2abe275801292930fbc2ecc55f1f2d08c6a9d8c9684130f1c81f41b380be1e8c5578549036608c410482cb2a150826104835500be4d0c270877726ee03e498994d72a2d0b2e2ac8bbe84632abc11882cb0aca2ea2165c05f29be08c655789492a1a2abc0d98a9f0bb2185416585490412304c1aa875900be1e84aa882310b624cf2165caaf0596537461a8cca85972abc16589498aca2eba165c2cb29ba2ad2165c1b3155e53742a482cb0eb2317c1048c95163216c49ac8689199908261aa805f031e082483983bd0772130499242cba13e24ec2ec4209831e0ef482f820905964baa2ecc5491b7e017c3d0909f06aa15443bb836b251641841ec83d7036e06ec2ec45518aa225226dfc355245115465de8551125d06ce557950b1b7e545402f854903661524a638abc9b7f54cca858aaf0aca36faa9cc5650ade23f2a99c34f2a162abc959952f8aca15bc4a5493b8ab215942b7893a986b15942ac8c348f3b15645cf420980be1e74104860ea4930fcca4452038ee619aa4a4cc390ab62522659ce851a26109c7404b0b8a86480c29e4aaf80be1e8ca97950b1616492454f8cb324f6142c1f69347117e22249b893b1155d4d1e92f877e99672c2ca858cb3268d545e3128187036e06ec98a95170bb154be346950aaa5b1d945ac41b38366531e84180ef041a531c96181c0aa5706cc55e5249a68e542c585805f0afe49229a3d34715b154460c785aa8bb3131c2ec54c781de05c2a2fc07f00fa0f8a35ec6150d794eee8ac82b4a68f5454585512f8cf63302585d50b268e0d3c1aa945f00be1e8ca95934706aa0d3c1a2950b0ef62c2c56c912f2a212c2e58587590d8616c426e93bb26b21a1ca6353bb8c2a1e2c3ac8ad5156e1a1c3b293baaa57542c9a3834f06aa36faa2fd45f15a54d1e9a387a300bd4d1e54f9229175e4d1ca8ec5b117954d1e5f98bef179613749a34bb189ba136c5d8551180be1d4c0c792650b56175422e512f86aa44bc5ad52538dd6494aa86d4dd175908c61188c948bb3183c2ec846308fd542e5fa94dd8f42017a9a3c3f30d124d1aa3fc0810bd54bae02f818f20e6022422985d5289d0ade33b86eb056d131e26384c10111424611290908463063c27392ea80bf017c1188be0905f51fc5674231846220bc1aa834f15fd536e3448ca6905f20bc5eb54b98ee6502aa21c62104e219ba975d3130eee4baa578c033080520be5f7944315e208c42d7882e89ef13dc4fa468f8dae1a3aa21d4db15b12bc6a5c8af1288613843bb9313031e2f2aa5ccaf129722f2aa6bd47b29ad4bae0c794dd25d5510e578823129b6542c3619443031e5372a85caf10462536ca5c86c2a9db2d6c56b54dd8bbe2cd2a5cc4e32971536ea868af0a8931b5ca24529f846e49ae123801295e308c49148c132a922ebc5788bef0eae2d1436b88d5111a232257fd29f15b12bc65d7954924d62bc45f7909f18261d5c36b88b910c22f2c57f893095e32fbc5d78bcb2a9213743cc85610d1a2bc2935cbef0c2a1b5c599876524d552961f18315062219b2a41c777214908c61188bf4a8c3430c95b4b0b9616290a361c6c315954cf645c888b07e618ba578d33d15e2223a15bc6e50eb2542c15b93a311591a3e3479448a7774eec3bf4a858dca1b5c54254498efe22fc9d1c889267922f643488bca6a7536c5665339854a4b662c38788846308c45eb528d990616c4623526780c6071a897c18f27464de2573cae7195143762af928c987b1a4401c8c3d2761423e2b9927a951b15ec3c448998f3e2fca38fc79f151908c644c879f04622fca15bc6150e3e0b7486e86be84631d6402f879f153e0adc3b7823114e22f2c5f785af211e42342bd8ad92a3a4d62847c231179616bc5f78a710eb2017c3cf8a9f056e423c56c868926b1423e498834f211e2ebc1b580d32672218c4469482953f2a7c36a86db0dae2a8215bc05f056e2f827ffc3ed0c5d0ade897908d0eb20adc0bc823118263ffa5a2cb4515b144be15b81790462304c8974fff95b22d147ff512f8eb21e7c9338fff97962efc2d78fff225d499e3cd8bcb12622efc5f98557097a499a15bc2b71133017c5f042b78f3e017ca528899211a08c415b8ad8a0ef03bc5fcc5810a090ade83b83550ee20ef45fc82b701de53d42c081c507da1e240268675289229c283bcb450eb2304c5998bcb177e2fbc1a3876b0b5e137c30a8ffc9133017c5f0879f00be5294830834f1132034c1a28231182641dc56c4899838222647f25077968a1d645e585af29b9) (ReplayFast.packedGroup 6 0xd54354861b0c720fec1fb82392bba004c1eb83d903165594a7e9467082e412c93786fb0e5254fa825d2a108ea4b7482588b4a10b017c257956b0d52186c31c823907f657749bc801301be062c1de81c50382017423c93690df649ba65fd3790026037c0c584e92bb112beab582450f4612ba5adc61928cd12beab5824b0472569cabe956b0d522d6cad38239049612bc30c805f002654040738549197e031c0669085157a1634ae2956f25094216841908503ea4a8ca33c77504ee266a951cbf518261d5c91a8b45142223446009348a10b071c0b68ceb814201b2257d56b0d522d6cad390850472092caff8fe900265404aac80e70a921424aab90830c6a105c65f81792aae017c16b8755095e1d7c95181c703ea56f46408c2918fa33145c5956d163210346759466ab7b2d143ab8c13142223443f588a10d0621fc61295431941555eaab83372b894216ab586a916b62af407793d716b655ac55e90830ef2092c11c8635210912be19b832f095d569eab58b5b04961aa411c861b0c72569c27195bd2af6562ca80801308b256ecaac85011b7e06342f4812701a156f65ad956b2b4e092c11c8abd2a0255ec00980ef2106562c6df818d08b248ac2f481bf00fa01b2ad3c24b047255ecad34b5baad62d6caf892caaa672fa453886832b792d6e3d18b5aa9db573c5c885bd17410eae15c83aaa46b48d45664b5baad657ecafe823929be54ca55ed4ed16b62af2a99d57d2a6557feabe8460abfb55ac35495f295c716c457155fb849655aaaabd2a3038e555c03f95c4abf30a841c147338ea21d241c344af8e661cac25755c580da32fc0e381df0435421684280131fd241f2951c06d25465712afbc12107c157d600e81cf0f81198e3318754abe7186c93e55f184961002af7c1f107c157b6992816cabd71dd4337557ba6f255eaaf4c0410169579e02082b4abcb578417555e38eea3fa4abb557b9fd255ec00955e18df21c0416c487d80fe21f2aefc1df03414b760e381c301824b72aabd39b22ba555aabed57d00255776009818b29f1576608f80d0a8570d54a414c9781be460a497d42b192d13de27b892eaad757645fa425384a655aaaecd5d924512c0e58189f72bb70e644794b0387422c0aaecca1707420e5c498909f1665575ea1981e31669575612a95d38446520a3cec5650f3957462e992b0ab9f16c42d98b8cab9b03bc9a655cb881a31f2ae4c3f709052e1e3c7878b170d2dee3c6878f16f5571e37c86ceab4f562cad1845b044a569aa53c773294d31167fc9202982b305462285b917fd30562db85bd182957169c68734ab8724ec62395c18b7a305aadfc1f10771236630e88d8ab7b3dbc6f482df27ee3d425c9c46108c6130c5c955bbaab24dd2adcca5f0b6e2992adbc49f0bd156d62db85fa940b1d2c50252038cda480c81b4dbf831a36fa9bac4e726e954f6901953cab5b021cad655b386060c243674b1580fa2c52ad8c1e7025d44de30d91372b5f00cc31c5133810644caad6c0810671024e00f8092a7ef089416b48598ea2089c42c414da7ee053409d8d18ab57079c063812cab5307a40d0524180224902ad3c08705a1569605c8112ab47186c36786d30df6116aad0c3c107550af635d82bcab3f03ec284959d8ea60daaacdc389070a56660f6812ea487186c921559782da1632acad565200951fe03e947e91db1d744765593824a520c942933d86220a0227bd33d09ed56464a085aaab1f0c54388556daada2ad2ac6c5151a0923663a4874f11b2004aac5c61b24de1b4c1129562ab130d349ba514fa29e0e0aac3c7230d9d561636d8a3eaa6754cc9f055839a963d742108f60ab03107c6b3557fa01e46dc39a557d89d6063452985df8b4e063400941898bbe06242d3549b8bc2526aabdd50101ce062c06881c102c253f20f9c18707b2081c09081f2aad74014aaf956aaaf31dd4abbd5590ea955d6aaf875496db2db415c8beea89b15aca26554995920e7450452ada55a2b1a946d549251955ce1c4957181961d52ab7c07f00fa0f82ab6cccb05722e2aab5c0e506d555a67dc93ad1f99559e28e8525207555963bb94a6aac71b4c37e82d0aac3039400951378c3644dc369555f86a20d4c009555986ae55628d3c02d234d14b604284148a4314b42908754aabb54e4934555b953a2a4c2e28a90a487490c367555986b2004aaabc7110e695556189828086370bfc18d41bb837206ec0bb55538b72550e25b85faa4d3550c934856d188912be00995552aa612baaaac0130112081c0c281c0aaa71784aa5c18d0b5530065eb8bbf0b8a2f2a4e9c9d3159924ee2db85b91801154649d8550a45348a456c553b830a037c10381beaa6b1ddc27483590ea9526ea4d8caaaa672e741f78baeaa63019c23f5517824a0e0aa86c7530709542e4988bf5073e2b62a6fd4df128b15944a254df98be157c65554d7aa6a1dfa9f0cbf517d22ebc5e593e12141534625c8fd890af157c42b495392a617144a854c798861534634492f95ae28541cd892ea5132cc450a8395125d04ae09592889a9f12dc6174d359a9e0a7414c82931a6951ce06180c50ea94e6e040808504354e2e0f285e8a6b3082ca68532583c60f82945c39b1261059e0e1816703892c965928ad8a487186c36984a7264a18e40198245047a490c37c86fd05021e7c945845b0e56))))) (q (q (q (ReplayFast.packedGroup 6 0x36dc70356978e9a1d44334569584ee0ad28f5d1eb0da14f6e33a842d27b547563b887889adb19046b64db39b664752b49c50108095a4613b866f0ea20e1241ec8db107a4c32b47c4e70b593ffe26c87411ffe1422b46c68d0ec65a2a99dc9af267625e2b45c9ef26e14bb634696568fd31fa497656898baa5a1e16295448bab004c0cb94f888a7114c2ea85a4ad0b186c164835d24aa46641de84a7032e116ab3cd089005e59e2b41c3cb0b762282b40c37322ed2aee1ce8abaa6c3168481644738dc611cc9b08630a187430c314567f8f6600eaad2c1d92b4959f6309932ea9131b5ca44495392a6256a85ac09f216959ee30f86ceacf30b241678258aceb19ccb3a83770ea959de2919036aceb0c449c45673a8e6004ab38c385071207b4ab99377025d59be2d5940d0b4959b698a82d2acd74a64a4c5669801e100ab33c02900dd59963c787eaacc710cc7af566187ee140a0c2c18500252cde2568b36acbf1b7414b92aba55618c2b2ec457289d56fe0f595beacb7139c22d52538d02494aa4bc4e306aa065ca4b56598eee04942a14ceb8afe142a010c02119d5595e464856513dd59569a185712ca700c42815079a45a136c83c5651824a05ca410c8210779593e19b82812b8f187cae3564d818203142d3564b8df248dab24c36f2c8f0bf4135550d8e965432b22c2a304460dec188827eac870c3c16c53d9893a1062750c3f127e136e63ad85bf114136c66d881a9034a36e26d8cdb103563a828ead3d91b25384638691d50e1d381e6cc8e07034e38429ecce0d034e380a8efc08f03564f64102d1df0409590618a870cac7f04fc0a881551a3158f614692a2ac77004407f56398a0205d2b1bc61b2b6645e2b1ad31505a158ce0f483b3243558c632a8280ac5f16440cd562d8c6e5812b15c7f5040558a603e808509a1589e06581349e6f0034201414b829607d46f88f36ac4b123424b8ddaac4718d4b0250b585ea42d49625177839a45dab10c1cd027e45de8bb8110ac3f0bbc194561d804a18e412d5197871e2b32892d197001a4492b0dc22b061609fab0cc0bf21e204b2b0bc30506813f967f281e1038156c606395b0a0ab008c82a4105804604128edc0a9043504c6099813100fa476ab0ac4a30831584e1a6802f06d558460059156ac1f2f5c49881f91365583624c848d0bed582e24c86f6963f2c7c1c98ac4ac1304940ba529d8b8a4a72b03d55929055816019825cac0709ec12a560184ea0222ae9d55f002603841b55593869a574cac955ff8d0e1b74afec75926461ce439b9508abf703ec84c55f18e9e294c2d355e9894a116aaecc7530e9a15027fbc68707e615943188ff7299d573e30f866aab8b1bec36755bd878a2282ad3d4f9018e004aac5ca1715b20e3c599453da47a127429e42c1859a0b0402f558183be02c4877557d8cb21052ab5c255211241baaabc2a3215554fe05681f1220108ce16a82d104661b32a99c0c727c947060ed91c09197232c9ec54218d925082a7ec61b0d9d491e25e86dd248d52f642f8846802f023400b90c4a9371b2422e543f88423e6a72ec37106de39729f0c5bf09f14f3e3a8874907114c9e993877ea75f1994aaa52f7a132096a56bd4bd15ad4b1617a92c4a1af0dcc86b4b1182724bda4dfc06709011af636b86bc8d7f1b5c35f43ad875a26fa584cb0916214dc636b937080a3023c02848b7817e22da868c30121a14c863ac93aea297073c8a5505385e2414a421c6432616210c13552f7839a5692951c7ff0f6e4a8601d800304d1131626286f908b9412e01290929ffb1d649e74c018eb24c82527c5bd149d2f260589122972715fc2824b3786124bda4e7c8b910c213cc360836307da273c7fe48ed80fe020438648d98106021438644af8d9e3fe4339411faad60924ab582450f46047a23dd3731abe56046bd42d782524c620dcc1290711047e08f950a830b5564ab2411f895e55ac354811f07ee50fa08fd56b095e092c354823905ae18e43a78751023e2cdc009411faad61aa416b86390ea21d3c9658239254612bc125801301be11ec0c280d1023a047c2c2841715fe526a0c2c0df2ad61aa431c8c8f0496061406381b911b216140b848d98e921d3c96588ed08fa130c80785e711b12cde06f8dbf031a03442d5811f0236114c2f442d78c6a0b5a476d057206a151a23dc0df0e921d443a785492a6e047c59b818501a1104608e838885af55ac12582390026037c950956b095e092c35482390026037c95182d7038a070423d81f508221614a9b88ed2ab20474a9d817305460e22476c8ed251a2d14609923517de300453886db26911046103801301be0fb4274811f2a762cdc2a493e117264d6420886ff17912e4e19787010e690b5eab584af04961aa411c801301be412c95182d7018e54fc2c29537172605cc0b882ad037211fc80394fd07ba519ca99949aaa7f55ac12582390026033c06683ed29be1d543b993e0a54313ac0c685ab25420712a9dc74b0e9a0342a7ec17302e20a8c15681b929f92e4e06f86a925422e4c0e282ad018e05caa7ec47f038e130c394831726b14a8e257956b0d52186c95192dd87ee18e2951d56b095e412c35482390c3618e41fd958b254211d422a9085002654ec0449359066e57a2842c32f0dfa1cd2825c4af2ad61aa402f861b0c720fdc842858f157a) (ReplayFast.packedGroup 6 0x5ca4b93863f2d855ca63ff904706e6045ab93c2ff06e609aab92c00704d15c8e14487a8a5934b2420a572181560222b75c36d06f65bac6c1571f884e10ac6cb85fd1b315c762958412ae37073c1798884ae33363414b81f5006a02d40bb808b00fe500400a80032d7e18dc9ce8d8904460a9497b827eae2b073c17c807b219e20d40d191a5079e36141d38198addf0be487e56bdadda3672811d6ef1a025af46cc90232e1f10ac6c95023824a121420c81252dde5af40bb8b371b2e3664680970f1b3e124c24c8d951b36408c91e827d1b115c3e32993878882367259bc0730912121c245848d1b2636546cd8d9f2c2a2cdc9c38d8cad7b121409296bd1b2e1224b86c4131b255af624281250242104c6c984952d7a366ab77c1632e19408e09297151b365bbc03b8079023a0db4b878d8f2e32361c1e988330f6a44648115719ae165c5e2158d98ae2b1254b77516f85e20bdc6c6916f1b155c4625096bcae1f04940908485092a125c6cd8d9f0fa217a42fe970eae1b04940af97111b2e5c346c790071b26125cb89d6d7062a367ab88c1252e215c3e092970f02ee02b46cb97118912121c6c990371b295c3e03992e1015e1224243848b091a36346c98d951b36367c9c39614ae1b5c340568176ae1b361c092811d024204dc1b68077090a401c6c9848f092a125c6ca8d9b1b3e0224189830f061236246c58d8d04420a2c82987fd03464f946c253fb852e0a746c693fb1b395c2e0b09142ae1300ec00a97078446004ab82c16b0c0207948ed4327890e027420d84232dfa36446cc8d9b004e48346c696312e0622143f7881320b25bec25e8329064e0a2c16d8d890c6e5b1ab81c1c9039a072c6c18d8502c6149c063812eae0336640b19142adff02ac80d56fd884a367420d8d91241a3634b1895e11b0e027424481d1110a5bf2b18c2ed05de0bc417a8d8b1b12367c11582ab2c615bf6af08d870be607442128d9d013a1fbc82c96fb826e080ab7cc1631b315bde09a8d82adeb088c1518280adaf1254b6b8d9aade70f4c6c756f1800e099ab76c655261d57862138423083634046cc90291b214e869d080468ddf586c181837b0dde5bb46c146ef8fb621e4b0d931f0c7608ac185807d07b207c41a094791b361c4caf086b91b3e126437756efa06e364ab76c36d06720b2493081e903c636146c396eb827e437ab74c3e923de3642b73c7cf22ae21440058450ad7f07240e881cd1b365afc6c156e5910a455c3d9800328015b8eb7082ff0c86125c01291a3015a367420f8429008a36446cc902902c6361c6c1809b039a0dcc87256e1851e0a346ce8d0120a25b7e8d18d96a0a30a2cb628d9d084e3404158802505fe190c21180491b32058c6c18373258a414413556dd88ea2272b6dc09b03a25b42b6cc0ad0fa15b5e244953f1b2d47ce23a8d90863707c431f84a92dae5b44045809f01364b546cb8d871b16181418d8d9527fe07148f956d789521c5c31f828f05e25b4c6c281d3238e360ab69d6d31b1643e440188390de21ae435d8d952dab168482b56d3895207c418692d5076602a42cf8d87039a360c29b923125860dfc02d9634ada31c5c31f828f2d9f0bc48ab87cd2216087c110887905b6362c37892bd20de1ae41d7905e8b9f128c38b863f0dd20a3c17892d51b1643e43ff8803208e20e437886b9158211d46c884391a02401c8ac85cf209a143427381371b06412c1b980b702295b3641c86f4a70f079425486531b3a4e1c91e80891b2e02a421f8d00ad97435c6c153878ca636743328d89051e18ec18a830f0e02363c6c590f92232205c8138d970e364e1a8b2cd8325c64592b64c1f5039a072c6c195339b0a071ca995225a44a3672b62d6c505324b12b63c2a323015b1631e82f50e32122441dc81310761bd2b60c8790de940360f696c1026604b4293800d1b32108c2158d97201a3402b60d6c11a02058c6cc84230852365cb61d1a31b395b060f6842b084e36646cb96bf8a4e127cb5ec5fd0bd15aee180848d0826105428685370a5618ec6cd8d9903ba1bd497f88771145173e6cf80ad200e1274807850d0a6e14ac31d8d9b1b321264b5d8d8f0602077437a88a310ee173c2f685f109aa361c3cf927b02be49a2b5dd1a31b3e07b4056849d25aa362c17d90070a6e366c24c900f0c7614cc8268d9d01120c441838d892a7a3634110861f051e09a440188390de21aec6ca9307018e412a328c7150e2e365c6c6830722f90f9e32183e7092e103a325c6510c95016e02d81c6ad735ae46af84271f2d5ae620d84211ae549a693496b78aca15bc2b5893ead6b4264491c02f020124764918ad8873f2474562839f173524d63738934957f5ab41e18abe9c9f14a428f87549a23344469781431c9d34460ab8d10a22b025488a56b391e2252ab58c53b0ea95abeaac9284ad5b0f1c1e08a5aad5705440a18e48a837506c65756a98172438ab53c4991109573e08d80d0a3df009c0234f1b8df2573a72ece5d1e3526361de81e9076d23c647891ef1319216642c82569e6b3cd447956a58ea21b1ca034f35941607e44bc4df1819a06620a5cdf102963cd28c8c4270836358a7c0cebf1f023a5c78191911bc55a8e2188faaad4349f41ff569f801e1012b4ecd75085a3eb2b4dc4e1180d273e26d89cead33136c2a784f289bb137406b84f29c0f)) (q (ReplayFast.packedGroup 6 0x18ec1b68d9f21be126418087db2e8a21e404b90d0845b361c0f18d8f03be361401b822d0456362c1df83a913fd47f68fe8d9f2743088c9d751fd9a0204f404a81c923665d4c9d0800121c60bd417d91fd1b1a59fc6c553a1aeb200dc0e480952ea643148598d85060207a46c74a4b867a042c286807d01064b1c6c985151b3607c439982232dea406c9d78a4aa58f0214209433d80fa020c9d0403781060a2496380372aae0a249638037067a360cba8c07d0242012a963c28900fa04dc963804b1a014b1ebab833d85120cf46808143006d0cf619e8289258e1964ba3cd9300fa47bc6c8841b2dbd4b1e6ce940b0ddf0a646c6433d851201f404192c6824f125c6cf403781065d7c6ce930f2ebe367468081c900fa020c31d86550cb2367c6c98497006e360c0f681e703c2363c6c28d870602025421087c70f9a364488188790dea1c4c093827f2c36087c6c582bb05b60c7419e8d8c824f09ec09392ce806f5d7c6ce86551b3e19646c984971a025d4401b8d9b03e20794ba38d86806f364c28a8d9f0c760724042807d06da045c3ee8845084e236c2078d971b2a00dc210800921c6364418082f505f611d46c78d8d1b161bbc22e575f853a34029d7c083050219549d78d931b3a5c9c6ce807d23de5d7620f8d90aeb707840aa8d86908321dc420575982a2361c0f081431b055d5e6c181e102a2361a8d9c4970932124c6c9915f9b3659dc6ca50d1a1a23632418c2891062078c0f88d871b3646cc09e97431a0120c614481c91b1e0c048af87cb05560a9c6c38d9d1b1a1c5c04d8371065220c4409515f9a02050c6808d8f0602457c6c381df03ca36146cd849905425d1404b8d8ca2bf457cbaac2a51b3946ce0f88d9b23665d0e24c82ab054e36746c682f50e2e026c9bf87ab065146ce0f88d9b093207a46c280851a020254ba1958d2366364aba9c36d2ea3020c855574f86e2363aba3c28923fb457c6ce8d010106088cba393931b2610846c880330c6e4bda8afd1fd1b3e34048af974d885a364a8fecd012e860a746c783711b1e02540e491fca2bf5d1c1b68d01012a07d4111810b1b1e072433293af263a0a246c6816d21ea24a43d5882b22bd5d2e38b8328ae935594209574783ea042c6c7816d06e22442ba2c0bd03920dc4871574385f60c0417a8d8b1b1e3634b3fd12907b24bc28d9cd050a1a104a819c2ff0c7e455c44280032cfd173e04492d505da0c441838d8b1b12363411091b304d2200c41c8439087e40cc6c88d970d7636542e7900aae83011c680573d83da04d2b9cd1291b195c9e2168d00ad9b0bbc17d8d8d1b3e02cc2509166ad8310946ce540b81560a9c8ee5185815e4612276c3790eaa032c7f484eca7030a9c1558d8d2d8a3672906d20d220b106c6c850a786e2360a814c0a923b91f2eb9e8673815219ccb668d988ce75b046ce8673086a3642339d6c11b3a19cc21d8d968ce75b046ce86730852364a339d0290f96057c6c190a7026e009c2a482891b124e0480790071b1618ec286910521f25ca46c681c90ce645f2814d0a705123624b608d9d1b3e18fcb9c9029004e36643e5813702be360c1b99727087610a43ff8d971b26411c8079007093a1dcca9e850d0e9e1d4408a80b728151f2e01387caae735b046ce8d912e7210d46cc573f855a3632a2dd01d1b19429eb608d9d28b6366421d8d97086a429c6c8510584420bc4b608d9d051e04dc0af8d8306e6099c3ff8829220944f6184913cae7b02a401282a3008d474e8e98116ae7740e46ca51fda3fa43d2b9cc0a92d9b05ac8ac5381895602a49b4830f1b1e02248c282fd0392077c6c18d8506ea4e048fe87daa7034e04286889aad8302a480d51b38c8218fc6c991b31b3d5aee38c96cd0f9d09b61d48182813f367c38c848d013e18ec17680870a1a5aec6c181d9000e36241858d8b2d824c42003c1d906ea43f48899119000e09b2b9bc3112e6b41446c4573384424e74144828d23ba3402b98c2ed060a0c1c6c48d8f04420dd4b97c26d0fb24e02980cd9f00fe123424b84990926365c6c98d9b1b2a148c6cc967b0a46415c93d85d3204a1e7ca6f46738c7614346c482211b32360c9808d8f062a1dcc0ed8d9b06361d3c29786728637360c0ed8d9b03a6361403b863b0a1a08846cc93011b1e0c1c6c683151b3e1dcc04385432076004c06690451b3a0c6c2208d00a6030bb403f81d906ea09b43ff9047022e4c0409b80451a015c160e681cf2def360c1bd8d8eaae30324ab8564f8a1a1454b7b538d86220044066938d0eaa55943b98286a71b02dc008810b03d2143418887490cba0a04143828906da5cbc6c59705022a1f6c3d591b728de1f448eb938d01161c4cb27961f1b195c166c18147027e050c6cc8d871a025c1405491b10a8d5cbe0f48377062208ac1d982d90d8e4dd4ab281a09fdf1f4c7f7836d06f6360c0a181169fdf3fbc7f38d930caa5cb62168d9cae570db41bd93811b05471629b8d9aa0fb12346cb453583e21b242d585ea86630ecc2cf81f109524b5404585351b1a02ac68083310f8b42ec6c443319ff20cc4b0d931f0eea0ddc32f87548a6b0ecc2cf84a903e24b543e28d95206e1684663853503421b2c83e47c5a62e0ecc2cf84a903e24b543e291c51b3151d635c82d88f8b0ecc0a087c503464beca3a92bf001a187cabc56c38a1a) (q (ReplayFast.packedGroup 6 0x367404491cd1b3e18f48a48d8d22ce0cbc6c4866d0526283a8a4cd9d0392473418c9148a39b127c0568037011210a46cc85fd0f96361cb8181c91b260c4c1878d891b1617a4339864121f2143429397291b0510a60e48d93234610a46ce5149815a47741518d931b3e3634856d6e31b1107262548037262e104c2918d990392362432c8d9d0876365c05696010f510cc601b82ed05ea47320e4c4a9082614dc6c1852f0a1a4c5c31d87cb1b0e00dc0e48d97229202649688d9d0c9a194c8228d9f05fe341400383311b0a363c14480250762011cabc90aca5a345240e48d9709521f2c6c380370ce60cc417682f1239b5c846c64331a62e18ec25484130a1a14dc6c181cd1496363c04c93c31a0a362c1988d84a29307246cb87cb1b0e12a420985371b06073428693170c7601e42468d9f280a3674339837323a5292e1ba94172c8d19ce147945a83931f2c6c384a9082614dc6c181cd0a1a4c5c31d8037015a07246cf96d91b1e0dd40448117061e1f6c6c5865ba17e203a0e4c7cb1b0e360c0e697232d850526a028d9c806f05246cb81c9090e36542458d9b0cb6364c01b96771b3100de01b8d890292365c0e4848b1b3607c46c781ef1b060dd40f28d8703d64b4404c85f5028245da0e4c1491b2e02643398d870392363c0f68d83027e07c46cd85f303d24b4401b96811b1107260a48d970132292c3398d870cb6364c01b8d890392021417e807b0fea45246c181ef1b3617cc101971d2eb636628a4c0371b1205246cb809905fa196c6c980070a1a4b1a819c52b1b0519ce0a48d97013200dc6c481c90ce607840f18d011b0652ac6c7409981320274ba24a4b8c76196c2968d928cb705246cb865b11bb109c680465b8cb6360c525816311b9292e0a48d970ce3108c6cc465b8292365c24480371b12072432d8d87013a19c428a8d9b03e207ac6c792d105fa0dd48718137027a340446ec07d22b119c60a48d970cb6361c04e84890ce2363c0f48d8511ba04fc68248dd806e36241788d8d0292365c21384c48ce305246cb865b1b0e122404e84271a0200dc6c4807d05fa001c320901b1b39196e0a48d97091200dc6c4867303be07940f18d011b0a366c6c780990a2a2372262d01d1a0105262628d0128b6131468087cb1b0e026c32d8d9d006e362414781c9010a01f433884d50bda292c09b8149206645246c782030fe6209c1b796490cfe0e928a4c1370bda1f2c6c3809b006e36240f681e91b064b44b405033826e1f2c6c3809b039258ac3ff4a4b80fa13148ac8d008ce31c4c0a4c0371b121314680865b1b3a0a3c3e58d87013600dc6c482f1039201f48ac81370652205c40c90eb22321fd410181491b3617c46cc81631b060dccb788110829307c40a48d8e8cb713148d18d00898b00dc6c486711b1e07b40f4865b1b0636142629047239913162628d9d0ce2363c0f88d9b03c6361c04a8a4b1b2645240e4903300f5452624c94051b3d40ce01b8d8901060bdc1789148949719c46c781e91b0a078c6c3809503e2366c0f68d830cb613146ce80371b12072404184950a2a4f34ac68d8d05ee40cc6c54671898a367401b8d890392021403e82fd0ce2360c0f781e11b36361c04a8a4b286e363439897550fde080c2f684d4aeab07244429753893212546cf96a7a80a364aa1bca4b0ce2360c0f08d87012a07bc6cd84c51b3a00dc6c481c9010a01f41469437040617b426a80371b120bf40e487130e4a3f846cf967fad4e204aa1bca4b0ce2360c0f08d87012a07bc6cd80371b120bf40e487ef0fea221495184950c765d4c6c94a4baeae19c6bac80371b120dd417e81c90ce2292c6c38095217519c601b8d890fb642fc14880371b120dd42628d9d0392020c3389171012e45266c58d8d20670b948a444c5806e362414a84c5012a361c0f081df03c6360c6c28d8f06ea5d6452591310fb6411c00190bf0f6e59fc31d9646898b5d34bac84c48cb7078c0f68d87027a360a262c0371b120a54a1b8d9b098a072404290331b3e11046cc9755007600540018413201e1dcc28f863b0cb61d548ab939d26f20bdcbafcd8d25e2362abaac0371b121ecc3da87d32606363c0f681e91b0647346c244c5806e362414a808500fa01ccbaa8d9f286e366c24a84911b26365421c90391b2211d458a84c509a150de01b8d89039207bc0f881e51b0650dc6c7575580e601e401b8d89039212648d98d9b03de07c48b28d8ea3eb0b6423183a723e950dea1b8d86aea71244b9d5751885a364c332900eae97021403e84d4ae8f026c04b97459b0e1f2c680414983de07ac6c192d102910cf6152972c806f00dc19e955785463402418c2f52e950cf601b9755067a00dc0428083088210b46cc8d930e1219942098d9f0a5620c46c1433d806e09dc19e8d01054a367421f9556acff00ec04c9557885a365c9d0d00f1b25292e0f081df1b06437c6c2433d854600da116c4191b2500de11680371a025d4419e4037845a07846c38151010642ac1168037024223ca116c22d2aae367419e836d0f96361c9d08d9f1b0600dc0e4940b1b1a026c17a8717027e292c08b83290f561f6aaabd7470106088c8fec659050108b66c180831a025d6411691fd1b3211042158d9d2726364a9d7c1431a01434609f8d86845b361c0f18d8f03ca366c0ef8d85010608b4140827f275e) (ReplayFast.packedGroup 6 0x1ec2e68d9b070212242438d931b2a14dc3309614870303240658181018e36140ea82a70566362410a807b006e121404485cd1b3620643ff83cd0022365c8bc80ad1b1a340414683290e260e046c9848f1b2a1c3c31d90f91b161b241e745cd892a364c1c0c661236d085601b808b013202242508d968303031c6c281d5079a0acc6c480c9054e02dc00880371b3e0e0404580990112365c24e849f0936364c6cd8d950c8616543f3850f1b320604451884f2c1645d40fdc6b9079e362a0c0c0991b2e127c6cd849b1b2a165403987e310ee06042e681a30bda07ec10a8d868fcf4c2c4208fdc8703367c0638d8503aa0acc6c482a70fce24343e6807b21fa42fc43b883f0702143487b8d930c86103c0059168a1ef14340638d8503aa14dc2958d9b1b324bfc631d00f1b2d0e060638d85054e07541598d89121a1f3443c8c631b360e0432184171b250e06153960b0d720e02631c2b31b12031c6c281d5121a482c6c986432806280eb708291098a3632486c0c9018e126424b84931b36364c6ca905d2c291f9e6cf80c70c761f9c3b98381121a123424b8d97200e364a486c6b90c76367c6c281d5054e1f3443c86f68703031c6c283cd056636240648011079e362c1b783808fcf18ec6cf80c71b0a07541e682b31b12032c06482a7001a00443aa861f0c320f3c6c5822107521f9c15d82db10164f0c1448258901703240638499091a125c6cd8d971b26417480347e7854e02dc40591030fc61f1c0c18497092616446c990571b290f3e1dc82d88703203c87b87fe8567031c6c280cb01920a9c159836d070204741bd87551b1e0754a3a8d93079e09dc331861f1b3e1f9ca3c84971b160ea448687cd106e4692486d4791b16003401b808b013202240218d97093634046ca93fb0d76280a1e7d4751b260acc09480c71b0a032c01b83cf011602640448d970936127c6ca85ad1b3616548b68c62879f51d46c980c71b0a0acc1bd8d8f03aa032406583810eaa0db415395571b3e24346cb84890f9a20dc0ea82a7002246941e78d8b074e1b1cb21490d818e3614159836d06f6363ca3a8d932aae367c08e8129006e2f242508d87011202b468081511219555e0ea82a7092e1f3441b81d5054e0f4aa55d38111b951d60638d8505660dec6c781d50192032c1c0875502520db4153865f0832121424e8d9701324532159c0cb0192004414382b31b26199e32f86670ea90ace06580c900220a1c13f80c71b0a0a9c15945cb884e365a29ac451067b0e9ca3a42b38cc60acc19e8d008567367c24b840905121f2c15982ab1b0e36346ce81cb01361f343d5883086fb0cf413f42f9884a365a088c0372382044408c8d9b0a1a144c2f48d990c024342153c2ed006e172c1538d9f002214d41be82870e06022432a8d9d05f2364c9e2c425241b365c056972686fb0a9c6cf82f91b26172c29a80b7006e0db41ac837d0c76195432e87030cc63674ab280cb09d6360c2f58d9b209236543648d8b084a52ac6cb437d85f2364c29a82ed00220a04aab930f2e590a9e17c8d930b9614d417680110dd20bd46c6837d246e0a0415382a92e5a34021bec3011b1e0bb401b83e30b960bec6c586cb05ea36341808d8f0dd20be46c9853506fa4c7433493c51a02468c9068d96a78b1084a098d9085f3172c29a82f91b2a591c6cf8301278a363ab23c01125b6199436283592c8d4f16176803705f236542518089278a517ab00c16d15794f1617c8d950946172c17d8d8b0d960d64ba442f98a6a4f141ac82f91b1e0decb0096491b3e0bec17a975eac93360c33292f509d24e3406842f986b2172c29a830105f2367c6c586650d8e591eab292f4ac5702b48bd56018a6a422422396011b3e19948db56018b96003400886e905f649bc6c582c904b94f1622385cb0a6a0bb4008828725b648da2e5c5350b96367c17d82f51b163634172906c8b97172c25084ab095a365c6c9883d9b36109cb7e8d008fcf0d64063837b07711c2e32a96c08b9714d41768011006e02242e582d91b160bbc6c697211a021c2c32a86652e9a3672385c70b066e0a022e5c2ed0a6a00349bc85cb0e22198e32e86628b970e9c29a82ed016e00dc06584eb019e13a46c184631b0a3654388863b0cca364c41e85eb1b3514d60068d8905fa0bc417b8d8f1b1a362cb15937907664f146c482f71b160bf46c7962b076600349bc960105fe367c00880370d8e172c6cd853509d252a429c80d08a6b14d427585ea8b97362417b8d8b05fe367c3648d950d720bf46c7962b076636141d382f11b1a580497c8d8722de365c03c8075016e17cc2ca930d0fce214443d84510b960fac286889b1b2558ae6c4803705fa363c17b92611b1558066c482fd1b1e0bb401b83e105fe367c2538d950956364c1f584ad1b360bdc6c582f11b1a0bf46c78079016e00341d39379076636142ca930d0fce214422886b9278945be17f8d9f006e12848b754abad9a0bdc6c45307894e1b14983543785fe1454321972ea82f123424b8d9722fa364aa02c035016a0c4cba896bca5a3109c6c950c184420264148836f218245c46c2911926065bbc6cd81cf03b2361c6c180c72e16473621e8d98a29312ac01b83092e41443618491228853058488642b385660a9c33642bd85f60af2197d1a3093e02b42148d990bfa13540e48d93006e)))) (q (q (ReplayFast.packedGroup 6 0x1ae435d81fb8b22118c6ca400b8302021c06580c90022002c6c481fb1b260be4333841902520a0a17cc1fb1b26002c6c48181010e09d420a41fb818e36140c0800b1b120c446c7830b1b160ea40ea9747054e125c1e8807a8017060403f800d00160a24146974080175d1c0ea8181010e0a9c0fd8d9b0932002c68082b31b26478cba393c31b160c34a018d8e85674144b718d968017075415390fd107e1f3485f80370566364c321939721ca002c001836d081e42cc286813702650ace0c080870196032482284131b3a14ac136c4411b3107ee0fd848d092e365c2288d9283f75d1c0ea81810196032415387cd217e07ec6c781d50302021c8e38d930c86500a0fdd747010e01fc18696d11b163674110901b272e34040fd8d9283ab0604043807f018e361406580c900ee075c0e581d51b36361c6c787d10f964be41888d9f1a0236346c4828d03f6364c213842d2e3e365c26a872d1b3907ee01b85cf0a6e367482184188303031c6c281fb06fe364c0c081d7238e366a0c0c03703f6022417c8d8725c209b46cf91851b1a1c642468429011606046c782b31b121134b6742f984da367c40582f888a314dc80342f9818e36140e5844d05f236541368d9f085200dc0fd808901160acc6c482a7016e004403d87cd0fc621e49e186f71b161ae48fa444d86fe364c0fd91e286ff0be46ca826d1b3e10a401b81fb0112022c0c08d8f056636240638d8501960a9c32184970a76361c0e587cd0a6a21e4420833d8d721bda17cc26d1b3e10a401b81fb0112022c0c08d8f056636240638d85054e02dc008849305f2364c321853b1b0e072c03d87cd0a6a4f0c3f188791b36362c986833d0ded0be60fd841304da367c249803703f6022404580c71b0a0324153850d20ba366c0eb859500f621dc2e8426d885200dc0fd8089011606046c782b31b12031c6c280cb01920a9c17c86b904da3654228837f09961d5436396a51b160db4094822122e21fec88c9103109a43f415f817d08990dfe01b81811b1e0dfc1f14451806e031c06480cb0302363c17c826d1b2a18ec33084511b2509b636286c904da1d5217cc03703f602240c08d8f01960324ac7870d0c7619843258d931b3a11446ca845d09920be2228c429006e07ec044808b0302363c1598d89018e361415380b7091e11446cd853503961c9e6c3853babc24b8229ad0e506da4032228c1d721ca01ec1b687e307ca0e9c986444d8d72187c22892f507d6364a214c1fb0566362406580c90e22367421490451b2510a601b81fb056636242148d9f2dc23634b9083808853032406581fb056636243888d9d0c961c3c393828b1b1909b61bf940683f706046c782b31b12020413681fb1b26280c6cf919f095a0f3e41e8d9683f709b414482b31b1210a40fd8d8b090a02040638d85054e12a425184ab1b3636546cf81d70b2a1f3c428945d2dd20e061488d0084db0acc6c4842903f6362c1108485018e361406582a7079e364c25484a30956366c2d68d951b3e075c2ca86bb0f9a1f3c8ab8381217e214431f8a2d22e209b46ce82490d562bec1c98c8c879f11346cb800d079d113621481fb1b16121404081811b1e0acc6c480c71b0a0a9c24e919f093e364c6cf8d9b0c86075c9e144298566362406380cb006e026410a8d971b3e127424f849b1b2616b4501844d1a0202546c384292e2d11366c280991b2e126c6ca849f1b36165424e8d9f089a468c336444d8f96361c04d8d8d1b1202646cb849d1b26190c1568a2a83f7031c6c281fb03ae072c6cd8d870952127c6c983e9abc2365a0fdc00d03f6128c24d8d931b2e0f3e040842708463404b7c804483f7031c6c282a7090a0acc6c4807b0fc61f3c42881fb010206046c780b7001a00446ca838105b20e9c9868d9b0952127c6c98d97084e3404806811d00890e066ca8d9f090a0a9c3e788510f9a21e435c926f04da16546cd84a9093e364c6cb864307d61bc425c844c84db12140068451089e0fa423284031b2107ee24280b7002212ac25684a71b26366c6ca8595261a0fac29a4181818e361406482a7016e00441e681d5030208541c087e304da121425584ad094e1f3c6c98d9b1b2a21442ca930d07d60ea40fd845084db0e043f18181042a031c6c281d5079a0acc6c480cb01920a9c008803704da18ec330864b1b26367438888071b160f3c29d86b90d92366c6ca84950b2a5b9a403c1d5054e02dc11083a9278643e40c1848f0ff616446ca910308c61ae415f4711806e0a3c14a8d8d2e42340229dc3cf0d8e1b243aa85ab109d09b601b808907021f8c0c08215018e36140ea83cd0566362406580c9016e0044265853b0e22365440c83cf206a362c2c8826c8e23060429d85cd1b2608540638d85054e07541598d890192032c01b808909961f3c42883eb0e2200dc35c84510b22213c3aa86c7100d213e29c85ea8a77060410a80c71b0a0a9c0ea82b31b12032406580370112132c3e7885107021f8c1e680b70022366c4278d950b2a4c341d48d8b079e1b1c35c875508a20fac6c9853b25e9213e6c288191083169c23148198d721b24403c8071b15132e2658d9b092a12446c98d950fcf4bd498396b0899700dc2e68d930912365c265848f1b29132e38784c9099626243aa85390bd1173629b92f48703060410a80c71b0a075406580c9054e) (q (ReplayFast.packedGroup 6 0x366c6cc87fb01321f846cb93eb03050cf60898d93022a3624321800b1b060cf41b9817e867b002c6c181151b120dcc18fc1131b26125c0058d8303a60a9c08a8d890c8602dc87190e52dc2363401c84c482ff044c6c9800b1b0602dc01b808b013202246cb849f0936366c8248d94822b044c6c9800b1b0602dc0088037022a05fc04580992e8e365c6c6830522ce44348bc82870502126c6cf8d9b06da0aa46ca8d9d0c7a41220bfc17f0016360c18f830b06220c146c58d8f1b1a0dc429d431f863e367c0058d8303a60a9c0bc811502fe01ec82381131b2602dc0088037050e0a041b683592956444c8e080d11b2e14342898d9b09d6366424f85fd0bc50c7e0058d8303a60a9c08a817f00f6411c0898d93016e0044189828706da47046cd84ad022105fe0898d93006e121424b84950912367c6cd8d9706262f248bc8089015a5014680411582f2044c6c9800b002200dc0bf8311063e0cf46c6811504fe0db41ac80d109d613a42658485092a0224a3f8d9a8997002c6c181d3054e02dc87187a7027e5d1208ac1790016044c26582a50229132e3628d9702fe0c440898d93006e195425084cb1b391b160898d9329561c2c6cf433da252002c6c181d3054e05e40bf8311063e044c6c9833d1b2e122403d9047016e00dc1b6972b2dd6438c8e085131b0e04dc6cd8d99015e19a6300821a867b05e40bf83110226002c01b80b3221a04541549152863f18ec0898d930016360c05b8011006e022c04c9747042a02246cb8d8d022a127c24d82a9225a366c6ca836d209105fe00581792a76004418f8d9d02fe5d1c19e417f863e367400581792a7600440bf833d9b1a0aa48968359070d05fe0058d830c76363c18f8d9d0caa367c0fd81131b26125c0e982a70f9a21e429d8d8b02fe0e9c19e947882ff044c6c9800b1b06074c05b82a72226144c6cc85151b36438c09b87c70fc2452c0bf8d870346455229dc1131b26002c6c181d3016e0a9c88985131b3214546cd90e3026e1f1c3f091f10752068c8a591551b0d0c7e6c781790226364c00580370cea0454189831f090a1224265d20d01110c7e005811302f219d408a8313042a360c0e98d93054e02dc01b807b208e07ec8e08d9b095a4f140444115aa765a5c334874f01a1044e08a811303f6363a089c00b1b06044c18f853b1b121b146c281d3054e132c3e688790cb236743328d9f0c7600dc32886f48997132c18f853b1b1209d401b808b0132022424e8d968d8b033406786668ba3002c1b98d82899704540058d8309960be22e7c307061a36346c59747051a4f0a265c4cb1a02044c18f811506da002c6c180110cca1964896961b04fe367c6ce8d8d1b160c4438b97470536363c0ec93110f56587a265c4cb0a7617361518d888a77002c6c183730229132e08a836d0016360c0068011008e01fc13f82f8822704540058d8309965d3c0898d01090a0c7c01b853b01124b5418a93011b3e401c83e453b815a07246cb848b1b35132e0898d010f96361c005813f1b05044e0058d830996050c08944cb890a0c7c08a836d002200dc265807f0a76367414d82951b1a459c6c4453b8cb214d61488d8889970a2401b827f1b120a541468d9d1b1a194ca0b8d9e822701cc03b8485063e18ec0058d83054e02dc209850d0226411c9518d890cca1964228cd9f1b3a11368d9826c8853363c96a8d8a87a3002c6c1803707a10c7e18f841487a347b40598d8f22ce0dd46c4431f822a0db40058d830022021c14382f986e6362208ac1150952366c0058d83090a076c24e8d97013202dc15390e3026e02040068045275d04560058d83054e003401b8413082a143431d831f1b2e045468087cb2c5602b46c38047008a07341448275026e474c6c4411585f2363420984e90a1a10540058d83016e04542918d9b03b6046482381432e8e18ec0058d83054e58f46c486670cca03346cf8d850932341208ac2f91b1a5d1c20a863b082613a4826800b054e36642a092e3022a411cb1e8d890cb24e1a17cc31f1b2e1054209803705f202cc8be910d22d64c0218fc4130016360c18f8d9b0a4636641e8843d1a010f463e581c90282361a18fc099082614340058d83054e02dc0ed848b222504560058d83016e143429192e302290be60058d83016e0be41828307060636246c78d8b08261054286863b063e0dfe3ec880e85f3002c6c182a7016e00dc0449721011602bc6808d87027a073487141fb8016429a0eac667082906063f288372425002e15380b7018e03240658d85030207540058d9f06120c541878d8d1b1e362cba383a905f207ec6c985cd1b361f9c6ca930d0922436a0fdc1810016367c1848d8d0626362414583151b1e0c3c6c591fb0302002c6cf83131b12031c6c283151b1e0c3c6c583a904420c246c6974703aa021c15380b70ff6446488187e121fa0afc0c1848f0d7207ea17cc1810016367c1898d89061e362c11083091b1a5d1c18a8d8f010e031c6c280cb01920a9c31d86610c96364c6ce828f100e2004134400b8302002c6c6830706060c146c78d8b1b120be43fd837f0c760dbc407437f85f21fec0c0800b1b1a0c146c483071b1e0c0c6c5837f1b260dbc88e437f8302021c20a42f9818e36140c0800b1b1a0c1c6c783031b160ea41828d890442075404382a7016e440c3f082bf0306) (ReplayFast.packedGroup 6 0x734159404382fe366c0888183021e04546c281131b26002c6c182a7016e003408c8d8d2316365c03d8289042a361c0e684271a0202ac021813721cd0856088817f1b3604546c281191b1a462c6cb81fb822657846c9407b822205fc6cd81151b0a04646c6918b1b2e044c6c9807b1b12190c0c1810f0016360c1538181039a57846c341198226364c03d8d890c8605fc6cd81110306043c0058d83054e5b840c081cd042a361a088c10f00f636240898d930016360c1538111023207ec6cf8643000e363c183830d1b1a362cb70973721f2365c401884526160f9c6ca900b1b210466043810f00f636240bf8d9b0226364c0058d83016e01c404c97471b2e36341e88309060604646cf8d8b0fb6190c32d41fb821e01ec6c4800b1b060a9c05b825e8223043c03d8d890016360c15380b7022207ec6cf825f862a363c0ec916083f7044408a8d8502fe366c2d08d950b22043c03d8d890226364c0058d83054e190c00388cd1b1e1aec1868d8a8223021c087817f1b36002c6c180b700e20264ba38d971b1a0f4418483030232367c6c587d5109a07ea087c07b1b1205fc6cd81131b26002c6c180370a1a144c6cc810f01325d1c0c18d971b1a021c2fe83d106120c0c2f18d9f1b16190c40793b303f5043e0898d930016360c2898d990a1a05fc6cd81151b0a043c0e68d870222085691e83e88223180403f8087205a06349e4410f8016360c03d8d8906e6044c6c9800b1b06144c6cc850d02fe366c15380b7021e367c19e90d121c5043e087807b1b1205fc6cd81151b0a044c6c9800b1b060a9c05b864321c6439409b96e11b1a462c6cb842720b63402087c10f1b1a01fc03d8d890016360c15380b7001a43f48719119026e04446cf830f1b1645c4144828d00863402088c1131b260a9c32196e104d5043e03d8d890226364c15383090606367c6c5864304be203a03dc17f1b3601ec1858d8b0626367c15383051b1a5d1c0058d830622363c0ec87cf10a207ec44287ef0f9a20dc04380b7006e04446c382b303b214342f185ed0406043c1e941fb822a36140898d930b2216848ba8d94822301ec1858d8b054e0c146c697470016360c1888d8f03b21f3c42883131b3e021c0bf8d9b022a36140898d93022214342898d990c020c7c8168d950b2245d2088c7cb1a0201ec1828d8d2e8e002c6c183111b1e076403f817f1b360a9c05b803721ce04dc33492e280f705fc6cd81151b0a033c066800b1b060a9c05b8011006e060c03d81111b3e198c256828701120db488981d91b1e4e341bf947e822307ec08981111b2501ee0fd81131b2601ec6cf8111879e237203dc00b1b060854086810f02fe366c0c181131b260a9c05b84ad00f6411c088421583f605fc6cd8183022a361406780cd0016360c15380b70022085468087cb1b0e07341e78d9f0cc60a1c1b690e2879f04546c280cf0226364c0068011270209fc14095790c9e3674a0596c51b190dfe0cb83e0842b08540fd433d895a48aa18fc4a526c1085608992d083f705fc6cd8183022a36140898d930016360c15380b7002200dc6cb923d093e361c04481cd015a340409e81fb0a1a144c6cc85fd0bc616442d08d9507d61f1c3e4884d0036112c9068d9108ca48920fdc00b1b060a9c05b90e6830700dc04580990112127c6cb417f830636240bf836d03f65d1cb9c41fb822a36140fd817f06da00440c18d8906220a1c06780cd0cc6367c31d827f0016360c0ed81131b26145415380b721ce1f3ca5588451b2e236c6ca813f2b02361a0bfc1831b1207ec188800b1b06076c0898d930a2a0a9c05b91130226364c0089747042a05fc6c6833d1b3d07ee0c18d890226364c00880371b1e07ec18f808b01325d1c6cb8d8d221a0c146cf817f067b18f431d8d9d05520a0218fcd8f0226364c05b800b1b0607ec0ed8515054e444a0c1c5d1030636340898d93063e367c321833d0016360c0ed8515054e02dc0bf9112867b044c6c9800b1b0602dc18183071b16363c1ba837f23810c7e0c18d8d0016360c0ed81131b26145408a8d85054e02dc01b8309042a439c889831f026e0db41ba8d871b1e02bc1ed818b04250c7e0c18d8d061208540058d8303b6044c6c98515054e02dc15941838016360c0ed81131b26145415380b72e8e060c68087cb1b0e0ace09f90e683a7190cb70818083075d1c0058d83054e076c85d4181a48a5844207411583020acc6cf81151b12002c6c181d3054e00dc184821503065c8485d8d0083070acc6cf81131b2612b425083ce8303002c6c181151b120dcc6c68181022a36240898d930016360c01b81831b1e0c7c24284892dae02249708d011176361a18fcd8d2e8e0acc6cf800b1b06074c0898d93054e02dc01b91130a1a14542898d9b1b3212b42ff85e883070604ba381151b12002c6c181d3054e45340898d930016360c01b8485091202246cb80ad25c234049e88d8683035d1c1598d9f022a362400581792a76360c0e981131b2602dc01b8087062a0c3c6c78d8b06ea0ea40c0853b0306125424485911b36365c2f5912109d2447a159c1151b12002c6c181d30226364c1538643092e0cf42628d8d2e8e0acc18f8d0106ea173c6c744c5867a021c0898d93022a3624321800b1b06074c05b803706060c1c6c58d8f04425cc41d48375286e1434289911d063e))) (q (ReplayFast.packedGroup 6 0x1ffc0d18835042a0662100c2dd1b2e02b4ba382890f96361c00580371b260c9c18f83291b3e12840448313061e0c546c48d8b1b1e088487c81cf273a1ffc24784950fea36546cd820103464f948c98d848653364c16e8d97054642b218fc2dd1b2e364c0048d9d0bda0c7c09b917f2eb90c9e05680091b3a00dc320863d1b12367c1899122863f364c18f8d8305ba365c1448327092a0cbc6cd43278f96361c1938d8f05e602b4ba380091b3a5c6c40982e110621c4ca4a8d9e864f02b40048d9d233e367c31e871705ea125c41d82e0863f5d1c18f82a31b1e1f2c6c381cd051200246ce8d890c82500c2058a4a863f1f2c6c381cd05ba365cba382890012367418f8d8922de19041b996e32e26439218fc037015a0a243e58d87062254fc0448d9b09425d0c6cf42dd8b9a00246ce800b006e0b746c184251b264e6421d8d9885c35d1c19442dd8012367416e84251b250b763e58d87039a0bc40048d9d0e365d1c14482dd1b324444243848b22bd0b76004843b1b39002615882dd1b3e5a9c3e58d87063e360c09f9059203a3634b18831f1b061f2c6c381cd2346365c04c8489110a1fbc00485151b36143416e8d9f064e365425380372df617b42f440098f96361c18f8d832346365c04c901d1b1a58c424481cd248a4f8c876841b00120db46c8840f23de18ec03f828505f10b7680e8d8d2346365c1d18d930ce2364c8d18d9705c23624b7082dc8747468c6cb848d203a3634b1880990f96361c18f8d83039a04fc0e48d9b0be643341bf431f863e5b7a1bfd74704050cf63e58d8703a2366cb81832f02aa366218fc33d0f96361c18f81d11b3614dc6c983272d92365219ec00b006e04bc8d18d970f960cf46c98d87064e365418f8d8703a2072ca998d9a867b04dc3e58d870392366c0e8831f200e365a18fc31f2dfe363218fc31f2c621f2c6c38099067a364c1bf81370392080c6cd87ef09160e8c81b93051b290e8e3e58d87026e080c3f788750392485c6cd437f9b0e02640058037025e14ac29b8d991b36055424590ca867b108c6cc816320b10c7e3e58d87001617cc2fa97011b350c2e012801285c3441400580272e0d0b766c997350f96361c17a848901324e0496287ab05ba058c6c181cd0f990b769ca9104856707446c342a783b60774b7b425fa582473210ac3a7247107ee6c58d8d0566363c1538d8d0566363c0a8970503ea0db4ba38035001600dc10a971504ee09cc0fd891b12520ea46c28199034607f43f987f7104e1eac12f83a485670bbc0a8970506da5d1c005837b1b061e9cb84848506da00dc3d987b70fa61fd408b82030a1a17b42e385e91b3509b613b8d8d02a207d401a826d0566363c1bd816d12510ace13b8d8d04da09bc139829702a25c140fa803505e60a9c168892905b605b481190e884db09bc1398277052e05441b6826d1b1e0bcc15382d105b6465440b8827261e0e943418d9c854f05441b6974700160e9c91c88330f6a5c22136c29702a25c141b6974700160dec6c190f50f5620ac1d2825f1b165c243d987b70fa61fd486f911527da361212fc63b2e8e587c33f930f1b3908566c6829703ea0db4ba38035001600dcb8a88f303f7408c0b641839b0607648b2411988564e8208ac1151b1a367439284b1006e046497080ad1b0e34040c18d8903f6097c6c182151b1609b415381d11b36149cb8842a786da0bc414b81512e8e1ba46688cd3054e364400d9401222e1edc3dc87f510521eac10183a306460ca42dd83c90dc24cc2153c225052b002c967426d9b1a361c6808d8904be360c17882972e8e002c01b812d244204d46cd852b0af65d4c0e88d932dca18ec2108294842b04546c684b11b3a04649708d87015a340439281831b12097c6c181fb05e20a5c0a89747001600dc10a826d06da488409a8d9b0af65d4c0e890b32dca006c31d82959b2218dc357426d822a3634178829702a25d1c37484b119a2334c8b890190ffe44643fa881706460b8416e93312d7e07f42dd820284bf0dcc45d4215801600dc8a1812d1b360db4ba981d1223507ee08c80ad1b3212843928d0100fe1c3c329970e830701fcb764119823236648d18d0108565a9a08cc725094213546c69747006e17f43048d9b1b0e5d4c0e881191b120a2c0448315061e363c6c5836f22a25bba0bfd6cb1a01046601b83130111045601b807a80e33404ba68d012e8e36341828d89052a0c246cf863f0606362c87c87ff10ee20d41838d8f012a361c038811502c209b208ac00b006e04bc096850d0a6e0db46cd93831fba1ff41d38591021d01c66c197471b1a0c146c482950612367c31f83071b1e02646cb80710286292c28690068227044c2108d9282270c1401b91fd1b3a502c6808111a2fa10fc6cb410f8342361205bc1d1260901ee059910c80e700dc039830922f101ce6c38d011b1a010c2428037011201cca028d8880e701cc03b80792175010e18983151b124f446c7400b806e002c6c181131b2604546c28043090a125c24a848f0912367c6cd8d951b2e168422d901127fe361c2fe84c71b320c4c1848315028236246c68d8f065e4f446804043822a36140058d83054e02dc01b817f1b36043c08880431b3e12b4044807b1b2e4b848c580ad1b0e3634680813d27c501ee088817f1b36060c087800b1b060a9c05b81fb1b0e) (q (ReplayFast.packedGroup 6 0x360c24280051b26012c0048d01006e46cc6cf810d1b36122c2488d971b2a43bc81c80430e02463c6c3410d800a51146c9407b800a364c0048d01001600dc086807b025d04360028d93001234040058037204604d403dc52b0a6e36646cd848b0932365c6cf8441022900160058037000a01dc0bf81d30a1a04bc8118134800b0024680800b006e10ac6cc82a9000a0db403d8d83026a04b429381610566366a03dc00500e20be2002c2a904ce365c0048d01009601c46c482f1051a0a3c21681151b3e10846c8826b100620e4002807b1086365424d96dd01321ae4900407b826e002c01b850d021a01ea002c0711b12099c6cb828f00123404025828d05e209ac3fc87b3100620e442282a92e8e10b408a8d9f08563664005803700760014b5f840f1b0e143415d8d8303b6366c81387130de90aee0b0812e855301c46c482671b2e0a3c02582f1001234041469747001600dc0bf81d30a1a04d41b690e4851f190c15441d383a6123c24a8d95051e366a0e9c2671b2e012c0388d8905e20024680828d2e8e06040e982a98c8204546cf428f84ce365c24f80091a021084b8f91f3099d05fe02580711b1200240bf407b825e360a038c28f1b2e01c403d80872afa0a3c6cb8009012a3402153c25f1b350a3e1478d9d04460024680800b08724b3c6c8428f851e0a9c6c9428f854a0aa41478223006618dc97b943a855300241768d00851f01ec13c828e852b0264ae396dc851f00246808421052a364203dc03700f6365c8778d9505520a3c6c942a980f6365c01b917a854f1964807428f80f6365c01b828f2202366a147c07b1b2e012c0048d01001600dc216842b1b3a04546cc8d9f051e0a9c0e881db1b0e360c0b0812c851f0bd41f5848f2e8e002c01b90fd0f9a20fc41b828f11b6103c6c1964f06f60db4b79428f8c764c3a03dc0091a0201ec04ac43f1b3901ee9c9807184ce364a025cd8d0096367404a80711b12196498e407180123404148828f1b2e363403880091a0200dc1548d8b21f21fec881807b01120c241838d9f1b1e1234860407b844201ec6c68095010e128c2558d951b3e451c15e42a9851e365c6c6804b1b3a002468094130866364203dcd8d009601ea147cd8d0096367415780370096367404a849d22ce36248b58d8b04421cc408a8d9f00e20d0419d830705b6363c14787fb0ffe440c43b82bd057636546c290370a1a40e46cf864d2cf64b4cb6a85911fba366a147c00905c2340204ac04b1b3a0a3c39880951b120aa4b0b42ed8842364204cc47509a102566c9804b051e367439880990012340417680951b0e0024680842b09aa18246cc42ed80960a3c08a8d9f05fe364c24b8d9d0e62026403880091a02002c01b8111085613546cc971f0c12366c6c381d121ca06041b6964e85c30a4487c428f9b26365c133c00911b9085618193a6822300241c04099809601ec04380991b3901ee1578d9c80e3012c6ce82af00e2362431d804b1b3a44f46cf86431b26318c0258d9d00f60c0c04cc72f068101ee04c804b1b3a44f46cf80711b12190c6c9863b2072365424982ff001234046c58221082a105c98b95ad1b360b6c15e843d101a36649bf903280e318ec98e404b809618ec133804b006e18fc3208d9f1b260c248d8404b8012340414e807b1b3e19d40048037051e012c6c4866d042a45ac0448d8b00e20c1c87c8d8f2232002468084411b3251148d993031b35012e088804b1b250b7609b812c822300246808305006e0442117c22f05010a3e0048d01042a1054ba642158012340401b8087085a04446c9407b8012340401b807b0612365c10a808884cf4c746c4421589564b42100cd910393088c967404bae4e0026100804b1b260024b60404b8392012c8db8d9e839747146c141c9801236740258d9f22923634005863b0cca3624178828f042a012c6cf91491b1a00246ce86651b120a3c17881cb015a365c38d82e0809707240048d9d009618ec31f863d1b124b246c9404b809608066cb81c90f51012e0258d9300123674b62945a8097012c04081cb83924772025c0091b3a012c377804b0012367401b80ab22ce19cc6c4404b806e072c6c4804b1b1a02ac8b3404b8396362411187cb1b0e08046cd82dd1b1e073c0258d97091a099a025c1c9015a012c09b832e85bb07243e58d87062254fc13f8d972e0a123485a42018012367438b83310f96361c01b849903a208046c78311011202b4133d0b51b2d080624c883b1fc1072e0048d9d06621f2c6c381cb1b3608046c782dd1b1a1c5c1338fe085bb072c6cd87cb1b0e074424c8331006e02ac8b58d8b21f24f0c3ff8803013221dc41c8d970dea1c4c26a85ed242e401a100c499001236743e58d87006e5b6c6c683072e41072e0048d9d06621f2c6c38037040201dc0e781cb1b1e361432896d2840300246ce83310402363438b82e104cf002c10ac817223209a410f830a84030cc401b80ab22d65c846c583071b1e0dbc87c87ff106a1fec42680ab0392002c01b87fd07aa36141d381a10b2216846ca84932dd2456a0e4d73f051200246ce80372e8e0b746cb80ad0402127404482ed042a367c8ac8137067a0724418967f1b3508563e58d8705ba365c05680370402127404483151b1e073c1898d89061e362c11082ed0512002c8ac813706de464c13390531b0a) (ReplayFast.packedGroup 6 0x403c803863b0a1a58f482388c2821b0024680810d0006027c6c9800500fe088c9c992db08a100de01b80028223000c03b80431b06001404580091a0202cc6cb810f821e1f12086c003013e364c03b80431b060014045808100fe0024680836d021a3624088848d1b3e044c0578d87027a431c38881488227000c1b6810d1b1204442458d9b0962027c6c980770086360c002808b001234046c680b5051a2cdc863852325c504460218d83000a00246808d9725c202cc6c388bb1b19043e04f8d9300123404245848d1b36367c332825e821b027c6c980050012340401b810d054209dc0878d8725c2122c153410f8012340413681fa821b001403f809f1b264e4c6ce8223001234041408665089a367a04fc0431b0600140048489092e12546cb92e100e7367c0398d9a806f088c002807f001234041448281006e363414d8d9d272619540938d92806f001403f80370166505c6cb8d9f091219946c9407184460a240048d0100164b3c14b8d9102263632001c0091a02002c0018d8900e20a2414b8d8d044601ee0e481131b2101c60218d83001234040a1807080970014970800900963402038c07b00063624002808b0012340403890b28007002468080431b06050c001807b800a010c6c181cd1b0e4b840ed8d9b00123404af0843d1b2651146cc400380f6363408880431b06001404580810012340487e90b3279a4464001850d04d2103431d822c80f7010c6c180050116002468080af1b0e073485d4071802a088c00580128097002c21982008087001402180b31b2e012c0048d01087a366429592d08087012c0388d930a5636646c680431b120bc40048d01051a0014045843d1b2e4b8403d8d8702321fd40a9863b254501ee02580711b2614dc6cd852b1b3236340048d01000a02c46c3815303a217c41bf4071801234046c680431b12012c28680711b36149cb8b407185e20024680828d000a125403881d10e4d01c6002808b0012340403d818080873634002808b001234040058297013e364c02187b32e1205443934043813e364c0048d011b1a010cb968037001604b41bd8d8f05e60de40258777021a193c03887550a62366a086c00500fe4c3a04fc0370016010c096837900960014040853303a9010e02580050012340404f8d930a56366421e8042813f012c092800500fe0024680822306f901c624a800501160024680842725c20acc442404b80123404005804b1b2601c46c48223259e0bb2038c04b1b260024680807100f70a3c2e5407180e2363417880091a020a340258d93001600dc09a812f20460db4002842104d610b46c884270ff2367497087b32e32361a038c04b1b2600140048d010166172a025c0050102104a021d2e102ed001e2aa8561173d00160048d01001600dc0028d93000e365c021804b0952366c0e881db1b0e360c03882bb239901c602180051b26012c2548d9b03b6027c6c1404b80960014b86404b800e365c0028d930012340403d80091a0201c46c480071b2e00dc0028d930096363c96a8d8b021a10cc6c880431b06076c6cd852f0a460224019831a821b001420a8d92813f001c6cb80051b260024680807b8a564732025c043000a364c0ec81dd0395010e03d8d8b000e365c0028d93009600dc021841525aa02242098d8f061e027a021c0071b2e010c0028d930012340402580711b120a34ba384ab1b3e1c6408784170c760434b678d8e821f143402580711b120bc4ba380091a02010c0028d930f9e20e443d828d000e365c2558d9f0e32442c16d84a91b36021c03d8d8b25fe1bcc6cc86b90a3e14a4b36407b800e365c02180051b26012c0388d8905e20024680828d2e8e4f0c988863b10f240e48db8d951b3e1aec8e84007808600146c9804b00e2362417880091a020a34ba38037093a001c044830f1b1601ec0bf93c280f7001c0028d93093a00dc044831500f5001e0028d93093a478c0038d951b3e00146c9849d006e060c03d92d51b161aec0388d890442010c02582f100123404146800b21f21fec4019103109a20e415f86f1074e1c4c2688465089e16440be810e830700146c9849d0086012c0388d8905e20024680828d2e8e00dc0c193c3021a10a20c1c0051b2605fe31d900e821b010c02580711b120bc40048d01051a5d1c005803722ae4394001836d06ea42cc16e8d8280f7363c24e803703b207740e78d831b36361c29b86050bd1001e0028d93207218ec0388037000a364c877804b063201ec18b8d8f093a010c6c482f12e8e002c81b904d0a1a001c6c18533262a004c00a807b1b1e00146c990370086012cba380711b120bc428680071b0614dc6cd81dd0a5636640048d01051a42cc00481571a0101ee0028d93093a010c0048d01009601c46c49747006e4b546c59007207218ec14a97331b2210dc6cc852b2cee360c0ed8d9a808700146c980431b2e05fc0e98d9f09265cea021c10d1b36012c0388d8905e25d1c0048d01051a01ec02181831b1e12343e88d9e83a700dc0028d9302fe367c2498d9521de121402580711b120bc4ba380091a020a3403d80430306363c96a9301206d05fe0868d9b009601c46c482f12e8e0024680828d00f6010c0c187d11b1d043602580711b120bc4ba380091a020a3403d80430306363c01b848b093212446cb8d9f1b2a0c54877404380f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20d61ee93791669037600e809105be02ee05d81a901b920ce1a690990eaa13fc20248318066088c12d961b21324b3c0748404905302cc26a48278b7a0fd499581d28b3f167ca06850490331d343a8866a902711fc9fc847c901f019c647480d901a307c3738aa2901b1b943718a7c90171b943718a5c900f153483494bd0885200e33d86131d4120061ac91828fff067c0ce94c9019e02143fec4150a8d1fee3ac94888fef1a2492347f58e3e027a3f9d5590026188c9bb45978d1a1b8c2cb412b882a04aa3f3c8f12d66272c06a8af28fcb1d443a7812901a11f8e98b93b48fc32ccc1cb8a168fb71c1491b469592f21a544d747d5aab21f523ecc2350486004a3eac777217a5aba3e9c08d266505f60be893d01b6240a17fc5bb05fd1f2e6dc887f0eb60fbc25b855f065217ec0d5935a8f931f2476b87171e091f2638d87151db91f1e3ad875d158d1f164ce87b98b7e51423dbca1315aa0e6c496453f89ce14fc2d247ab97ba1b5c5f547a98f52257c36b896a8f531b7436a895c8f4f2c7c5cd453f89ce4ac4918853e8e8f3f9c143831329f91cc699a83668e5f2b3c493839b1419149e293923125611c9e64d856d12c5145e3b184df0b8a1dfc45e85168e4b303425b8c828e3f038c07980128a6b1b8c29a44dd8b621372388c5b712851c2e21291908def079490246f38e9e28120d9c6270365123e2478d0a8de30b9c84846ef804a5b1a363c2db157d0aee0f082ba8d8b056c82a46bb8452588a33fc15b2c3119ce25394208ce31dec497466989c259520f3c1e7217119963ad8746892b1254ac6465b86b255ca329c76d28e1194600691ac8bb71ddc2ed464986ae51ea322c68d1469182681b900708fd181601790928407073409f82028133126c04c4601861e1b2492545fd8e9650d2089c1132d7210ac211841d1ab9044e08985fd086e10bc6b245fd9f1610f46ac411382263e322fbc5b907ea1584b3545e381ea027a2cbc75711721fac445873926d50f7e2fb83df0b2d025630980950cee53640e945d18fd61dfc39e937c845b1b7c11645cf8ede1e222e6c5b721b9172e3ad92628b8f589c8f385048a7703bc0bb45378afe420229ac5bd290905fe3ad817e8a63105c7da452f8eea5a42294c6130cf61912089c1131f5513461f48fe7076d132e06d93e0898b2a742d78a9289772b54597839317e1129657f8bf48923331466686eb1995121636b86e514d511c6ae980f1213111be5d780db13650d7e064835e8063115cb3784eb020200c4014936288d31b4c3668451861e1c3a227c85708d224fc2ad8c32889b00c4b49421b815e086a225c543017e2c2a214c76f1519102e0c7905e845f0e1c1c48311045d0fa6188828682f705ec957929c87cf0d34aca43db824a060caac95d487ab4264078918087a71c7c54743d18dca222440f94c10c550f3e2db855f07e650b21d3c01b0cd50e8e15c924c812b152c04a4381a42a1b4a1bfc3f307e22ff2196c5b906590df62068fb8867b16bc2a985c522c50cc636b9248865f25ec1e1899686531d6c589431f88ce3a0a185c30b063e2872193c00f0022040218fc3ef14310c6e07b80e528110c5e018840486170fcc50c402d805a101217fc78f2b7906be01781ae85f322e439e862885ef031400942ed8ab2103423890a085c303d428282dd89ca4a7a15fc34d130d0af6060819a856713ac80242a98ee609dc85281250ea61d440c195788537509414d868d0d0632b214dd425053632da153c5b9096e11bcaa1429b8c4e5094897429580ee1a344f7428f8dba3fda136c5610fd509ae311804284d305a49e342678022003412c425f804a0122116c4bb0e390806270946683f7592cae39015273d077609083552965075637e91e883a70fd49f841cb87f214220dac34d250a09340948012830700bc012817283030d34a41417f8b7e035c931417d82ae26f406a8ae482af035c06c8984829f171463d414d810e1b3c2314149829239440a18d308293054409f8d1a824f103432441198b821faa08ac0830501044eb5c84331acd044666a8cd70369043eb1f8d10821b0fb4b45409f8aea49ea03dc35500f502761f68630812b136c1fa85bd09e101ee93295112b7e250203bc68d0c6101ce0f885e880e30b24369404b8026188c167804388ae1b4a01dc47d090200de053806880371d443a48384801705340a38157029d002604e9208800b1c1c38784a70da5000e23c8a20800300ec0048d01006e0004002800b1b1a02d417a80031b3e364c21681148017006c6c480091a02002c11182a100f5006e01b800100160bf417b8d8f1b16006c6c281c725f5006e0218d8306e6000417b8d8b000a45bc6cb82f11b1a00ec0048d01006e361c09e808b218a006c6c89413012900ee0048d0100e214d201bc001000a02bc6c682f100963622001c00105e6363c1778d8b05ea367c1788d8900ea010c6c18005011602040048d010016199420c81430a1a5c247f787b28003010c6c1800501160024680800300ee00dc000810f25c100de0888d8d0012340414680371b11000600180090222001405a803b1b2a361c04f8d930086360c680810d1b1200043d987d30ff240dc81c850d0c765c94461403b8086360c0048493092201ca000cd87021a36240218d830012340409e8111000a02d46c68003013e364c045803b0002) (ReplayFast.packedGroup 6 0x193c3ba80ad011602048d483772cea261c0c284d91fd216142f6848308b60c7c6168bfd181212fc601876308364fbc2e48768822f03741518025008e01fcb7a864f0446215c3ba90291392097a06ec2a3004a011c03f96f50c9e088c42b877504be04dc056808b010201f480e9029235259140ad816306f2049497b89870c6e4b2c2f5860f01ba0bec1b082ef1bc2045c6f543618c1e391408b8e3e85f7183c77f81171e150bbe0d582ef1fa63e1c7e5848b219d0bbe3078497022e433c7bf41178e322f4c20d92fc81bb3dc476c8dcf1ed23d64715848d1219024e80e82a304be024c73681631ec5024e1518025008e01fcb7a825f0446215c49f864f0eea04dc8d4809305b644d403c8361069a427c4c3811702b6058ca648e391bba3d2406e8eb6822f369416f8e62812701d41518025008e02b4045902904be46a40498e8d1d22392c6d28e8b02d21c646fb805110361f0a049c2a304be04dc81491a92c8a056c0b18e391bba3df477b81ab2be901d61518025008e01fcb7a825f0446215c49f864f06da407481491a900ea28b403c82db01260bbc08b964502c63df41798f6285df07fc17a8ddf1f6e3bf491d81691c7907fe7b18ed51b9605a44ae409385460094023807f2dea097c1118857127e193c3ba80ad010201f481481ff0d3a556404941ff844624f208bce9105ea39b2049c549130e1d540c2840e80eb0a8c012804700fe5bd412f822310ae24fc32780750dde024c03c94fd022e07fa03cc02504460a8c42b804700fe5bd43ba9135069a261c12f909f00fa3fe403c87551fda0ee20ffd01d0546097c1f5884502c607fa049c02504460a8c023807f2dea097c42b893f0c9e1dd403a9135069a261c84f86ef0c6e04dc056807d203a40a48d4810b133a59d47f6807929fa045c17782fb05ea3ab46e28f411d9a3cf40d387df01250bbe0ff8169213107fe7b882ef1ea501e61518025008e088c42b807f2dea1dd4427956a80eb0094151804700fe5bd412f822310ae24fc1b680ad205246a416d807500f207fc18087c11e1605a497b863708363bca3e0c2a32352097c8148025008e02b4111885706da0b6c180807f2dea193c3ba884f06da4bdc31b87c12476106c6ec47c1883638d2180cfcb1e0a37940b4923b1c8107fe20e84231f3a18dc49e4079804a0a8c023807f2dea097c1118857127e01e4056901d05ea07fc211841d1eba18dc41841ff85ea01d401282a3008e01fcb7a825f0446215c49f82db0c9e1dd41b6901d205246a40ff8301109e27ba180c2a3004a011c111807f2dea097c42b893f06ee05a497b836b0d3a48a20ffc2f5060237247688f59247605a471140758546097c16d8075203a1f0418082f5146a07fcb2281631eb107fe1518025008e01fcb7a825f0446215c49f864f0eea04dc80e9029235239c47348e471b4205a4b3a92f71be606147f4869d003a06ac2c285ed03fd28d63e080250546011c03f96f504be088c42b893f05b6193c3ba90290a92272417a830100ea0a8c12f8137004a011c056901d205246a4b22815b1b923d5c7688e230bea00740d581fe8f830094151804704be02b480e87c11cea3db40b184231ee11f0601282a3008e097c16d8075015a407481491a905e61f0451a8a4b2c8a108c7c14a4b85460094023807f2dea097c1118857127e193c3ba902913911f0609b816302d239546d78dff003a06ac3e04a359d3e59147c3407985b601e403a82a3004a011c03f96f504be04dc111885706da01f480e9029235259ec08b8a3507d62114b22815b02c60de408e83b71c8a016c7858f711ea606646db90d2946b28d417d82f51d9a37147a1923b02d2386a51aca3505de3d4c6e38ecf02d248ec7104a359ee2374c76e8169247638ba422d01d07d6211208bc2a3004a011c03f96f50c9e088c42b87750c76097c09b80ad0102407408b83eb0fba211673382ef1ce91f762a482a3004a011c03f96f50c9e088c42b8775015a020403e902904be056c1bc812525ee261c3aa869d081f17ac7f4860f2a6d0fae80e830105f60bd473096451e75045e03c807506da144c08b87dd108a103c1f584232ab2261c2318fc105f63d32516ca2d1ece0bec79f4a2d85de0bd47a54a2b839a0764771459d8b3a57a2510ca1d08463e8c2368dea943b3e442368dde8deb123417a87190de928669da818494133eac38c8f62940b1d643ad8c4c94073fa428446958d2a26c24f7cdcf1db248ec71549cb96462ef41cb8a089393213c0b849bd862609fa4cec775069a0e1a4cbc1a327c9261e5578754930b2ca45ef83971419257e4bc898f072e26c205dc01d0175119e012825b0c32587218fc467063e369c2368e9292bb48ec71349438e36250614c8a12927f088c9de893d88e2096a243c489091a121c7d4492f9cde48ec6e6490d8356433a481cf0f1df6190c76548f1818a50ba46ec61b11b71f6c23448cd89fe40c2461c78f171522f62068db2917717fc040807d0a4a17a2163c623058e1b3a451c2c905d521ee253949a90f3065c43bc4eb01a10ec60f483b11be121d65fd83f318312136311871e8fc71f8c81745ef909a3c0c2f7954c90af011c03f827e90a30dcc73f484f804659ca426c5f12a99210e2738540907f000470f82df1c5520f6844909907b920ee4e485bf0b7a26ea41bc02524391c5e7e587171ed1)) (q (ReplayFast.packedGroup 6 0x940238081001201fcb7a865d0caa088c42b877500fa40a412f91a904aa119c1f6801f2bc600743cf902b0e1a05a402d82eb059249841c3834515b226cca318baf00a3132c06d8730803b009411182a310ae011c03f96f50012197480e80ad0caa119caf1877504aa46a400e83551146261c20094d508fd007611182a3235240740128047015a01fcb7a800904aa195423395e510ae097c3ba865d003e0b6c03c836d205201d400e80511bc63a5c91d8f0280a30b6c1b6805103b224ba028c1d91dad0076012825505b6097c1b68047011601f403f901d205246a402880931ca6370400e80b900aa1efc875934107c23b9a05cc4652d41014612f902901a605c4012825505b6097c09b836d008e022c80e902923520144049c425128607fc736405186da01442f681850b09014602880b92c4101466d681ab040a014203ac223054646a480e8025008e01fcb7a800904aa1954af2885704be1dd432e801f00f20db40459029012605e40df81cd00ea05a42c281170bda384c6fe80bd2c4101d601282230546215c12f8075008d07360128047015a022c80e902904be07340b48f691f9207664a082990d2628520e6c13702e237e47078585017a17b48bb41bf84460a8c012804700fe5bd400488570cba061208bc1bf084a36cc34a409384460a8c0128047015a01fcb7a80090caa119c42b87750cba045c9678755109e033c0494117804a556206ecfb31f8e10947e840939c0638242128e0480f3009411182a310ae011c2a4825f00eb01fcb7a87750012197481489c9003f0de4092898709d9002611180250546215c023807f2dea1dd412f80ad205224fc3278075022e01e43ee80090846007c20e8eea803f04dc1b6808b003e144c049849721d9024e20e8f9c803f10747424009804a088c1518857008e01e42a4807f2dea097c49f87dd143202b4040807d2052002477a801f0bda17c42f48fac803f0a8c0128047015a00247d890291dea01fcb7a825f0446215c49f80790fba3a2c2a48a19026e0db4045808100fa007c24c84931f5a3e9c2f585a122ee02f475a401f804a0a8c023807f2dea097c1118857127e01e43ee80ad00123a2c8148ef5039a01d4045809280130094151804700fe5bd412f822310ae24fc03c91a90eea193c08b8009085e3752004c0250546011c03f96f504be088c42b893f00f21f743ba864f022e00242178e80801301e401282a30446215c12f804700fe5bd43ba893f0c9e045c8148009085e3ba2004c0790a92009415191a90446215c12f804700fe5bd43ba893f0c9e045c03a813706da022c0e685f505de03745108f911c7a007ca399621277e02f43f887ef1d761ef4442800900a6121c4cb8fba81bb0a8c0128047011601d403c85f5039a1234049c8850fde4efa03cc07505460094023807f2dea097c1118857127e193c056808b203a40a48d4809301ba080c0ec81691bba3d8c77b8fb7039a282424690e105b60b7c03c8f4883b303740498025054646a4111885704be011c03a813706da02b4045902903b236ec6ef8001039a5894b5441d984060374049807505460094023807f2dea097c1118857127e193c3ba813706da022c81483011c1a3bf405c848d21c607640ed8ee105f63be2180c20301ba024c01282a32352088c42b825f203a011c03f96f50eea24fc327811700ea04dc1b6808b039a0bbc71e8e311c4e1234236801f0fae0b6c16f80791c390bbe0e680b91196438c2468a1c8407037404982a3004a011c03f96f504be088c42b893f0c9e0db4056901d205246a47b08ddb1f563bd40b48e3724760b6c16f80791e8d03761518025008e01fcb7a825f0446215c49f91a92052022c056836d0eea193c03a8117012603744278137040636f46f28001039a0bba101c2a3004a011c03f96f504be088c42b893f2052022c056836d0eea193c03a81170126037442792f70d3a04dc1018e0f1e0a02e424b90e303b628ac78082fb86ee261c0c2947e84070a8c12f81370446009442b836d008e02b4045901d039a080c7b68e2905df125cb54420382160a8c12f902902e204dc111802510ae0db402380ad011646a4101849706020b6c16f80791e9d080e0e690ed110a14343f782030bda280c2c24117844618dc419825a81bb088c151802510ae097c814901d008e022c03f96f50c7601d404980dd091224fc3278775026e0db420d811702d20bbc70580b921c607640ed8edf1dde0ddcb3a851d130e51fa177c489039a1f3c871883901721bd471a411789123e8c77681cd2d75037606e816908363d7a06ec13706da122420d8ed31c4a0734b54409380ea0094151804700fe5bd412f822310ae24fc056901d0126037408b8e6f1ce205a497b8637083639aa08bc0250546011c03f96f504be088c42b893f00ea024c06e80ad022e05a497b863705de3a6420d8e8885df0094151804700fe5bd412f822310ae24fc03a8093022e05a497b869d0c6e03743278775026e02b40458081205246a424b82ef1c9a36a46fc81ab219e39e41bb9675130e06147f485850bda120c8ef845b063d0bbe049849705460094023807f2dea097c1118857127e01d408b816925ee18dc06e8137011640a48d4871905de106c7248da31cee24346fa42ef804a0a8c023807f2dea097c1118857127e05a497b863725961a7403a809301ba) (q (ReplayFast.packedGroup 6 0x2abc0c985aa92e728dc5c38773259600cc1f6877b023e18644fa823f2abe261c1d68a3f12ee25cc35386db13d925ce1e283c312e51a9e353832892ef279c4bb8a010db60f2c57149f5872627d26cec399124d2b3e1c98ace9b370d3c8448237048e0384a048942905f1a34255882e9b3350243354d978ef612ac3468984958b2b342dc8ac499a718d46694d958042071a6c9c081067d364699f95e69b1f51cc0804d8d805600bc0e34d8ba6b2071a6c2c6191335360e27482d69a2714dca4644ab8d2612aa276cb990dce29b2255c4ab1a261a0c2768cc29a2728dc33a8d130c363614a33440b86aa102a2f5c611299512ae2768d831b0a344c2768a370cea1dd430c82772a324e9446c84ab2c8217ac3ba827708221c6a6c4c9570b6e251a610c78b1991252664e8c51129230826c3cd010e3536162768a371a2634c43498d838d06330a698c6192a6a1c6a68dcfe91a09344e34c84ed0d26284a688c15b0bf9343e36783d7000928ee34c86930d0628ea685c8ed292913b63d184ec9a0b1c7c5c94d018c3654d200bc10f12a6379c6bc8e9b002e3b0266bcde71d82069c7834cd585a60c0ca47422f825208ba140c2812aaa4d7a003c0071766153c5d142d78eee0b5a608c17102e601049e44a95952a1b9c6084cd389f61d5253ec5e908ba495a175cb15213901ae03582ea89db13b453e4cd1991631dc2e28ca0995f05cc8148170966f0fdc0d486390c3b187438f44c38992130c0444a7d8d062fa2276ca7d146e4b2c27680330c321dd433a8caf23c913b653e877b146e4b2c01986190eea047c33a83f70b0a54dc4cd955928ce09ec00489870bc24b342768cd1042e2cdc78386991e69086604080850431334651b92cb00661dd433a861914fa266c13d80132ab21dec1fb8585001251cc4c384ed02e529f651b92cb0066556430c87750cea29f2657c99b04f6578a53ed2cd2a6a072453e8388995b41d4a394c638d062f62619ca6707862d9260cc06f0169296e83a9534865f0cbc1e283cb14b53026ad8838294131e3c504418989ce0622119c2330da1301e0b881750046404a601c07d0102179a22fc07d08bd2ff62718754977b2a340094b7f82c20e2259bd0311a1e254a591c3d707b202221c6c38d07b22c4a1c6c34d071a56c4a194b1387122c2e1a6812f017e0daa57dca8d25012be63a7850515e703f451a4a9395262b967f4871f07f2142a55fc6210e9e2a4e38f8504805b11f4016847e951f03dc0e34a8daca6141253ec74f0a6657aa525d20702e928f6aac8384943b138c50e4a378d1a2f8229dc20d0a7528d60748012945b1dd413b8411048e0afa515c74f0cd50e9e3ba830706120e9a208c359082128860c68876943b53948dc4a198f1632d2504c78b16fd27be3498bdc93930474009499d8cb6566a4cbcfeb213125769728d0c92870bdc6034941869e091c8309089127f030408042e18afe0b82421c571241d174e2e98842927b111c911470381f61c0a497c06703851c0e3f7850483cf08340e081e702e1128e381870501110446381938f094648da027c04f022124363ac932e912f00cc7f446bf910e225c35f48ef87da40fa453c0e9253d221607a90988bd717ac1c148518396004a427c07f204104ce0f08132842702040428212908b4f7c10c465d8cba071241ccd7b02863a72419c1ed0a8d20c6ad88fe4903700cc90e47f1ab563f923f7c0fb2b3908063a782008fbf1d3ca3847dda42a49523ebd21b0b511f4603392bb1a1a26fcac081c48f9f1a1c3cd83f50b361ce439d8b7328711f0e39c87ea890f16f41fa84870e721cec5b993f08b3714d4a4c434b8c2a0d2a2b4c067137e0714223859a895f187c257417f8ad205fa1a5c34b0eca229a1d7c7a10b0d0e067d28f950b2a3aca025c3f900950b36a0781f109c616ac22c82cd075e1b2c1c0937507c50e063d1807280b349dc0cb926d08ae0ecc1c086d10fa2132402c847e8f830b2447780708f7f0d6c16783b68ed31da41d992768f7b12b489d476988ae010c368861f23ad1cc6936965d0e9e115c02196330b511c6e11c87158496004a385c2cf0025012e2019277032e012a37ad2150ea91bbe2ba929a8d7b038494f469581a612fa32ed5df038d191e3c690008bef0ecc0ce40f781ee55822f8c0bf025d17aeab8812e8b931084790451d8c2e494a289cd1d02a2394a265c143027e34ca25fc7370e7e4c9a24cc4db0b95125e1f9861328fa124ea6c9438891b03ec284448b8b22116a239c8630dba19dc23944878dc617da18fc5bf063d11ce309932c88db5aac6898467827e34a2207c37106de397a1f5c6130c8d0de64288f1c86ef1b5c9d143618daa1bac38e431f8a9e48b2180c5151d3d0bee30986770c510bbe16783bc85471d64a5a425589c63fb2102c5bb0fd5080e1f8804f096e11ca0ffc1ff0d0a1a4465741ff946e19ec51e41db837e35dca1f8fae83b31b34369830f2c6907361f88294837f4ee43858d6a83530fdc9eb40518792014208bc57b0ede546a05ed47309fe181205cc35924e9024e95386bc80f301e40d481a71c1d01e600081a51b7901d638a871b1ee1015657c8b04808f3c342fa8fcc8013009411182a3008e215c03f80812dea002432f81850825002611180250546215c12f84710011007e20f96a2803b3e847da841b1f91002603c901d0546) (ReplayFast.packedGroup 6 0x644801877f117e2224380819117c21fa404e92968f872f8434ac6e514e11a4e7ef87ea8cd30fcc1f88b6e8697156449042e189c24d0c33480e929710ae61a7869282ff2d2459e8b4902fe06441a582b913560b8434a877f117e22240c88bdd276e2faa34ac69517550b8617089ab153e06443e18bdd0efe22fc4448973135e0274acf49738b762f4a3e1c0f50a924a6c28289cd0ea64aca1a5ca9f02fe2d243e1834b05c226ac0c889730efe275445f497383222a045b58c348d2b153c5dd434b935606441a58c370fd61e2c4b98c570d2a42221a5c9ab03221d5c83f80f512e622e43f5854915822a1494d8bc717d62da45dd84df06951f0e5a4817f153e06446cd89730f8654b43f5856518b91f0e0bf8b491b3625cc54f81910aea03d49418b4d07da40fc3e1856b19312d264c9817f09512cfe5e98b1d8b6e2eaa4eac1910eae228499189d48f8725cc54f81910f862a7c0c8875712e654245ee417f82fe2c7459ec77504ee2cf258ec99302fd2c2e27394b893270d343ba8277070a0e240f68b0b0e2f0d343ba8277164105fe54f82b913ce400c4c98191069e41fc959879d0efe1c5c45f8793111205fc9db8a59989e16fc4ed4993a00629645f0899305c2312459f92ed16ad264e5998c4901ea06445c387eb13264a5c1f6968b17dd29662ac85651fbe0b8461d493d994a16dc62c42b9953e53ac49e8c43169a366c0c88be1169231241f98b57163a296457182b8988715945a4cb4d175d24f6a758c432a5e318a15cc2b9169224f4a504c6397c22ccc624c1910eca1dfc45f8bef111223245d74c4389c24d0c33480e9184f557ca5c4991832225144c84b3d88224a7a590c38902524a7a4f0c0f52b3a2e4a1a8c75306a1264e4fd87e893231fac39d876516522cb4495d25916410d461a88af30396557a489c3991255074e1cc891e82ff31646dc89e081af1d5c45c888b114222fc3bf87390e761d940bf8b2103a6498c48980d7132105fe3b2873b167a245c0bf89928e2f0644aff8a190fd501d603a8716980f53845684bdba9c62b1a5c1c05f0d8d2db6a738ad496a7017c6194b51aba6004494f4b4d81ea4d0a1a1c2e906852d0e35e908896734a540f6817493ab1e2c65849c3938616dc2df89d4938731042dd89c295f3036cb4c4ac1969a15545a149cd939a275c2da8c7e939b15542dd89cc950b32642aa8c6e938f2a144e385bb18852a162db85bf13ad2a06625854f18dd26ae3b1876516850f2656883c9135529f612a83bc8b53065453e85a90ea656fa53ec1950b551c2638482b494af2f342db8ba493fb27f44d44a558d4e25e2523c9dd1b72315243cc9ab079629a21aec35d10f128fe084836a946f2ebc515c5bd173928065b68a7093f7091c11b898093eb2f5c4f7c5b7175d26563368ac11329279e4a18b3293cb07c40f68544932b16943a58a2a9303557c07b836a92eb2c6c1e18a4c92870e6449846c7ad5a1b1c52148f98732263a417c8f912251df63be8a550dae295a3bec6db0dca2d4a380c4850cf22f6a34cca8515021b6c62441918e021df412486830d32064450747ed873224a23bec68d0322318a380c68303222b440c8868309560e4c59546ff89ca4012349d69b0c422be2331ca6d078e2b52254cb2f073224b20c8c4a9032227d434981910ef612ac25d44a98d1a27bc0c8c1910956250c0c8882f0482365a196d3db270a35642188d6484ff030459a41b1990e171463841918f461df451b81b125960ff451f8191095654aa0c8ca3703624b2c1fe86750c324b7425586ff26f25a6c0c88249047e09fc20989950fda1c049254191895628dc30c81b10dfe19d496583fd26f25a6c3bd92dd023e1d5c58484a9182606441c989e713020154450887f246a0cb458f4191946e304c30c81b10dfe19d496583fd26f21dec1f692dd023e1a64255875712ea08e438d871f1fd206443318087249652da331c67503624b2c1fe93790e3608e438f8fe903221864b4d92dd0956265438086631b2202220c8c1912b9d265620986190cea54f4a25906d162a5294aa246ff946e1a644ca8249142d09fe04386ff2b5a09fc39a849d0cd925d64fd89e512ea309c4fc4995946e2e1c3bd811f25960fb433a81b10c324b742558757132a0e4c91a8b1f1486309c4bf499589561dec51b811f0cea06c430c92dd25960fb44ca44a9a596138c50086ff148e169424f84a92895291e560889d289528066028a00947f08fc4f6d55f15e60daa4cac75716722d444ca8a5916ae12dc4f64a0189c616942d581eb14f927f61e58a6693db1e2c9ae41b193da06c451b89f58d321a4c1248a1293db06c4255877b0d2612ea4b9c78f0f162e0a0d8ca37095606c44a1c245049e08c20d8ca37036212ac3bd8e4304921a6450341b18efa06c2433c73f09e106c651b89f504921dec08f84ab12be1a6435387a303611fb6927906103d25292353c3cb13d106c6255877b146e047c4fa824912be16fc11f92cb00660fb430c86750d4e0d3c844906101a6250c0bc80c1258613e42c2810110ce1fb40d881f5180e05d466a91ef28be493a353c4ab0ef628dc08f89f50492257c2df869925960fb45c386a71396136c360958513d91a9e51b8b8709561dec08f89f50492257c2df8699259600cc1f6955f12e61a9c4fe86db13c927d63bd84ab0949279e1c98a4692ef)))) (q (q (ReplayFast.packedGroup 6 0x6440e9810d05c20bb41e1857f06ee0bfc4608b090f161d941c98b1f12fe156408c4377acc208e457242ff848a0bb6086878b0eca06443bd82ff07320bb45da898513522e942a785bf07862f7436a87eb048227f2176c39707320bfc086876503221dec1e1853505da0ddc45f877f0a9e272c4d18a61177602742df82b7176d0bb630a83970eca0bb229ac1910ef614d41bb88bf0efe153c12089ca8a6b1854176cb9f1756281c04e8ba70dd60bb21e1c7a305c10e6617f82e113c2074a17fcacf07262b243b281910ab25122170c10d0eca06441cc839705c20bfc7ef877f117e093c12486d885ff1f147ef878b03221dfc45f888905fe0904380869313fa23244c842ff8ef626144648a0685c30e64086878b0eca074c0c880f520fe0b8412783c30a6a0cbc34942e187323f7c086876503a641fc07a878b03221d5c3bf88bf0c8a1c0417f8907065e0b8445083ed0fdd19163bd82412892261229ac7e925222b721e1c24f14fe0fdc37f850887330e4c56c434586b60b1416ec3bd131a0af2086c1d305ba083408680ed06d63634aaf410d87260e5c0e982dd041a1d940c8877b2a822b242ac8399021a2b3c1a285350f4612eca6788bf118a217c44a86450c321a7c31c823904961c6c1f680df27de1b0c0c68aaf1b7e4c242d5410d8ab21dec9768e4301de15fc086850a87330e4c56487650ab21dec1cb8b1f07322b3c1a285350f62293a1cccac90ab20fc4b454061841a071c03092bb0afe100c2854345841a03bc2bf954685bb1e2c3b281910ef60b74003839707260d143bf88bf11120f0c1cc853504da1b6c33c8249049e27a233cc5dd148514d67218249140d0f0e3b282dd072e1e2c3bd85350786093c2eec2452a810d163c581d303221dec3ab8ba3176648d450584db01da0dac04e824104920d145e78701179a185ca3043998f161d943bd85dd04da1b5c1cc86788bbb4edc5d243c38f32064402f855504920f0a29ac2dd0eca001c3f64351971e14d45cf42dd9fbe1dec1cb82dd246a27ec50542dd872606440e9876510861dec3bf88bf118a21241a882532a820b741fb95071a250b763c5877b0eae0b7456288a086a321c444481d301de1e2c0c88913122a0d443ab959f101e1b0c38085dc922b4a5c1a8c3ed26e22b3c1a8836a92270e4c0e980ef0ef6244c1f692972b3e2b2c3d393451591244e0c8877b26e22ed45678985172a02747f18bd885bb047c16e48f989c6294ca0748438ef6210c1299541048a1552421c7650fdb0644a24877b16a60e6656782411309074e4a189190ade0e640e989108efb12f448a41d38732074c1d089f68733074c1cc46f783f229921e1ca0b140e27a44ff83c304d91b663c5875712f2282c47c89e885ff26a43808bcd05fe2d921ccc3972bb5074e59981d312250d866568100869712f41b042dd8daa1b645cc41d383a60924a9541d39b3a06443b2877f117e074c44488c8840b29741e18b5c83a7074ca9582410f161d941a581910e020e646ce82dd0dee2754102810d10850816102892485bb043416e434b86962cb4489834ba00606443bf88bf11120644a95834b0fda2cac12082490efa4adc59447ed91121fb41cc824111f6092436d92b71b3924ae064836a85bb0b74246490794c2268c5d988f98db65a0a3f7d2970fd11bde47c88e08c8b2b2456882b915a917de20685168ac3524c5e6453d810e14f22aacb8316110e9e18283a68a7715fc29d44878ac2121a0ffc64503fd145e2aa851687a30f1c1e841e983d217da17dc6dd05f51a0e05886f68abb1d5c50243df8b5e0f7a28ec5b724b50be63ac82f8867b1e3419e42ed8d060bb2136c5b704d90e3614e965e85c31564b4642b98ece147207dc1f9164d027604e80fb05c2152412082b9065e4acc3a990810aca24aa170c0fb013a064412082b9065e0e34124909f186625d43b2944885732d0c07dc09d0ef60d2c12082e101f6152415c832f2116557449583c30ac22d8a15cc54905725ada07dc2e1048202743cd81910aba017c1c680fb12561fbc12490991866034c9db9449111e1cec99447ef813a0904170855d00be25d43b2809d04820b842ae805f03220e3407d892b2cae273207dd5fb01f61fbc4ba85090eca0fb4b4589cc8abb09041a5809d0e2e264a170c34b0aba0b84974952e85c31574120834b013a0cbc1a782e12a7215944b9455d84820d2c04e879b03221574197838d25d224ac1248c33276e5124447873b0eca2194279890712e924ae52f83c316bd1576120834b069e1c5c4d5809d048215741a5834f05c21e6c0c8824913fa512439d87651255264e4c9839913ab23841e588fa9327263c1e58a4c878b2f445d492b517710d2e04e819104820d2c197838d13aa0f144c949d58eea0d3413b9099070a0e2407295989327264c4e6c24918650e3653583c316cd0d2e1c6856f06950e361a78241071a26ae830818b253d0e361248241013a06442ae89fd071a264e80194489323297c4b9c3cb13410e361a7877504ee0e3248dc99f07962972381c9b3079629c22aeca6b079626b21e2c77b0a920f143818550878b246c1e28ea70aba238248dc91b0aba2d820bfc6dd17c102761208249013a2cf44c9409d93ce2d0c0bf87a3013a279c3808b8713221f14959892186a64a7a04ec9e70e022e1c0c880f50bc6400c3498fdf13f6) (q (ReplayFast.packedGroup 6 0x4c1b584e901821ff4119844a80df092437f824700de294c11b84050b0e1dbc328955f00260dac4ab84e9018251cc308882f0ffb2cd404295bf0ff920be12484cd048e01bc10b8a4d22b20ac40048081082a20bc542cbe90cf62f82526c32f0b0e268426689b5042e050c96084152072021c040968f067e1c245bd867517c227963ac95088287050c4984233882a46dc81c8087046519462c382172b560874328852b06d204b403e915900011bfe1238249046e294c2028a4d14d62794aaf801306d60304934858f042e29dc59a807d010a2c548ac86fe94ef0f7453f8a7695034f1c4f34a7f8d46571c30f964b0df231124f2c249048e294c2c78a4d14d649a411b8405042e557c009836b12ae030453b852d906a14b44f24a7788ce4f1c807810f14fe11ea233ca7708ce043c53fc2a50d0d29de80e82b1001255fc361801d165219ec5954a4d842e0924529824700de08dc20284cd14d6293408080c106d249a42c786b914ee187c53d8d8f0a26119c32b81128a27092411b828922b20ac4004807f00fa517c2898b3505a12936934858f107a04ee498836b0e9a1d4c844814b22b24074004807f0d8658d409d8a4c94f7557c4ab4a77899a0a6c3578fc91e123a7409f855a94d7557c10e4a53848e258611b89ec922f25846ce89169013558c36646878d862442289c5130b1a1b0c4048b31165e1a1c5944a4f829624c2521c58d13cd28fe041807d067d2816ad591b50771000600089b293ff35542108f7c93cf043c49848e39cfe04fc77341b18362053a41fc2d1000916c647185bf0b62239a09dc83f027636ac73882df1cc920ce3a6875303e220ca4f0d215153d27362f084cb12a637b46bf8f0d23b23b124e5c88925dd26aeac885a6809f013c55a49a598964cdc64246158dca2aca027c9e30c2a30c41e5804e93471e3c5c049a193421b8436f86dd14ed26864d08aa10dce30724d0c6e30dca29ea0d8c9a1134619dc0d849a39916171463b49a1994219dc64d499fa2c632a24c9c6e10dca32da4c2ccab192a171463e494d9d3a3c247da954d1fa2145409f894c90133ccc7a88e9d1d8620247c249819ed60a2c797482f905e156c4ba813f1df6106c77849759d0e106c747482f9d2e3cbc7818de306e604fc4174973847609344c04467880a10d20a1c14308cd253e5518689156123063a78b51242a163c16b465f805e0da411b895f0c9a197c15a48179fb630b425b8ca6902b0c5490346a78066557a246c48d05162302246c48d0d4e10dc21e8f5c8d4f352c2178d46891b20546a6444189c2123221dc5951ae110d64a78817088210d421d8d5c88f711ec9b993cb0d4d255e30f895e800336cc68184211b6200044ab81a71c01257ea53801292b3116c23449579c161084706494f902e253c21b842f1aed253e6b1843d1f3522de4a98fd0907335ec0a88839116e3c224a1cd4d1ed2109c7b14817902e250c21884331af5250e6b984391f911ed67d0847b0f6a35ea49bc4b9097a305a499cf09122b04fc74e49139e2e1b4a483c03313d9156e2ad8957097224ca464d03725ea49ba3f7d5c508b5119e9ea8467027e4f4c68a45c99fd2140a196c32d051617246a495830836351a2adc4b7097a24da289d44d0ab5125669d841d1a710bc63f78d3b0c7a350a0ebc5131192075c6928d671a0e353468c8d7901220bc424a41d7884e3adc7468fb31ec6075c86b48c99ed235cc74a8fab1d7a3f1c178923f092923064608d3d086e3c82460c43d085e34e2002c0050d9d210e18782d0904f4854367413d9e1235ec09e8e9c902f3e847cb843f1abd2056b318f688fdf18fc6b647ed8fda0a2c1488d4c8fdb34fc14b8f148f631ec469f46c38d860dcc1b78e7a8d87396c78c45139a7e3c9c2138f2c8997132c289432d865a1b0a3e9cfa11af611ec21993d91f911ed621990071f911ec679184211e4d1d9604b82f10646205c3da9119254101d603a8ccc8e0335ec3e98de88dff104c08946d9869a1dd458946c38d8634f2049c093276d1b0e69c841b1a751726148832d865a10cc2138f1e865b172479241db865a076a0a1c1430d8632ca233c46719651b0e21984211d151a9e9b993c08ab7156c2b68553129d156e4ac855b18d51a4e1fb84cc80eb01d47ea8f6f0e323f220a7c14f195119e615890fe8c8b0fcc99591c88c2b25c465581f913c5053e0a78c928bc7021c40a43318eb20cc210ec36b005e08722e9c3f3168e51f22dcc75b11aa22341f986290e821b022a7d32b05f514d633b8613104d14763bb8579024a174a25dc3f7191e00ac501823d00d20204053846320d508c61188b910b6a267a1e1c9a10b6a2e821ccc9b30b7e2eba030c0ef00c10436599810d17dd0dde2a7859a84db2ea40e9c4db0a390436086826d15fd04360e9810d15fe178c3b28baf25da2f82176c5bf06ed0b869138a3e80b7082c02d426d84921f82118c5c10b6626920c8c197200904663f58119171a16e45d141198eae228413695c0821b1e2c3b281910ef6043417082ed0786046411883970732284c4e5895f140e1b542df854f0fd6093c353439985da092408c43778b622692118c1d30afe03d437f850482330f0c176810d03220464118878b0eca1dec1c98e43097625fc56486d50b7e153c3f582451611046608c823085ff08f45729660823304641c98ac88233) (ReplayFast.packedGroup 6 0x1b7453349e7930a3e7a4e5c78d1929035e06b8a6e938f40e498b9256933f417c15e82d381060b4c4c642b797da0adc53748a9917e22a44fe89cb10f1264ead58b3503da0ee21facbe717360fd4a5a4975a49625c61db898d07c5259e21e842b1f9e403c7de4965a07246dc36649618166484454d833e9283264c55886dd154524d637286dd1531246e0f085c6922f246c48b89fe92434dc4751896492373dd46a8842b1ef1245e21b841d1aa5174639b85d0922b2f84489c3f3175d1f6e30f87db1225240e10c94be91db53ec24048bd93662efc45e8be882ab04d40b6406d80da19720a3c933028e055472948e38f422fd2421c6890cf6259a036c06d00fa068201ec9fb007920be3cf87788ffb021ca3b47cf8d121bfe33d8cc28d1b15c42db8ae712791a1e2db8bd68cbf1d3495946578d4a52c2277c8d506521b0444684ee8ca301fc040870e8c9b230c81f8cba8c1700840b581c68bcb0c2419f457d82260ac400e457198ba527c62c456fad3a10fc9d68d6889fb3174aff8c4e814b1e3461f401f814a1faa00ec01d225613f47cd84231f1d007600e801f1f2e10947c644fd885e10747d744a981660cfa1e1c6dd0dc630b21a9d29911590b86170835318990bb617683c288cf1d6445c888b207e4adca0e403d807a0f2e11b82472ba50eb636988430d990d4e1f783f3183d0b861f883f317fd09a645489fd12361f3c4c840a5a6460292109c6e5126903ee3e480fa83af085cb07894b12c625444ad896f19ca152c99040fb99ce279206bc3cb1361029625f8c4e80eb184c4f2406f83aa209a01ec06f014a45648d0918d00fa00f405680750426090412487a3080a075c3d0832f05c224c424180fb13662f845fa8a37134215446db868d01ad03ee0eb80fb0ade2fd2109c0a522b200f44b04075848202948ac807d007a01d412480ad234201bc3d081d70b1615243d180fa83af0d3c844893f166903ee17095d101f6101424140fb865e268407d4075827e0904052915900fa0b8403791a103ae0dac12484fd0a021e8c2b893550afa0cbc2a489a10bfe503c5f08bf5200601d20ebc0a522b200f4aaf40a580de1e84052834f211228141238249048201bc0eb8269020203048308b35077256fc0f1860f0426043c4ea87a30aa258a439885b1122e25c4aff84a884d3029484480e9046e075c1238fe91779075e052834f2112091c1248237048201bc13481010b1603048308b3512ae1e8c0418a3f03ad09a609f80a5814a14b20ebc6af0e11002e0058930814b0924529806f062e1e8403780a50c1a075a109d5d9205e151494f94a7201d029652980a5086a044c0eb821328aa1abc3268657048e363a0ebc0a514a6119a052c2410149035e06b84bf175d050e36e86e3185d0296037860b00de1e84052836b06a6091c1248a530b16293c20295ab0a5604b403e80690001029605287a100dd0296124844d14a6162c0eb85e500de181c0a1848308fa029432f903883af294c2c5854900de1e8c193832f134203ecae8813b818249aa07dcb7b17c22fd43468a3701ad01d63468231264501be120806f14a62504529806f042e0f740eb807506d61d341a980fb22b24684158807d0f1204b4934813a81f704345e183530ea6092407d951f12622a7c1978217021e56ac91085a7075a09a45f040fb821a2fd203ac3dd021a19448ac91a1004650549e380ab00fa0404170824905620024062840500ea1e7c93486c3166101d6040807d07ba043410b88ed00ea547c3c484150ede26ac227845f01f61a1a03ad26900e9194610b84678bca279a0ebc1d70a5909a65c3875911aa22348438be883af294c0eb806f0b1e092454f85870ede0cbc5c384672342008c1348d8f062e184424189b517c21d644f2868911aa0dfc446862e88cf294c19385870b1e1dbc124806f042e1794123810105ee101423380a500d2029caba81430cbe41d2233c1d70b1e09242338101080a161c3b78549042e120c6c784b120ea1a94647964d0b8624c454f832f170e132c5f086890eb2271c4cf4467820210142c3858f0ede085c26681431b1e41d432684668bcb0da410e452d92420daa09fc8a7211103ee1ee813f13662fa454289031f0203ec1b88974827f238c0d8813e8a271db4a29404fa8ca085c027413f9cfa04fc77244d1810e364a037c24100dd119e49884cb01bb2f843448bf280df03743cf8a5301ba075c123806f2abe0dac08080c5018249dc10e8249080a085c93484670bc2134459a807d21624564087895319ae2382268d26903ae085c53b4467a4d2075c123955f06d6092411b89570a5a0ee41198467278e1cb423d41d78f3e163a06ec24700de557c1b58a530202030410e8249046e101410b85e50a26547c06e8b350772134403e80852b7e5d2c51f90b10a5a456420a844f021e075a06ed51f048e040406080c5042e08cc3288a8101b919463b7844a8a27294c93482370492091c202806f2abe0dac10e85e50202030435c82170ca229ec2898a428ca3085c14d86af1e12245449845e58202031406092770b0e163c3b789570ffa08cc2a385e5180601a4241406f8dfe1e7c37f8a53048e08dc266806f2a3e1944aaf8013082e0dac06080dd889e092412384052a3e092408991590562117c06e801d0f1251b40d84651848e294c37f806f14d6547c11b876f2abe))) (q (ReplayFast.packedGroup 6 0xa84152861120e227b401b87a10f3e47542a480fb0f1a02946068c87191614d464940fb8e06268415b8703134226d426688d711aa219444680fb134a0dfc31740fb842e583c07d8be0806f007c01e834f01ae08dc1209089133e091c0c289ed0492005c4e588c10f4600da06bc01f1686007c06b9089046e091c1a78241133e084c01e87a10bc226d43b8879f13160924144821d127e0fd410b8009054a27340d8814913aa075a109c0e91fd24854a62803c81af09041248017027e0ffc17089cb006e1e8c2f085852a6e279a01bc83b01ae00da09fc13f003d013e3a4874b13ba290a010c5a703de26aa00fc021007a0d3402787710426294c29689ff07ea0c9c139821d048e007c9424213807a013c29688a7075d013e010803d069a013c529852d0426092452d823329060ca6137926a84670d3419384fc842700f41208021009e14b400b8a5309ce230c1978249101a0f1411995d10bb60422027c3cb002e230c120832f14a620ec2a8858b04920ffc170880d0a5a034c20b8f8d065230e42068c528043084c01e8249009e00821fac03d069a08741c4404f8a5a013c01e82130eee0d3412080d1048e0884080821d04e6031404ed2852bde08cc2a3404f8426138402782490ae62a34201928e809f0fd401e88850482005c614909901a6599c124804f01390fd601e8213069a14b49bb80e901fa48521d7c6bd075d084e11b803d042614b41fa83af01c249aa1fac03d04261dc429683d9869a03a407a80fd148e566a109c01707b209241208c29065e0fd410987a301390fd665d83f11861084ea328b7b19761d6410943d987b200f411b83f508e20ebe3b8834d043a0e2415283af23a90fd61ec824104922dec1978017101a20ec1fa8b7b0f460f12203c7ef10110fd62ae829b11aa1934446941b256e32ea1ecc2410492005c29680d32cce03d41ec879f101a013e3d1804e87b314b407e803d01ea03a490a824104920d3411b8fe90eaa1dc435783d9107e01fcad993ba87b309bc139883e840719ec10143c5a8ca26c45cd8bd50f962eb215bc759056d0ee66678cf1084e33ba15bc9b513522e945e687cb172909a625e84b9136d00de2ae803717e108c633d8c9e842740f40a3c62f25ce184c65e409d8462027209dc78f0f162e1204ecbf117be0adc5f34069955a1fec551403797be0fd45d640178482005a014cc8f005200c601b8069198e11f200bc24904d2005c351809d007a1dd413b8f1a802f00f41a68017006242248308237027500c60188017004200f2018c03d115209a43bd80310f4654da018c2690f46005c01e84ab0ce21dfc45f885f2132034c01887970d321214b4c8cb50db62a22018c4ab0ce21dfc45f80311866295c50440318ce21dfc45f885f11124edc1e24021846e296c935401f955e290a00bc237002e422457982690f46091c11b803d0ef6007c4608184803f1dec134801f002e1e8c84483cb048e00f4255834d0ce216249fa877f117e00c40a38839001200841ec85f123b624ca0a3d08913f633f442f80d3042e5ad449f89d51e12031493b85610b623ff447e4031848e0d3415282b100420f641eb84c3080a105c0894017879608dc01e877b002e29ac4fd8247046e426408082331469005e1238237007a21e400f83cb048e09a401e84ab069a1dec2a8858b0f4642644fd8217006224fc10e85e1028e085c1b68289054a0ac41c180172ade01a20a3c147116d008660483b8803f294c01e8a6704420f2c255834d04d21dec01090890aa2162c4fd821d082e007c109918d278e45643d1845f1299084e1ff87d2803f27ec01e8a67044200841e5826905621dec2c585512112034c33884ab069a08743d18217136a043c4ea89010426007a110c34d0eee2c82010c269046e091c2038a6707961ae401e84ab0e261dec1448a4d0aa2162c53682b52776008403f822094db0f2c134803d14ce08dc29691bd069a08741c1838920de1d24ac34a4d855e0ab4526422185a20882533ca5314cd29ae579909894cf0024152803d0796091c11b826909561dec53381850f462302533c3ff149928d684c8185146a51bc2ff88c0949b15442c587d2864b075436740d1869a4a1c0c08125149a09cc07084e901a22d0ca6942219e6637a47a88f6f0122088416f832494b31d2420840178bc2005a527c27314852936123818104de48540c24a43a9a657bc2d3426994a609a4a97803d048e09a42a48a430eee06044b48a4784de004a521c79d04d125a60708968946b031416b49dd862a0c343674969823a10440048172915308dc1238879946a4262134ca5313f609a227ec62526e9137639c89e484d300f41a683cb04d209dc10e874484d327f41e5803d09560d3452190892d6a08dc06980c50182417c134927705da13f439b876110f2137227ec77f1152007a134c26926f613f226ec75711721fac4308761191625a462a84dd13b9290e01e8a43148e1d8462a85bf13b9291e01e84ab0efe22fc5218793065e291c01e84ab14861dfc52c88bf11124ada521c32f14861d845f445cb895a11a227ec01f09fa1cdc39d85ca948712ac3bf88bf0eae22843c79323170128de36e86e51549282625587571112228439e862b141127fe943818104e657bca6992b08233046445f48ffa56e2e9a47ec8ff266e23f24fec9fd0dc21b945ee49fd94da) (q (ReplayFast.packedGroup 6 0x18b43cb87410c2613c45fd45c18dc60732243c761090d166e9a884448233050cafe40eb802e1c0c313877b02321f742cd820d2576037c07582350025166e2cb87a50e5a25722cbc06700c203bc95d8207086a0ccc121934f046a0a943ec957b023a49841c141bb87e60fc45c6411992ee046202dc0ef00b504663bd86270d5e1e8c4e184ab03761e7433881190b820fc44d241bb8ef6270c2c28671095604644e186270ef61abc19980170ce21f7425582b10b2e0d5445181bb24e504663cd87970f2604622cbc79d0efe22fc3ac85c10b2e1b8c2cd87b5158d270e3ee86270ef61abc12187a301de270c7ef8671095651245f749c38e460b1c4ddc403140526de00b87028fbb005c38189770ef6189c35787a30fb926963bf968b117e2ee442f922d17511f7600b87dd0f3a19c4255877f110322fc42f88808b2f1e742cb85c08fbb25dc3ee499f810e0c54a38498b84ee449ca8683571a09214627186490e3e21423d5c6270dba1eaa4bbc2770eea253620887d88fbb1dec31386af0f463f7c33884ab0c4e1dec357944917de0ac41528243129a1c8c3ee8a5924a9253611a87d90e3e04740b68383109e4c920e9cbd31756074c5dd48ff8ce2001c3bf88bf11120ddc2db92b7179d0dde45f888911fd0466003811886a319c425580070efe22fc1a88baf06ee2e72499cad5124f26bc5dd8af917550f2695b83c9138657f2484c01106ae09bcacd49018f1a2f2a202c027080923f6031890891cf097411291ba9167089412e45cb8b961b320b5c16902d64aea3dac79b11662d7a2d4d2790e9e16a2380c8b50f6a469c38048dd9b7e004a461c8b929862792460c2cf00091ef622a84a108f91c2e38586ce81d703ac93342b78d9e1b3416082b68b53115c68f965d031e16a43de48b7a6c60682459c78f0782228243cc8792bb9121e2438c248fc31dec3f088a9802e1292453c2cf0d9d22065eb8baf0e2e4ad45df4879859e5512025c4e3009622023e0c4c324e101c622b80710f821d3c02c44879942121c62a4853acd258121d0ca0d0742249a2e8c26f29050dde3b183768b832e344298b8e873b540c56643938b820e741c989f88b2f1b8c2cb83f10ba1128e25186ce90a70fcc42945c18b8227c21d9c3b304ad206e00b825e8b930fdc2e44769801a25da398d0830e6112fe3c984be8e4b1d6486145ed8bda1c921d9c36910350dfe1bf91b8859b0ecc1664731a0ee344a24bc689092d016602c87690e6121de04388dc8bdf170c2f7486788121512429c56514a120fea3f94288b7b138cabc444d8b7a15941f7844c907748b427c93ef06ca2bd208cc1190efd20e65bb8b7129a22e22404c4f117b51fbea1887d68fbf283c1ce8ad08faf1fac3c58bee8fa72b74a488fdf170e19c43f5877b14220914914461d8eaa187428247cba5524a5c38f858c8c4b18945f947afa5d62b52226c757089a22fc3bf87372a45113642f844c82fb52bc56a415789f24fbc0ab817d11cd1c5e2378ad88e071deca8546e78e9e53fa36cc00d01f21972368d473285d1afe16295e285af138493d8a8d05ae03fa305c1690c151af60928173004e004a35cc1ef281d1a6637386df15651936167957a8c4b2fa45ce94d1177d08b646287af117e214c11645b38b6629243738ae0837b2aec0de89f28bb7111c93745c1872e2ae22d9c6df0dc22912052c73f09e202922d8c4ad24dd162622b8d1f00e211a425680850fad15765df8535881a2fa2296c17702e613f60f08134897747bc054817088e3115c68f84690ca21284409444d90ce2282116c8b3045a111c374926e886b466c0e34407802e285c1d08930833b067c0ce801101060b4420340f7847603da036c89f0cba00ac0364213842628521fac0172b250f6653286db17a10f2e1c4815d21310f1690a8624875f14841c4437f802e470a1b0d039236e1b421a1c57525050cbe23d900f08690ca65819288856f11540444249802e59e2123c0e101e2004a05bc0b71fa1090635f93b68427084c5f8423780560d0a119d4091335088625e906284270c7453741d783ae27442d989ba83af17042da8c0a8363005ca1d4101849a08ec4f640d7a52212ea01ec0e12009007e37086df14b9005e00b801f069e00f413b8745213202fc94f401f807a007c38b801681a31a242dc401f802e00f41a6877504ee1d141c281ed07c2021c18a801f0fbe28b200fc34d0e8a1dd400f8384813b277c2dd8ca2803f07b436c401793f602745a18017013a03443b7834f046e422412382f70eaa229c1208249003e0fd41b0893f054a0ef43c486cb089a00ea04ec0d1007a14b404e818101c20ca204ec03d069a14b4453801701a21dbc1fa827304820924123810109d2027452d40d1802e034401e834d2bf61dc484f909901ca035a068c52d0d7a00f429681d701a206c400b41d7802e1dc41ec41b18ee2161c1fa8149854a475204ec777020202fc04e413fa56e2f9a07dc19310ed035e3d093392b350256a699325038500de18a8a42803f27ec11b8249048e00f404a81850c4a007c1a7803d048e08dc04a8185006e4a7c0cb83bd0d96443a04ac0950f3e005e00b8bf4812b04fc01e801f21120ebc068813f0492005c63e8cbb1862317c6628ccd012a32aa068c01711c500de00f908901a60d3c1208247049208dc16e899f01ae00f411080d1030a) (ReplayFast.packedGroup 6 0x14410880070c4e01dc3e28051095625141a8c69506a10846003862700a20d9c34a821086cf02e42bc820d2c1200fc12e4211800e189c0288077095625144fa836707e608421b3cbdb2bf90d465a295fc852b00fc00942118eb2084439c87370e7618a4447888d10ca202446a40b986ae174203bc4e10aea04943bb818306fd001e05c80510c4e0a5400380770f4627f203bc07701720a5492f909f0f3a005c02884ab0efe22fc50b835109561dfc45f888900a20bb41b385bf12f60fcc9d8436789561dfc45f8889002e01443138a5f0cfa1a3c9d88ba717520fb430f93630de2010a003d25f213e0144003869509561dfc45f80510f8a0d46afe936513210b2e9b28a5e852b221405c421186a21dfa05cc0b900a212ac3ce9347117e217c1088889122618c2108c7970dca297ca3e8a6083cf16a40d941dda10e2e9a05cc0b900a2074e3138256817302e43d181d300a212ac0f386e503ba298c5328a690bee29820eec1e70dca074c33884ab1fbe1dfc45f888900a207741f68a690c2618b20f3c1d30ce212ac7ef877f117e01440f38b090eb20d441f689a503bb3f7c0e9867100ee01442558627252e03cc12e9449044a09ac5f741d3817201440f38b0900ee12ac3ac877504ee1a8c2088f1b03a607744288549268e22fc24289a481730844aa4876303ce01dc02884ab0ef6189c35b8559052a077405c840d0fbd0a563bf88bf103e22241e48b090ef6274c14a95fd0c560fb43f485bb0e864a5c23b897e84230a2402883c903ce01dc1b3857f152609bc05e82250596105c313877b0d5e19c402883c9026e12ac1b6877f1e663d4445f917111121fe431887b307da015c38040bd8afe2a4c137835700221dd40ee898b157e21443a2899f024253242638225056202f40bb82110946056683083e0817b15fc05e815908fa43ec30743c98c4e27f21b3cfdf09560fac338877f117e207c444805103ce2c2431583c9256e1d0c069836715a10fae7ef805103ce2c2403b84ab0c4e1dd413b841110a227f43f495fc86ef192438f41e780a2189c12b807703ce1e8c7ef80ef00a212ac0fd86710efe22fc44483c90dca29a4530837714c90f2695b8631180e2f3c1f695fd252e16bc5e243778c261034316851707da4a5c53141fb8eea09dc351820128ce1044310936e83cf2c94028807729d6000e077857f041a14dc29d95cd1526142c3a7804103ce071c00181b3059e1b4a03bc07709560144405879d037618c444688c5268d01de31380770afe07ec07a8af10a1507ee03b80510ef6073631381190afe214c281850b25521d4c38f8223044a54342fe82dd02421b143d185030e9e1d2c0e686af065d07364cf83e0823308340778d950a7501de4428051023212ac7ef80770ce2202c0e6407780a212ac313877504ae287435181fb00ed0d4645f88890c6104661a884ab00a23f7c3ba8627143a2d14468811886a3014431389a1095619c47ef81cc86570fc443a405180a2101c4cb8050863f14f4a5f42c78eea55641c2838704f627220e9c77503a50b161f98a2282571f5409540518ef601444db84f6851f21943884273897605ca136c4e10c921fd20eec7750afe074e55f899b04f62a4a04ac2c5167501460288b2480ef3f7c9a388bf1112270a028c977164a014403b8579064501de02887a300a20254255862700c201da075c27306560ad204ac67100a203ac25580952a9215643bf88bf1112217c3ef8613081a4cec05c92ad07e60c7a05cc57f0a610256255809500ef1e749a388bf1112217c3388baf051e0fcc5dd80770f2e51f204ac24300a208d468d40578a06344428540518ef648a4028805729d60ccc0e9934f012a09cc1869516812b08d41218cbf046a019c12180950172004a0e9c05700a2420c4a284ab090e1702028c77b2452015c3bb80eb0956074c13694eb06660144a1581dd04c209cc26187350dd22fa43b083eb21410146a4884ab00ae4c6c13687c5024a090c5b580510faa0b1a028cad316ce26b45d4834907e60142163c057024a4c6ca75826d04860d4416386e906ee05b4020800903aa545ca41883308122fa43b090a112fa14a21bbc057024a4c94b57435191e204acb5742c7858e5abc00984e902570f84af7808502550c8e6c187d884db015c98d894483a7015c98d84ab128a121c3bf88bf1112217c1e486e30e59015e592867101d612ac4ae80071102074c1a8806700ae4d1ca248bb904da2f4202bc333269e019c23281a3000e0a2416d877b11460b0c04a85851ede37a47c2809105e60c8c879805686a3257400380eb09561dec313858507fe06ec7d041d391022574003867109561dfc45f888910e20d4403381d30dba23fc1bb929907da4bbc31587410ad251245f1456980ce4d8c3ec80df0ad22f12440c95d0956001c4409346937703bc4dd49cd9e6e004a4ddc627048608d44dd41cd8efe22fc44492b7039a2e5a4e1d3b717dd269648087e9114125762558fdf268e22fc444823504863fa438f850907da18b43098be8843b1dd41a696b5043a03143a283870caa19643279674929b1ddc1a6823b043a06d4854838881d7253420380ea929b265c07548ab80fa048445540eb81d62c923eec34d0eea0874b5a8745018a193c3aa47b58af20aa2075c9b7054a03ac3bb894c8b831dfc45f885f11121704396c1bb00ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2e405e4075800e01340a687a10006005caa88627128215fc14d817903ae272c03a417990a64aa20a6c7a1002e1ed40e6406f8afe142c9a693431726000c3d080170c4e01bc54980bd05361abc13785fd2a1a089409094c9156a053415a90d902f21c1c2488def1eaa0b7c7b941798e9e343c25d414d97261d4c3a78307220e0014830406f8c4e15fc285801710a5000e0018118809b01bc026814781c61f62026c10b009904fe0038bf4809b01bc02681790f490136037804d002e001c0e5813f028e2fe427287d8828f1c1c3138c1b099a1d6456b946505361abc2488a971f9e23547ed888d210e330209fc6270f4a160494d8bf90e9e142c4ac8403043200fc0bb406f80de042e0038bc2812749b468f804324ee117c0f5944680df01bc003804d0216005c5848627012604fc06980f3028e16043b88a932ab209bc1c28389024253241bf90650452089427f83e1235e053401d41478c4e272c4ec89410536014209fc007009a01bc049810b002e2c243f4813f0b021dc4a82850b0a0a2a4c33a83ed0ea609bc1c494c9028e0f2481f4147a0ca2dea09fcb090eb2189c4e5894105362354446813e8127005c31380930ee22872049c10b028e027406980171612189c4a0829b01262a5c028409d909a11c2049c62702161abc14d8147138e138c2c8846506a21d2423e8707092202747de809304de1c7a049c28906da3ce40498241091e4ecc8b84147a53616043d2410b802e051c0e586a30402042c28486bb28cd072e3d2813b8b02547a034c7fb0c4e04ec034415b8c4e133414d86af00ea205c67c406f809a01bc2c0879f2a3e133498d81cb01e607cc2818fe9082e09bc2fe815b022507ce313840283971604a8f95050cea1e7c313800700ee005c584929b17f2142c3a7875307da59a4201803f02ee05cc10c94c908b611a482f8b8711a240fa028c75911aa223495b8051161d01be02680070f4a01bc085946513c632ac55a8c310406331203ac1b300ea0f42085c0e301e6051c351940928cd01be313800700ee013400b810b039601bc05c85750686360c35e406fa8ca2c243ac89cb00de19ec03a406f80de327a0e5c62707d5042ea32862700ee005c584814703962614429810a83971dd41a8410b8eb24a5c4e588b910da0d0c284850b09b208042a4867509ba042a0d9c759041259f455341478aea0aa2075c4e3135501360268627028e03ac0bcc58102d708d454940eb81de4aec10380670b2e1e941998243269e08d4abd950102d603ac6c582d909864d5a0a3c9bb009b189c003804d00ee1b9436e86d7002e051ca7a90770f3e2aac13584ba828f001c3728ab480ef26843cf880c80df32246118c75096e0cf2026c04d0cea541484180070c4e01dc0a3894f0cf601ba0a3c1cb0cea541400b955101de420c09b81b3130a272c0a38178839719d4a82908329b607ec118414781de19d4a8290830eb216bc46a8ffd119e223443f886f1ffe191c22381470a1615241ef4147802e189c1f686bb2c0a519c11286d3028d06ce00b82890c4e4a6c94b81e7143a0bb42a483ed0d7658143af8775284e010c10f826f028e221c4168869199606cc1d18b188367128c58c41798cea541484186890cf632440fd8c8880ef013433a9505000e005caa880ef0eb2189c2048c8113962354467888d1ffe189c00b886f000e19d4a8284091902420c4c280ef113e05e42cc8c9480df07ec553406396f22bf41d58c8c809b0f5400b80070c4e013403181b304d653d455a406388ee005c3638b7b156a53d41f684c5207d013607783d52106005c31380770bc201340d981f303961d3c272826b29ea1e94105806300ba1934037420b838e120c1058729056d09ae07783f910f2239c1eb845508f2362a0e5c0ef002e142483b81cb0d761e9432688e7064a402c23c833704d5013600383d500ee03bc00b86270d8e121c272848529ea0fb425d865d0c620134448881114020b8a242c00700ee121c27287530e96005c36380ef0c4e121428584c704de54345bf95a9038113de4cf95f6890b2dec24244c7a8ae1b647f444bb89ca1d3c1fc96050392239c112950d0bfa1154367956f1029121e5bd80170d8e03bc2849077090b0fb4a43903e84d701048b9407781de0f548418137002e0a24003862725364a5c27181e70a9216041f683f92ab212140fd89c7090e004c10f826f044a09ac50e8b190c621d7c03b888710d620b42518ccb07472e2c63e8cc52ada572c1d195a11e2244c428d44a38b86503c0bc8ccb07462e2a243c11d14411216077929b0b02001c1ea81e7252e005c3138a1d05da1aec3ba80430d5e1c1c248956d1ea911f693684570b950d4600b8627143908263ac82092cfa2c3a09dc13b06a10f5600383d488ef03bc94d858115690f560779083002e189c1ea95510812261464089cb1802279481f886b0e721d0430983ed0e62142c2a4810b07a1102607783eb90a64a5a1eac01710a653d2085cff50216146463e43d187e2308a1b3c75922110d461048ad2866b00bc12e42eda9ca22ca028c7591185001e003840700a108463a280bf2b350826372820880ef22241e88335276101463818007800e01443138077030306040eec01707a901de3bd92290c4e0144003807709561d641088b0906ce14743da82ed12021e8c1e488d5111a0d442b281dc86cf) (q (ReplayFast.packedGroup 6 0x244a028c0510695018626d94410931013600b806100de0134052891c809b01bc3cd800300c2013400b862700ea02745a282db175e051c17d888f10ca05348348bb2828f1e640a3409d8ee209dc20887d9002e056436340758f322eac5dd809d002e198c3b8951f0d4a01d2037c00300c201340ad817900de067c0b541bb829232920cfc57b064505ae001804d00c2056c0bc806f002e05ac36e817d0d1206ec3fd819f05461e343c7849718c2319c0388b74833f31942a690690b72218c39e819e83771e4c6508c6d05f6223c43288870c261d6426d854d0ece229427a8363160905f636e87590b6e052446b88b910ca222c38887410d1250e20b5c00300c2056c0bc86ff002e000c030815b02f205ac0be8cc2835b136c3b3866482fb184c63d81ad20d105ae3cb817c80df189c037857b00d206ec34381cb0ff63284151878d190605ac65241bb9952330c30a806280df005c03781bb03961a2436e81cd092e31b20e6c5d318c9072e34486dd029240fa0ddc6890dba16dc3c987b9251a32845828c6d03ce136c3b38b7d06920d9a037c00700de1e5c3728935146e0f4c2af86130cf648b40d6c863033f2234316406f802e05f4037873d0e7e1bfc314888f10ca41a43888c6882fb1e4c2db8c69193a2c04a63867b09b61d9c7518367111e0d8c43284f482f31dc413b84110fb21a94a8f85492a4209dc3b887590c4e05e454f89f5017905e630f899a82d7139c09287e31216596481c85ca82b7000c5d741598d4a547c13b835528d2208c1eb81632d2a508c4b0948a80c3000c003806117e22eb45ea80172aa20b6c0a6c2890f32025a05ec4ef0e7a1cfc5b9862e80c3000c00380bd029a05645ea86dd0b6e05242af806082b3001c5d6414d817a000c0038bad17aa1b7400187590b6e052446a88b9111a2184a168549055254da0a4c73d0e7e1c443448492828719b48d7852e817b001c5f840638abe16dc0318ea300ef1cfc147888e80c71d64277404d800606ec026405191260ae2026c051000601340a18063017a189c1ff8077099a0b6c00b81490af605340ac8b05078202945b14159897a17620a6c017014a53bc56341498f360a245d78147092e025c636414785122f3c04bc6890f3612f42e693670fee157c423887f115a583422285fb0e42025c0e890b6817b189c1ff8077002e2eac5b680a5013a2eea052c57b029250aa04ec6ff0f36174a03bc771099a547c35280750d1224dc7cd407584ee005c0be8b6d06aa208c5bf815d02c6071c174969480c70144266862700060ffc02680632b8601dc2bd806900ea02748204075899a189c1ff8759014a01d4b3e40a5899a252203bc4cd0c4e0ffc03b809d0d1240fa04ec93719e101de266862707fe01bc03accf11a9e32a2037c75911aa22e4446886100de19ec751406f98e641a462840638ee209dca9086a50822090c1194051899a189c00183ff009a0b6c09b80170512001c1708c150786205c037863b04ee3c84031805128562db45d694df0d124a6442388ad088a1d9439040638b0a54dc7cb40518c4e000c00382e107fe133440b8cf1182a0f0c3ac88b910c22354446806f00a2152481f868900c501be357829b1f3501863ac88d511722234430806305f60182031d42d18b50186a168c52809b001c001804d0c4e014403080172b862d1403140698cea475414d40638c4e01dc00b814902b50186313805100c20494a4185fd2bb24c5cb2c4061899a189c1ff84170af9014626683ff0552547c1709537102e3e5a026c003009a09dc313800700ee005c028857b182a55440ad405184ee189c0038077002e06ec3e7854900122d1420b84cd0c4e0ffc3ac83b92b8659f446a85b9111a4ec4541404d8c4e001c001804d00c21614028877100c601a4266862707fe105c0ed406380c601a601f81630bfa0dfa031c2b5074e0cfc04084131fad018626683ff026e0a241b681250172545ca41857b285641bc1d882e1102e3a147908eb123563d12028c0030b0a1a9433a804d136a005c5848627000e01dc0dd8c01108e1524312404d8c16000c02882b5147e08dc02685850ee201841aa838916fe05740e34061a20e0e0c0ae8161038d0146313800700ee000c00b867500c21e142bd86a500c6014495b888d2b8601a41aa838916fe05749d48b4508ce0fc43c68c0c80d31d6436388d50f1e19a2031c549168a018c1aa838916fe01a40ae93a880d318c4447886510aa029481f40638c62223c42580632b8640fa031c78f10722fa2030c4cd0c4e0ffc1708c152aa2205c678903e80af19442f240518c4e0caa026d5172856441a001c04d0f46013400180510afe05aa028c007009a000c4bb87a10786005c313806105362b5c0a3857f269a142c0eb89cb11dd000e026800700ea189c00180bd0f4215fc549826f00de03ccaac80e301a6005caa8894105361abc1128229029a0ad402090d902ca1b1402b83830bfa0fb43188ab5110e20b403489cb00a2018c0438085000a0af40ac4063879a46fc59186cf033e124423180631d8e164c7e240698f425544229809d237e2c8c24880691e1e37bc0d689b0829b15fc549800304de189c3d080bd04520a6c05c806f06320ab40a6883f24220cfca8695b30a0612441f694191999053631386af053615fc2718453013a405c2488fd512ce360205ec57f1526) (ReplayFast.packedGroup 6 0x285a07bc1490d8101de5d78063805a1dc400186270b021e243cf86b104da00b42c086270f3e000c3b887890d622afc0be800700b603bc079825b0ee20d5c13d8649068a17f427b838480b716043cf87710f121ac455f817d17f2142c3a984e504e6048444b800f04f659a41c2899f07c21afc1dd805b06824d3a016c79f00ee0454003823b049a0d3407b895721320bdc0a1802d00c62e8c40d80d30ee2056c3c48549030a0afc18d8129042e051c265868b17a5051e348814682b70d340018627043a0c6c80f40f780ee0454003909902861dc42c3878901ee1f7203bc14300060454003909904760d343b8807700e9051e322895480c71e7c00381152132093411d8143005a018c17b881b01a60d343b8807712ae051c3c48549030a0afc18d8129042e2ebc0ad86910c8a132c4b5415b8d1606020a3c23b049a426417b8003028d01de001800712e62532031c003000e426411d834d0ee2161c03a878912e60872016c003000e050c08a802d0476093484c80d3069a1dc447a8a1f07e6159c27c8863111a4b9c517806305ee255c37a80e51299018e3cf8a310dba062a016c003005a1e7c520402d80060454003814305b61dc43ac87130dba00b4512815b0f12152403b806282b74264126823b05ee189c3588147843a0c6cac4402d8ee2161c01641158f3e050c00181150f6e056c34881470376060456341bb8736060448f415b82b604520bcc3f326ce05e20d9c6c10e8224320c0c3f326ce12f40bcc847071a11120a1c03b02030404003403b800600e650b928b15b1001e313803902860604003909f110a1f12003c0390286189c0bc80390286001c0d9879f00060cec3138885213e0d343b8896903ba42649728605070a0e2407890310e9e22aca0a9411133e1fb41f088210076133424641b38c4e06cc00181b98f3e1ac20bcc34d0ee205e20d9c34d0ee21e240bcc1dd0795001e442909f0ee2000c52a879f000e05e42a4802d8f1219d40164179800e05e20cfc18b0d222e8c2e98bb28317287c5138a310d12174a0bcc759005a1a240bc41898aa62efa0bec58109c60ddc94d416b869a099c0a6d59b215222c41c38083025d00e63cf8143029a05ac5eb862713fa00e45d58691028e16dc1f98631111e520484c40398d16051c25e817d007206244898c3c831356e452f82cb07e63fca0bec68b11f6247c18e83f3255505ae0a6816a82f30b1405e8a2282d7000c519815b91e6281c50983f326ce1a24423887f02d505360a18bd70006285c498862713fa0d343b8803914e22fcc34884bd063a1c8445688af11122014315829f0c220984b3841478ada157c48f41438006074a08aca0b159a0e6c492410bac1e17ea068c32700eb01d499e94a32b3501d61c38385022a17c2034c8ed0999018e1f980bc805b28a42e98a24800f1b7437289ea8007001c5e180d10f422fcc016806300d2000c00b8ad8800700b4001807504ee547c411946903da15241b2879b15862fbc0858573175e1a24322410b8be220c203acbd70f322fbc5f486890696217495b4069802e2472031c063005a005c034835524e601d4a1840a584ee547c352810b0c3e393caf5407583161f62034c017123a00b2031c02d002e2d12025c359037100de30f81d9202a12ba016c0d10096029401680370f421e7c0318069028e1eac5e98bab18422f942b1807480d3034402580a5005a00dc0a1406381a202943d0879f009600b401b80030c4e1ea40348be9029a19dc031894a829b251c4b58843066101a6313879f0ae601a494783ed0ff625b201bc7a10f3e547c2a48573006e1a245d7806f07e60cc40dd40378f5630843ac88b91116235c4328bab079e2f4a016c0d10096029401687a10f3e00dc0a18b3f028f05e45d741438ee215cc270908f1b06181201bc02d0f421e7c0a180031b122fa433b8003006e0fcc4a541438f421e7c00186270ae64a3c03483ed12de00de3cb8921111222b45f4895b069625b2016c7a10f3e189c13b951f0d4a15cc016928d0f8a00dc0c4852b028500b613b946910460f5c295866d1a165904a4e9233005a2152052c0d10f4203440a380d1029a0292010c277006e56c4010877102b31d3c3a9899c814b1e7c0528bae829b034400180eb02b21e7c0258bd7029a2fca0acc6a5006d05363448bef177e01445f440ebab621ae4075403784ee208c3a283830bfa00dc40c404b81a21e7c02587a102b205340ad8baf17e605e61f9868917d20bec447884b11062f5c0b5c567097a16dc2cd414d81a21e7c025877102990566068879f00961e84001815902b62fa44a5896f0dba19dc031c95b07e6018a0adc57309c2360c54687f282b31dc43cf814d800609dca8f86a50c3e57ac33595351c9e14ac3828355070655bc9dd87d9067d012e06887a1009603443cf80a597e602945eb404b81a21e840688baf0096051e5eb879f0eb22f2c5f986dd097a0cf45df404b80060344085879f0ee2189c0258be90cf62e7440183f1111e212c0a38bd70c4a155c5df414792b63f8c4a8404b89c6024c93692770ea2117cad89025070e012c84b410b8d4a187ca3340f9aa020fe407c850a81a3005c001950a814b0fcc0be409d8dca279204bc6130e49000e00388e3000501de1f9809680eb19ec2dc406f8dba0342001c10b000501362db81b300ee18a2001c04d0006))) (q (ReplayFast.packedGroup 6 0x1b6c53041898ad617847e880eb19a1042e0108147005206040be84ab0ad619c43bf88c71106231444a86a90472047c12580132ab206240c58add0f961aec5fe810b0e3e0474a4b87d3009e0e0c13080091ff205b4a7e81f50dd2554c5cb8127171d042e1cf84b70215062e014817d0042051c35481890472092c009811f03022c24255856b0ce21dfc4638883117e1d5c4d287971422568ca85871f02b604740f48383001205b40fa84d70bf617b42e28bbe83132cdc2c6805483031dd434d81810eea4b2c34d8d850066580a0c0c2771b0905f60108bf482f708e412580131fd21c7c08e8c11100105ae2b7956882b7092c11c871f1fd2200438d412989c604a20a7c26d2635051e01087a4828732845be87612cc901ee1fb807a827f19c46368ca10fd610343c58cf311923292095c2770496581a094d4e52a4d045eaac8cd280f708e4125871f1405018e34f8b5a80c3008438987a480ab541cb3040518c36347a010c89917ae0144014802113de0142010c0210ee2160403187e92a4a07da028c055004201442bd83da80a30184014805500f601dc028407b8ee21a743d6924103923612028c7c714e2014434b8681141d0146389833b168a2efc5f48a17081a014418e822117de23246764061805200843b885810f121a7498d806300c201de3708a7080c3062403b806080c7138c54695590c39018625e8b45177e0cf45e5405580421e7c3b88029022e1aac03195050f12152402a84171952018463695c3251a328420680a50d021c1c3468fbc80c34d4c6238c6d19422c1454e875b081a1d9c26d86810dc233d40304055804200a4355950500c6045c3cf8055163a16dc49d928d18aa30ec052868100a224f2030c6c10bd6018202ac0210052045c35580630ee21e242a495050f3e015403d8c5d18f624e46618699081a47fc3b38c2f07da02940a7907880f701ec33185490472317463d8b17198604a409591ff014a419c38a412b8ece3084664861700c104a663d814f1926426c3c68c0e80f71d6c3ae8aee80ab00a435580212a0a018c08b879f00aa1b8403d8681155101ee36a86df0dc212f403d812915522a1c49c840d23fe0fb4403412994e62a2c052c61b012613ac38d407b8dc2178455489391522556c464837c80ab00a435580212a0a1f1c0108029022e1aaca8280630ee21e242a4805500f60a2409b877b014a1a045f440a597d212f41b680a519f24f6467a80eb881a2efa052d2d722c64a9499881d101360bd437683a510561f3203dc6c71612155403d85a924fd01562f080a50eb61d7402a8aeb0d0233fa052c4bd168a03ac34080a481d7322c19e8c76814b12f448088d7266221cc37486eb2a26176c5f740778bc21d7402a8cfa804300e43cf80210052018c03b813f00be1c6c006812909d204acb5740778f3e008401480770ee21aac96c4077814a1aec373402980062f82010c771004200a434e86190f121eb4031924110b207241d7899c80c71dc430c82770cb61c6a014cbd700720084031815b004200a43b883550d5608e403181570c361d3c98982d323aa15cc3e281030a922c2410b960f0c361d3c0a381430336304ca64800d25ae4d2425885c30a8e105482b8081008a204c03b40638052008435591d501d6161c1aa86ab0ee202943a7861b262629e41fb8063035103ae01086ab23aa161c014835500421aac8ea854916121dc4052874f0c364c4c0758143832e1c6a075cc1301d500a601080290286056e6c389388287583c01086ab23aa00a42b987c50206152458482170ee2050c293936d0b8617e4441814711ae1f9c66c41479b0e056a0a1c0210d56475401485730f8a152458482170ee22dec09f815b11ae051c43281430c71056e383875b0ae233a20a3cb7b0f8a4d242e187ff028d055e31c80330309051e08187e50e35050e1f68157175d04fe35581258472340405ed2cf23fd00a601086ab23aa2c2409285870d56029430d80bd14f20fdc01481a8824b1aac8ea85870d5647542a480a50c362e1c05e80eb8fd2583c2f0821701d61d7402a8ce281d74d24a5d814e817b1d3c0758733149e4f3a052c6ab23aa035431c4063805e53da010cb090ee2000c2b089fd0e5e2f3409f81432a3e09dc2a4802106aa208c0528a1900c60d5448495b120bd0086001872f2a3e15245e6813f0ac2268c01080638ae602f409240218006268c397951f0a921a945e6813f0ac2085c01085e100c6338c9a44143800604fc4fe85611612085c0ad8147017a040c4828cd90285056e001813f0ac2085c20b815b02d6000c0a1416b99ba2fa42068c7082b71d7466d8b07081a2bda0a3c57305ad050e3938124827f16ec4d44125a97632e208ac25d2c0a53ca080c3fb2ab103563b883fd09f655da05ec75b0eba2ba2031c05512a6276c06a806280ef052c2ad406393b62e0464d8c8712c631c40fc817a8007000c09f405b84fa0decaf6403b8eea0842001c7a1000500b63ac80bc800f0d340b59099047601d2001c03b0006001c01689730f8900ee080800397ae00b42db8baf0006001c016803b0b76189c4d9908301de016a016c007005a265c3cf8bd717e600b4031857b0ee21e2433a812500ee157c1f993670b9a12f442385c310ce110a031c063000604545e986dd033d048644682f8822b04543488baf17e6157c0c041158006) (q (ReplayFast.packedGroup 6 0x474012808d002a005cb02879f0e6a0a8400d86cd202a076a00dc01b0949045600b9605201245745e4923d0d9a12743a78749022a11ec2c293910a8d014e3cf80530986047c0c380b7835e0472046c05f27ed005600a879f00a61324112811f023a095c13386f1006600bc547848126c6071439486cb0cba077c15b405391fa047c08e4015844a023466a80150dfa0c0c39a4015844a023466a879f023e04746c6802f002a1bc4578825703463c5c83d92930e6a1bec300935900a6142c220858c811b1e7c08f811d1b1a095c8ae80870249014e12f858f24d247fc378964b03fe4c7c6f48fa11af63f0c799830b011a0a342358f6f00a621d410a913323f21eec1318c03016e3c2202ac055083e10e46954125a496092478b411d844a097400b94108233162423840d1802e2af205cc08300fa0d0202dc0172c3625c4188924e80ab3ba42168d28809725c4183924e807b086c04180af068100ee03f91f68053071c0e281df23b50086250870e803f1d2c0ac40078022003412e40038006001c00f80290c320f9a001c01f0006001c00b9613047e01541f34003800e007c1fa803b003e005c001879f004100ee003801f07ea001c3bb801f069a005c0018021213200bc01d8789007a012c1c4852104520f1201ec017213200bc8548223036a460201dc01f002e1ac2003c01f000e016c01e8028800f001c3ba80290c32007c1a6805b007609ec05c802f130e4b3446686388173007c1a6800700b600ec014827b15e6094c3ee40638f923c0c78787191db5001e003801f00c6427c2034007803e005c031909f069a4264072814d0ee2001c08f801f002e018c84f834d213203940a687712bf6154400f801700c6427c1a6909901ca05343b88007049e57ec109833b0b16097c35a8d4d1ede105c2168f6280c700a400f823f00b6018c123840680c7018c5fa40758fda285a031c029003e016c00b877100c60d3401e80d080c71dc41a68017110a426411f807480b7426400f4007802e000c003802187422f7a003c0170ee2001a00fc021027e0084914802900c61dd408c801f00b61eb4a9482510b02100430c806702ce2bb4067957880c700a402d8063023e1e9202dc02100b601863cf922880b7007c014823d00b600a40308619003e09440c2405b8052018430c87750232047405c811d0052018408c801f0b0a1eb412884010b0a1dd43d6869d1b0a002413e82510c320404abc8aed058e261c81880cf0196016c93983bd02da0b9c10c86090e1a51aa08ec029003e018430c82512bc5018603087a480f301e475280791b6a3812031c01f004200a408c877104a2018a030c01f004200a408c877104a255640304119804200e202ac74f00a902e601486d1003e00841288013023a32ba052c26913ad018eaac823d00c3004c08e8411267a0e1a02ac7772ab208bc009404b8eee012a010c01f048a00a200fc021014a007c2bc83db0042007c05287b50af2360c05c401f824a2c9401087a30232015400f84ec80ab00a4092811904720084052805500c21e74255812700c619c45d7814708161b1c5c38a2b0fd5051e11c824b155e186c46e85cb0b421c6caac8c96824f1e749a388bf10be1d5c48094ed11422f6c41d83ef17390466014806300aa04640a381271271051e08c812500420294014805500c21e742559347117e217c5d78797041a24e45d884f109e60fb4069823923fe092c15889c902d904660148063014a0154092802100c22ebc3ce81192a3a049c2559347118a22545f48bf3177e0ae45f74119895619c408c8127168a1f5a08cc4ab0ce224045a287ea80c3051c08c40558052029409284ab0042015412582391a364dec3ce9347117e217c03085b3003e249a030d37b16121d5c4508baf0e2e12fa02ac029014a0494255802100c619c402a879d268e22fc42f8a7107320184370893280c32c243eb87eb00c2240202ac57f00a9051e07783f719d5050e22b9136827f1e84914412b815647ba05cc0b90fea15e414a96512c120834a1741278c36115c02185cb10ee513c78b412591c60082052c02100f71e84a8540618c3611c2010c0a500c200844e94061800602940be8bcd00c22f4c1ce84ab0042047c03d812b029e1f144a2812519424d4c3b083d90fad0496354812480f70084030817d014a2f4c0018bcd023e4d4c2558fdf030201ec09385850f8a0f6409f412780f600840be8fdf09564d1c45f8003014a2f340308bd30302047c354823926a60e743ab824b166e004c38f8a750fa604741ae89a480f705f40528bb300423f7c2559347117e217c0018bcd00c22f4c0c086a9082e047c8ff83ed00f616143e28fb5081a48b4620407b800602940be8bcd00c22f4c12586a923fe186c0108fdf09564d1c46288950302105c338811f04720e7403d815b02f64b3c2808add2ab204746698143292e1784ad192bd070657e4130800902da0bac39a816b0dd2049c668414389564d1c462889526a606740a1804f070609847fc86cf0dd22a54093c12717650296052802124510296052817d0ad612ac0108029028e1aa408f82391a622fa4538950b0ec2055c98d861b0f8a1fbc36d8bee8217186c00240a5804248a40a3817d0ad612ac010802903021aa408f8671082e2c2408585850f8a33f47da87eb0312062c30d80a52d4247fa0c5c5351772) (ReplayFast.packedGroup 6 0x14c498810f21921e7c05c415183ea1fb44d9817d1a7e0544498885b02ea370c91881a71d5105f61b7829116364bc46a283a91a4a48c40878175122105ee0ac810d0cfe1b0c599416b9d920a4469741679e320a446aa415b82b2493c8449433044a00bc8c34159821a517c1ee958b0096285c8ee87ec825347740ba404b842a012a086ca172876586c09490ab06262fd4b3d810c825344a40948035052e0a747b790ab287601fc043879f0cb21e8426a8942825300246a682991af642aca1d812900fe021c3508d7d0f4213546b9871917e5011e2f780472a99055e7978fcf0c863eba0a7cf310c823ec20a6c6c91ff5052e2c88462828f026c0fe410386d250ba062c10301fe0314281411f835643545884101844626f2067c69d019d037e557954b0025033e3b887ad0c320fec0808755130e088c37940c7809a24b203dd5590715006e00d92bb125e0304576401b80f6031c576861b28e6037c127801b23fe1e04a85401b818e01ec30d8aed28e6006c12780df019e4e6c0a3824525e611d431b904d2a161e0c45a40c7819e006c06387a4819f01ec033860d24864d5c161820e818f019c0e2807b0c36091457680c7019e033481487550f0605cc005407b95da01ec08f824500ce037c0e280c7019e0634066880f0c6a1d543c18cae823f01ec08f806715da037c21a407b849e01ec00d87a500364e6c0a58147aa6202c40a3414b95da4e6c231939b00ce06342758dbf038a4e2c34180c30ede472c686414789aa54c2035d5b300d50516164810a82831c1c1898fe7000904fe00b805282570d3c4b8404b869e012a094c655062622c2093c00f2c7504762078378822b16442f0410981ea56745fc40d18eda54a205ad61b29f90186001945e8077143c28a8e9c805b1e8410b401580761e8c016846108b647fc0438081010a129c01995a30f3e1cd411292f105ca407400a833929f2569c10c8017057a57e4b00402d807600b439a84a708ba1be4030822300cb000c3a34061807600b439a89890c7200cc253845d0df21e7c030800300ca138ca0780b5047e55d48028af30ef214e4a9d40b58f3e023600184a480cb00ec0168735131249f2030c003007600b439a89890c72168c03a87a327fe21ec0199545094e117437c879f0ef249f408f853f246214042ba821700c246849a58245011901863d1803b005a1e7c08f8735094e117437c89890c72168c03a877924fa21ec019954527fe14fc2ba82170a020184068825e80c318e401995450f3e047c91880b5011a0c940c9871a805b1e8c08a93ff0b4600b49658619006655e489480610df2480a030c45d094e2652016c02d022a1e8c9ff80611b7e1c6c57695ad2be61172030c0650666093c0304065805a0454032811d021248c43d195f308ba1e7c10c81272b5904760c9871b2265019601681150f464ffc4cc90052be60192016c1150b461e8c9ff803b29ca04a49bc89992d12065492e900500261c6c31c875500ca089409583612b6641ec09f811d005a057445a402d8a0a1bbc2c0802c827f49944cc813f0a0a05045928b190b02052c4874141800605b4928413fac7203fa094d2f10e5653f422e8129047208f4ad64129a5e2045439594fd08ba0214040879f29ca168c3d193ff15f6004c2ef88452c9a031c09390732b59049e80e801702da542a08ac1150c3657c208ac72b02290496149829d1a6d047609795bb0259045631c803329f24bc4a7e88f924f903569bc83be80771e8c01d406d844e0d7a01dc89d23fe00cc24d845b00da186cb50915d099e138ca0780ad00ea00ec11192cf15f6030406380d50e8e05b428940d581aa56ecacb403b800622748ff849b0c36116cb5084e300da503c03a904d27ce00ec41740b79e4e144472c403b913a47fc24d861b08b65a84271806d281e01d43a68b150ede047c01d8011044a0edc0cc403b913a186c8ff849b08b65a84271806d281e01d43b984cf016602b48ae803b259e1fd406080c70e12023669a814b11ed01d63aa903b019a4b3a036c49b0f46133c05691ff0066126c22d861b00da1e8cadb95bb00761e7cb5096370b3a01d429295672952148caba808d0bba19bc01d8709025102369c48747048a29fa03ac49b23fe116c30d96a125361e7c394861b0d9e0894579871f2a1501b624d845b0bae2c52029c003065101364d781f917a500de02f82d4805b000c3bc402b8282051469940158f3e047c1128015257a02da00ac0150e461e7c08f8037022a1e8c04680150cea1e7c08e8025005e00aca72929325e23fe40e3802d002e1a8c00186c70f862f5c5f08be9175e1e9c30983f3089a0132016c1f50d66592c22380530a921f0c5eb8be1175e16dc1f982a7040a00b2029d4df00e900de3cf811f023a00ac3cf87a3011a045408f801500a604743598257005e09241b58ff10e9a00da029c0150d5204740068225002e0cd415282b1022a1e7c0e381af00da077c1da88a9229e0e0c93a82bb00a504563d1808d00360474019802b11fa4d8c240802b005e00346c681af0cba0b04ac04053800614b200dc79f023d00563d1879f044a023400a801700360b4403f8083010e4214267811f023a5814a2b800d116e06ba00dc79f023e08940468015002e515c19a9293023a00943cf96050582014c6c681af03be045400d86f9236e076a00dc225257a)))) (q (q (ReplayFast.packedGroup 6 0xf4048808d056608fc23e89072be5024630d95af23fe1db4815809324fa045c0ac8185012100f630d803d205602d4049c76d02221e7c22b814300a2033c43b8aed02023844275944524d900f63cf91ff0c3625940618429007a03b48ee88b50b0257cc049845702320acca98913681db1e7c30d95af23fe01fc328810b00a208940768400807b186c266803d00a1027e00b808d013e186cad78239155e09140a9876d02ae16942d587db2332063c0be41578c3608e404f81532a3e115c05ac0b51261054e30d95af155e1e7c23e892901da49f204fc61b2b5e08e4557879f0c7611f404f927d126203b630d80b501d904963118011059e0d6c09280432a1d053e59c943281e30d3c844824701e203843108b0b039104fe56f8acc825b263c06d8ab6825708e4914405d80ba428c0e1412586b60bba079c473245902666628817099a1ad404c815681db1c7c94d40c3806a23da05fc2f102a502ee2878300816b160493e4099829e18fc31e8f248123186405a866a8097073c17990cd028d006600c8eb880371b1c00d9490806740ec01983350a0d00f632887070042128404c88da806b056c1cb8035007a2fd201ac0350512000c855403d82b60e5449880350006012c0d88279007a091c1b5403d806a000c02581b10ea200f434e86a70c7100f60e8804b02122ebc5f980bb033500d60ad839512620244025803d00060f743fe803503a202fc18a96410256092434e81cc817f0244025803d00060f74844802f01c25024846834f0ffa07343b694cd0eaa104c27381c88123012c01e800307ba00d40e882890122423435a80350f0e1e84025803d00061ff405f83dd2112517c1a7809101c204fc0e982dd0ede139c30240bf807a000ca2f901b006900f60ad839717ea072c048803d02122b6201ec1d117e62ebc3d08bd7007a02ee0bc8be0807b072c56c803503a200f40ad87a101762f4c5d5855f0f0e1b0a05dc0350d3a093c0ad8be904ca00f414481d102b60cec538831d1cae0dc4789409182b60e54498403d82b60e54498804b007a093411d95d2807b07343d0804b012203b414481d10676000c33f81cd0212030c05d80f104b208a40ae803d006a07440ad82890006407c972818901e65d2c1904091851202ec02581cd03a20cec0848091000602fc092857b0b0604d497280852e96104c19641258512074419d80030a5a56740bb87ed0ede1e841b583b3063e062205fc289106e02ee0259005012302fc064836b0097072c56c403582b600d4149828b06de012c092901d1eb5012e01a829302b6012c1b9828b0512000c0488d351ce619fc05d892b248102ee0488d35051247740488035052634d405689810516056c1b98e7303da09941cb8003025a5cf40b184291ede331421187731eca0c84825409183a2012c144833a80970b6c0ad803506e60dbc1458293072a072c144800300960b941738d351eb639cc6e891250cfe024471680bb257e3aba025c1cb15b2056c01a837305160a4c1448003034a012c41e8d350cfe39ca0d2c15b006a0dbc145829303a20e5c1448003023a04947ad867f20b6507c1b5816306121d343a88f890d9e20643c48490806b069401a815b051234d40e8833b072a072c0eb8ad8834b072c56c81d91a82056c144800303b606940ad8397000656ac961842917e906960ec8d4102b60e5c1ca828900063aac0ee91250cfe3b2c70c81a512622fd44d981630cbe1e220eec1d91a82056c144800303b70474a2f91dc83b3074434b8bf283af08ec12695d31261012e1ee945f0095074e00183dd28be1ff409f8b39109e04aa079c0f306de245a0e6c1cd02b507460ad879f039b0e5c5fa41cb871e056a0c3c003030e2d3a0e4c34f05ba08944af4179897a1a5c2af8178837306e421441458e0e46fc18a81450bc5054e6a08d6b0c86360209fc30d26d2292a07ac4550f7a1b3204fc0170119016e1a7805a811b056c1c88ad880d301a409f80f5011901a604f813e80cf019c0348d0c81cf420c09f908f09c21dbc0738604827b140445a402b827a00ac0a94095812a017a04ec3c70139008e28580230189071603f914482a734740a98e52837b139c7f641bba72a43fc28541b7aa9e4e5420b801c836b3ecc9ec8fc6833f067c79b41af86e20dcc7be83e91e4d03ce3d88495086e10ac78f40d79a3235e428a8d668063035c1fb80f3255200c2031ca131e6a018a0d4c0c1036e248a0d3c4e10895068e47d86f712f500ce019837e80d7186c367810b0ca201aa0cfc0111526462204ec613013906761fb80d7005e03120bdc01711ed0316062850a80ab01540bd419b8f422f5a0a3c1cf028d0656001958a8323000c5e04103800652b2061c0c30205063600187e0831700443b441898a921232092c1251aae0a4478e4187800606f20c2c1011b0906065058003232e2c9a0bed22f29d1050e30d8043044a05f40a1962d22724d8a0bec4570fb60acc0c885aa82f73bec77884211a6505ae271927e82cf000c1f24059955e01642ea415b80062cca0acc5730b9d05463d0813f827e542a086c5a31fd9024604780911db5014e11e82512d0a004a018c031191d00f650b8159021a05ec3f6815102d64674361803d00a6234c3f087a11661014e3cf87e1166100f607680530f3e1e8401e4151821a05640bd81670fda056c0fa815101da) (q (ReplayFast.packedGroup 6 0x2b4802801d2d3e2702029c04300a60d3c001806900aa575c05887a127910156034805b00a901a602180ed00061e8408080e50171016e02180ed2112014c01a802d0006016c00b879f0f42027cba580fb1e6a27dc8f380e1023a40140344055808603b4844806d00a6018c016834f0006015408584750f3e1e84ba58b352b6e0304802962f00b201aa076c043005a03b43d0803300a60d3c0019089020200bc3cf893f024503b6214804280db010c01681290852010c01687a100da014c01a806301d904a6021806d00c600b40019089005e054c080810901ca02e40b4840100390396844815d025102e6031802d0006016c072814f02b602e474784271d2d056e79784271e55053e016800300b6350405c8d1c81cb000c02d814f01ca109469e80b91a2d0396031800300b603920a7c0630006016c216843f1e4a02e4745410180a600d4031802d01db0d3c00180171326206c0bd82171e6a132c0808d2d085a3bd2036c0430f4203b40214053806a42340bd881b069e000c4c9951500c600b402d8053099601b4236841f0872039669d8d1501730dcc0ad406daa2a094c9724063808600b4001805b069e005c844802f029e1dbc3d084290b9e393c28f86050f3e08a407280c1166a021405c974b082a01b43308062829f010c1a79089005e00b4001805b002e053c3b6841927b202048ee87832a9d053e20b84131136021413f8d9882475d2c59a40f1837a2cd2016c02d008605e4844834f0006005c502908d02521dbc3cf80f102461ac459a81bd0c6504a684480170cfe0d3c502919d2586053a016c0430f424224016908d000605e41a78017025225c41128246825301fc427812882fb1e04021402d82f200d440d817b021e010c00180532a2a00b20bcc787008505aeb07816b002e023410b816b002e338466f8b0911f61b844708179124905ae01a821702d627a46708cdf063a1b8456d897914aa05e62dd94ba82d7068c18e8f3482b33eb47e3842b1ae9055e8158042805700ac49841538f42010a0a8c753131a29f2039c2390e8e01ca0a2c0e300e240ea09ec083212903a626c806a807b00f42664063842e018a034c6970d1228e2019c03300d1039e75f8fcd0b2a3efa071c01106b64194112898d2c5d00ce847803301d200e42708573151a140c3b7803301d204f40718541287a039c07f40e38ae6000c3b78033034e547c98b40cf83ca033a019c03302760242019c03301c6138409e8573177a08d40dc41439ade16546ba403389c203a409e876f0ae600ca07ec7fb17dd03a6074857300061dbc084908f034e13840a1841481d3423c27080e901fa309a0a1c08521924c6209ec573251e18dc2e7412b8022188c00982cf104e1b4c253848a823f157c57141198f3e010a08bc09900d504466bf843b1a4d042e0808ef51e0610b469641018202109c2128d32820334ac21f8efa81db1e7c266407581da01d434994f081f7517c3fe84d481db1c4c03a84cd07ee1a243408bd8811301c428240758f4201d404481510f461a143408a1307fa08e468d408980ea19ec04440df80e201aa067c5910bcd03362c881a0817b169c5e540bb8b5a2f2a05bc5a3179502d62758bca8133139c5e5408f811e026204fc0171425026e3ad89ce813304e408f4097811a24b201dc0990076025c96f403b8c7a00ea04cc0bb25be14447db4097816e144431f8fb481272efc2ae8baf27ba2f82044c18d197501d60c68cc480e718dc15a407189c62f2a025c09b009500968d4901d004a4502036d55f00260dacae98d35018243c459a406b8b4a2f2a032d40f1795016627f831680a70d3c84481a92bad014669085951ab5013e3c688e509be237c47288e911d60d1c3b58096808b2efc5eb8be90b8a3ca2018c2ff006100f6304849d185500565e58059007a005411f812a802b005405e4043831a2fd200ac04302d6186c00a91ff0b4e01d4ad7801120ce27b401e8003019e1de200ac01100ca186cad791ff0086419c02780ed00a600440b5806b002a4ae4328870f056a01140418d1b0fea17a200ac0530022010c30d95af0f4601b400a85d500a101b6a2c8d0100e501ae02791ff0086419c008816b0c3600f4ad786cf0d9a01ac3d28015059a41ba035c9ed0169013e027805388b216c2027c61b2b5e010c0b591ff20ce014c028824500220a044f68965009e01ac3a6806d00e2024c2ff8d05036d01b63fa803880d7010c8ff90670c36091400882812b5e05ac0298051009e16844f68965007a196c4c3947300da14142a485ff0112027c04c86730e1e01ac04180e71355027e8ff83ed14760474a6b8187072608b43d74089828a07c4857935f0111013e029861b002a013c32d83dc80a3004430d926f233216ac06f8451019a167c0c981d511762ff2021c61b2b5e115c0288043061e0894557801324ee49b40c58197095a511c1d687c108d1016602c8bca812717a422f81ef01f6477409e405980b200f4122907280e3133404f86072c9a1412029c07100a5016601e861b2b5e0164af985bd012603b4802954081db00444f69240819f1fd4a8540938c3656bc02c95f30b7a08e438d809314fe005c0b5803d0f4a02d6682950a81274de44cc81970125016630d95af08ae050c3ed823900b1027e30184d281271754adf8834812300d450b403d813e1e7c3d091ff0c36) (ReplayFast.packedGroup 6 0x20420980010142028c115814d031a22f2016c00f00224854040807d27d201fc0ab870f000a08ac0224023803e13fc0078011010200040569669014211fc0a5921500fe008c9bc82cf00ea192c00240238002028c02980228057023404b890f097a0642011c07d0022033405081c30056049a00fc001015a028c0a9807d0142014c00885030a16120c00f80cd0386008c015c0410121007e05580a1227e003c015812b00860544362822b0bf9000608c8001005a0b3c0078011242a007c03f8004805b0464000800f00c25a1c021800f005a0184000968700ba00e4051815300be00c4053402d80c2007c000800f2d0e017401980370cea00b4051807d002202cc54f9295026a02dc58480ff018a022468483ed121e013c2da80fd12c502de0079687008502ce01b801f0d620174019800f00024de4051801102f609bcacd817701de051202fc02d00be0674053c4cd1831017608c805c80eb00440079215114d017601b80010102007c20a801100ea1ac4b4f8113014e517c0bd8153099a0174071903b20ca02dc05c40a7801e00049bc8225076d01ee3ad8bae80eb0204000801f006e01d420a8113047a003c008925d010201f403f815302fa02e4832870f104a1c2c02f810c80eb18dc01b40398232007c01b80390d6208f419d4039855e00de0088037001e000411e925d003e020403f81190e1e1c2c9bc819712e900de00f832f0002020403e969f2cd200ccaa781530166029c23a85e901be44fc0cb802b801e4de403e807f00222cd44b8962f059e00da000c1190056028c03e807b0002065c94a402b803e000403d954f065e028c03e8011025e00e4b4f8075005500e60298239007101ee000801f065e00cc02cd69f002f08e40484001800601f40518091025205540008033252a0402000c081003e1054008969f022600040a9805d09990006040801f082a044c053807d002e028c008800f0332041c000401f82ae0044007940902b60304aac801f021e01ec3aa80a7016609ec007955900a6050c0a780112812046402c80c3130501ee08780c104f6003c03d410f818209ec00795590346030413d80810022003ca04818f003e029c059805302ae050c0a7811900b30204b20956f1146095a00fc0c104f6003caac815702860044a04815b01460204087841302261d5402c8177003d043e060827b001e55640ab814300225024019969f0226030e0a1814f0232407c2998744818302040608413014606040ab8533029e043c0ba80c2818306040ab8143029e028c03e81a72d3e016401985c702de03020d3c1130166029c89f81570286053c02982568303056c81d4167942612f45054159942612f40c040a38146024208bc159022e35a42118d78822f10f49d540f58b8a2f5a051c0b10152020407a80330826044c007811f2a9e04a42018155014619440a9847f2716000c040945f044a004400788272a8a052c0448071243e02f207ac0a3016202a4040807f0022003c11c969f022610548268413029e04641388d990e1a120c3ec822506fe596c8f5405d822e08e407a969f09aa029c414814f02fa02e489f805d0ca2003c114822506fe1b3c0a580b6822f08e407a969f02a613540568195065d03d607a8153099903d6b4f84a1093e126c24e8085010e003c26089bf01ea017c0b3811702f609bc51e4117ad3e003c07a89bf002e069c2aa8085023e045c0d4411f82b6053ca214117826a045c5d78bd7122a047a0d4c5452d3e024a07ad21501e9069e4f086cd153d0696089803325c9010ea6e80428337066c02141a3961a010a0d0c5cf008503460688042827704ec0214197a3aa010a0cad51f0085064e83b8042831f194c021418da99a010a0c5d46b008506262c18042830f15ec02141858aee010a0bdc771008505a63b7804282b71db402141558d5a010a0a7c6a50085050e34e804282531aac02141098f12010a07bc5810085039e31b92e4804f010c8f7807f004e215c142869d2d3d025643c809481bb0fcc36e80f68137010c04d8101025215ec5df811900a604245f980e70086040404d81290af62efc5f4840d0d02105c7d7409b808604040948581175e15ec2c189f50a9204645eb8015977e000c599876b09b6014c0ca8bf315b200545f7878b0daa026c5f080dd24b1026e02186a5048a155404d401580861a945df81430dd2053c3d6801507da1714224414f97e62f8406e83f30dba0d4c38e41438086187c91b90370cad04a602180530252547c0ca4129808602440918cf70232014c5f48bf315b21a047e486ab17c204a45df840d082e3eaa094c04300662ebc3d083f30dba1a044fa80e106ca06ca091c043022200cc3d0811d975e157c5eb411180862efc3d0855317ad042602185490b02160c5d789f517c20fcc916886310922fa433d8fd8820301a44984025804a095a079c5670ada2e8a076c033082d039e355819481cb0fcc07940e187e6153a060c053007102e663c84cc813f06fc21f8431084a3562028c09f0172014406084390286348a060cf930b2a3ac2028c43f0862014205cc0b9087e10c46b040b99aea10e47cc409f82220e0421980e680db12f425c8a1a80d3014c046406380861db434e8d8480b70a141418083002204d202ad74b12060552029c017012100b60218017005a018c844805321fe477408480e102d2))) (q (ReplayFast.packedGroup 6 0x2ebc4fa84cd0cea2fa45eb8be115b2157c1f980e10292034c237809d257629c2007c19517d22efc2068153000a026c08c974b2b6e2efc0ca93d917ae2ccc2a981b5001e03d496196270179008e08c8bf2803b2f9425e8bce800b04640a9800a80030004002801f122900060a981190002002e5eb84bd17e50006005800102a600144fa811903ea026c813849b175e2f5cada887f10be4fbc07484f08017054c08e800582a6000c01180010ffa002c0028033003a4e6c012808902e604541558bbf0d86143c72e4025a73603bc10c400b800600140ca8033177e10345aa4005806604440ca80ed000202140018023001e2cca000c153003a065400580ed0066048c0018005023252fc9c5809b004e3ecc012807100ca420457d80012791009e01180ed0066109c5df82b101ad008e019891a8017001400f81950232002c0a994bf082a008c0af81a4804705a42a18545019e0262005c119004e002a007ce8d06e20dcc7be8f2706220f8a005c0290232065400f80050006048c0058419001e03ac74681af00a604640ca801f000600a404d80eb000a048c0058419005a08340118baf02ca04b471c402d96b227d425e8ba3168203945a54029832a2fa2011c173062e044a005c41902be078409a819f004e044a002c003023200140a994bf013621f410b81950066008c0078287001646743f8400f882a003a011c0f317ae12f42af8946801700c402986c3011a1df404b4005832a014c20c8029000a054c43e844f0016078c0f08003001e0a1c361808d1231002e8ed80030266008a002c02d02a6000c01481950832007c08c8133006e00140548113001600bc07c89cc806f4e2c43e881d00ca00dc9f9904f0a1500de01281168063517c90c402d82a6085a014c119004f054ca5f4023803e065400583170125007608c815300464e6ca5f815300464e6c0d081952a9e106405493f30039008e01181090e96065c0d08153003e065408c80272a9e13349ec974b2b6e02c4a5f89030052019c04384a103265a7c1438044804f04240a9874b0342007c0ca81650a0a009c018802d022a03d45428fd0805b04243a581a1003e06540168be117d2157433d8fb4805b40dc905806a80535d2cadb84d5093601aa013c1a1177d009607a8bbe8047008c08081090e921d2c0cb81a102a6007c0ca811900a6015c0a086510e0e0ad4003803f02ca4bd400988e70a0a003c25384d48047065c0d08153003e065408c8023147e134405791672716009420c802c804b014c00381348047065c0d0801f00a6001c27e8053003e0404084874b0342054c0ca81190306097411182b50152059420b8505005a4094007401f825206840ca81190336007c5d78bbf0a962fa420b855d1f6a1a045f9401f8252066c08487492b5e18e411c8153023217243498b9d096e026a00bc03502b1003e02c80010226406c00e40018232000c00080ad013601fc03e80a30002028400f8005004a009c011807f00fa028c00080a1003e00140128027001e005c0408415029e05c40244027801e4de4008813502d2071c078931512e10096008800f02a6014c083945f008d008e0128001015a009ca2f8022804f000400b8005004d00960518017000a009401b8017000a00040518ef708363bb4013c637080900960088005001e0004029801f079a028c0a98047020e5a1c00b80a1015600e401384bd159a2e8c012813701b205ac7154025800202ac0508011014602b400f800f02a60f34023800500a6041c00b80390076106c0458029080a08e401240278156028401d841b015a022c063804d008200a4012c027004900ee7468ddd1c723d8c09c81ab009626bc25a89a6807310bc21185f5039e0f340298011001e00c45668ba30ace011c0838039008600ec71882ab004d011e007809480872e8c0e78039007638541ba8b268077073c04780db2b4a372c4e2814680733a046d28df717ee11948f04025807237ec6d58e8d004a39c201cc0391e2a385c6e180251e4d00e60e782fd06ea00e46ee8e39119612ccb5440398836039c0144037885e108c0738ee8806315342a98ba280533e5c7198f8d1ebe3bb46eb8025891206ac025402380463df47bf841b1ef1008e0118f7b083a3dda011c42f08463dd200fc01f000202b404d8153006a059a00fc001015a026c0a980050142014c051808100fa004411c8041032a10140828029082a120c0cc801f0045005e0028001015a02040d08413003a005c2024005810201f403f8011001e00cc0a980050bd20094032819926f200c40cb945f0f7e5a1c4ba4031801e004403e8001000a022401280330102054c2f4806503324de402981270082037c038850300fe00c492e8c0501a22302018c011001e1ac4a04901e804b001404480ef0066000405680a302a606ec0408413023e01f42f4802517c219e45f48bd70cf6011a016cbe9177e00ec794402580221c6a002c001000a009401680ef047206ea016c0250002028405680052b92054c02981270082026c09f803500da040a012c001014202b400295c90102028c0a9807d0066104c28281c704aa007c04d8023814a12dc25e89b8803f381c6d9842300f10016007801101020004056801f2cd2028423f814b242a028c0a98033082602ac029807f005a008c28281c7227e04940188005023e0092018c07d021a) (q (ReplayFast.packedGroup 5 0x91425440058122001400081010312003cba5813501ee462426681c5001a105c004816102ba4b0c0058053056a001ca1187d11179003e00280010202003420b800902c205740c480f70016014c04d810b002e007415a800f010602140f7870f1e5217cc5eb400f806a105c04f92c3026a46241228057017e109c21f80191c75003600480010202062407b800b000a056c031800d001e19b4337861f11b2342c09a809b2312027a007c00500020404961800900c603dc0058013002a4b1c09a400d829e0242004c00500120c449fe4009800204040c4800500a6006c0ad80090c9e053c006800f2c4d00369c487550106032409a400980360004002810102c205740c492c30016014c0e08009026a0154042809b0826005c08f809b259e027a004c005000204040ae801b02b64b0c0b081c1031203dc00580530022003406480cb0236569c33387552922186430f9189170e027c04d95b7017a0004080818901ee01ec00489f50a922efc07a916317ad006e00080050202062407b92c3001600242a48053082e016c7f3801f0042589c09a8011001a0a1c06a8087027a0714182809b013e0fb48c4807320ce006c42080bb15c62eba010c001031203dc00580832e960a1c04d82392d3e027a005c0050002002c002800102c6014c0c28022802b40dc06480cb2312473c05d904300a1004e0008187200d0026004817f17e5002600482450121002e0b18130801301dc5f94005805214340488015025204640a980010016056c30c80630c7209d400480052e961a4c01e8587031600ac38d400b805204640a9801300160714002c0050135004e286841680170244012800b008200541258009047200a428681290232054c002809b2e9603ecadb90ef0042004c01680f51cba3ca4595402d816a01aa005c11902a600b4005809a805b024400a8245025204640a9802c804b024400a8245025204640a9802f004a00b60e2802c805f054c08c8053004745640568022805b12a4384402ba8e62f240b64015802a00a65df8001004f061c0804015802a054c000854900a601a45998be915b22f8449883470c2603dc33d89f5175e136c1f984f1035a218c43087950f220482012c053004700ac04d4015833604640a9800b005227d40118baf0232009400085490029008e0a9819b004600a44fa80010a922f84013873f01ba2eba014c00101ee0402013c9f5000215240378bae804b00040298187012d008e08c8bf30232054c048819b097a1e6c000854900a60234498813b030e00545d7401f82f20002007d74b002e026a000c0910006001404d8001003e065408c80530046003c01981530342) (ReplayFast.packedGroup 0 0xc08c8001004e00040bc8009000204040c4800b001e07140028091056a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39559 : (runProg 6 (evenMask 217) (s39559,get4 s39559 0) p39559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h69 h82 h94 h96 h97 h100 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u3 := (R (R (R (R Z4465 u32 32) u63 63) u96 96) u127 127)
  have u67 := (R (R (R (R Z4466 u32 32) u63 63) u96 96) u127 127)
  have u5 := (R (R (R (R Z4467 u32 32) u63 63) u96 96) u127 127)
  have good : Claims4 f s39559 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z782 u32 32),Z5107,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z5716 u63 63) u127 127),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2487,Z7060,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z322 71),Z3760,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z966 u67 67),Z5271,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5821,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u36 Z2672 36),Z7265,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z488,(R (R Z4783 u63 63) u127 127),Z488,Z488⟩,⟨(R u7 Z1149 7),Z5400,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z6713,Z2177,Z2177⟩,⟨Z2858,Z7480,Z2858,Z2858⟩⟩,⟨⟨(R Z621 u5 5),Z4941,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1387,(R (R Z5576 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2284,Z6883,Z2284,Z2284⟩,⟨(R u128 Z3102 128),Z7789,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),Z5151,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1822 36),Z5744,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2548 121),Z7117,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3818,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u82 Z997 82),Z5300,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u71 Z2013 71),(R (R Z5846 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2697,Z7299,Z2697,Z2697⟩⟩,⟨⟨Z525,(R (R Z4829 u32 32) u96 96),Z525,Z525⟩,⟨Z1201,(R (R Z5433 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2219,Z6771,Z2219,Z2219⟩,⟨(R Z2904 u64 64),Z7607,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4981 u32 32) u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u28 Z1414 28),(R (R Z5609 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2336,Z6906,Z2336,Z2336⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7813,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩⟩,⟨⟨⟨Z184,Z3647,Z184,Z184⟩,⟨(R u82 Z901 82),(R (R Z5191 u63 63) u127 127),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u36 Z1838 36),Z5769,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2623,Z7166,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z418 65),Z3860,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1051,Z5330,Z1051,Z1051⟩,⟨Z2058,Z5866,Z2058,Z2058⟩,⟨Z2743,Z7392,Z2743,Z2743⟩⟩,⟨⟨Z553,Z4862,Z553,Z553⟩,⟨(R Z1233 u96 96),Z5474,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2238,Z6816,Z2238,Z2238⟩,⟨(R u57 Z2945 57),Z7638,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5015,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1507 62),(R (R Z5625 u32 32) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2368 62),Z6944,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3376,Z7836,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z290,Z3710,Z290,Z290⟩,⟨Z917,(R (R Z5238 u32 32) u96 96),Z917,Z917⟩,⟨(R (R Z1922 u69 69) u97 97),Z5789,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2656,Z7227,Z2656,Z2656⟩⟩,⟨⟨Z469,(R (R Z4738 u32 32) u96 96),Z469,Z469⟩,⟨Z1080,Z5370,Z1080,Z1080⟩,⟨(R u121 Z2112 121),Z6335,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2787 62),Z7454,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z579,Z4892,Z579,Z579⟩,⟨Z1288,(R (R Z5512 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2254,Z6860,Z2254,Z2254⟩,⟨(R u57 Z3020 57),Z7713,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5053 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R (R (R Z5642 u32 32) u63 63) u96 96) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2448 u127 127),Z7027,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z788,(R (R Z5118 u32 32) u96 96),Z788,Z788⟩,⟨Z1765,Z5729,Z1765,Z1765⟩,⟨Z2498,Z7066,Z2498,Z2498⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3776,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z970,Z5279,Z970,Z970⟩,⟨(R u7 Z1984 7),Z5830,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u36 Z2678 36),Z7271,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z492,Z4795,Z492,Z492⟩,⟨(R u71 Z1165 71),Z5404,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6731,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z2873 u127 127),Z7484,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z629,Z4946,Z629,Z629⟩,⟨(R Z1391 u92 92),(R (R Z5585 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2291,Z6888,Z2291,Z2291⟩,⟨(R (R Z3121 u92 92) u122 122),Z7796,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z5164 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u36 Z1826 36),Z5748,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2581,Z7123,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z365 71),Z3825,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1003,(R (R Z5306 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u71 Z2021 71),(R (R Z5851 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2705,Z7328,Z2705,Z2705⟩⟩,⟨⟨Z535,(R (R Z4833 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1207 u32 32),(R (R Z5437 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2223,Z6785,Z2223,Z2223⟩,⟨(R u128 Z2912 128),Z7615,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z657,(R (R Z4985 u32 32) u96 96),Z657,Z657⟩,⟨Z1461,(R (R Z5613 u32 32) u96 96),Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),Z6912,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3322,Z7822,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3656,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R u82 Z905 82),Z5205,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1879,Z5775,Z1879,Z1879⟩,⟨Z2638,Z7194,Z2638,Z2638⟩⟩,⟨⟨(R u65 Z427 65),Z3864,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1058,(R (R Z5343 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2072,(R (R Z5870 u63 63) u127 127),Z2072,Z2072⟩,⟨Z2761,Z7419,Z2761,Z2761⟩⟩,⟨⟨Z557,Z4866,Z557,Z557⟩,⟨(R u57 Z1242 57),(R (R Z5487 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6832,Z2242,Z2242⟩,⟨(R u121 Z2955 121),Z7669,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z705,Z5019,Z705,Z705⟩,⟨(R u62 Z1519 62),(R (R Z5630 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2414,Z6983,Z2414,Z2414⟩,⟨Z3385,Z7844,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3716,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z940 u3 3),(R (R Z5242 u32 32) u96 96),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1928,Z5799,Z1928,Z1928⟩,⟨Z2660,Z7239,Z2660,Z2660⟩⟩,⟨⟨Z476,Z4745,Z476,Z476⟩,⟨(R u82 Z1114 82),Z5376,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2125 121),Z6345,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2825,Z7461,Z2825,Z2825⟩⟩,⟨⟨Z587,(R (R Z4897 u63 63) u127 127),Z587,Z587⟩,⟨(R u82 Z1322 82),(R (R Z5518 u32 32) u96 96),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2258,Z6866,Z2258,Z2258⟩,⟨(R u57 Z3033 57),Z7723,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5060 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5646 u32 32) u63 63) u96 96) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u127 127),Z7032,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3534,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z802,(R (R Z5123 u32 32) u96 96),Z802,Z802⟩,⟨Z1808,Z5733,Z1808,Z1808⟩,⟨Z2507,Z7078,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z337 7),Z3783,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z978 28),(R (R Z5284 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1992 7),Z5835,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u36 Z2682 36),Z7277,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4800 u32 32) u96 96),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u71 Z1172 71),(R (R Z5411 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,Z6749,Z2196,Z2196⟩,⟨(R Z2877 u127 127),Z7571,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z637,Z4955,Z637,Z637⟩,⟨(R u28 Z1397 28),(R (R Z5600 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2295,Z6893,Z2295,Z2295⟩,⟨(R u62 Z3181 62),Z7802,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3606,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),Z5175,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1830 36),(R (R Z5752 u63 63) u127 127),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2586 u18 18),Z7145,(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨(R u71 Z369 71),Z3829,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u82 Z1012 82),Z5310,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2030,Z5857,Z2030,Z2030⟩,⟨(R Z2715 u100 100),Z7372,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R Z543 u67 67),(R (R (R (R Z4837 u32 32) u63 63) u96 96) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1220,(R (R Z5441 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2228,Z6790,Z2228,Z2228⟩,⟨Z2923,Z7626,Z2923,Z2923⟩⟩,⟨⟨Z675,(R (R Z4989 u32 32) u96 96),Z675,Z675⟩,⟨Z1485,(R (R Z5617 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u62 Z2354 62),Z6924,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,Z7826,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3670,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u82 Z909 82),Z5214,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1897 u5 5),Z5780,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2644,Z7199,Z2644,Z2644⟩⟩,⟨⟨Z436,Z3874,Z436,Z436⟩,⟨(R Z1070 u69 69),(R (R Z5347 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2079 u100 100),Z6029,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7435,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4875 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1270 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2246,Z6848,Z2246,Z2246⟩,⟨(R u121 Z2962 121),Z7683,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z714 7),Z5034,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5634 u32 32) u96 96),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2427 u63 63),Z6990,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3415,Z7849,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3735,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z947,(R (R (R (R Z5246 u32 32) u63 63) u96 96) u127 127),Z947,Z947⟩,⟨Z1949,(R (R Z5806 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2664,Z7244,Z2664,Z2664⟩⟩,⟨⟨Z480,(R (R Z4750 u63 63) u127 127),Z480,Z480⟩,⟨(R u7 Z1135 7),Z5380,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2157,Z6611,Z2157,Z2157⟩,⟨Z2848,Z7466,Z2848,Z2848⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4903 u63 63) u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1347 28),(R (R Z5541 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2269,Z6872,Z2269,Z2269⟩,⟨(R u121 Z3048 121),Z7729,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z751 71),Z5077,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1724 36),(R (R Z5650 u32 32) u96 96),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2461,Z7038,Z2461,Z2461⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3548,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z808 u96 96),Z5138,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5738,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u121 Z2535 121),Z7105,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3805,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z988 28),Z5295,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1997 7),Z5840,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u36 Z2686 36),Z7286,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4812 u63 63) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1182,(R (R Z5417 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2212,Z6760,Z2212,Z2212⟩,⟨Z2888,Z7601,Z2888,Z2888⟩⟩,⟨⟨(R Z646 u69 69),Z4969,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 Z1404 28),(R (R Z5605 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2318,Z6897,Z2318,Z2318⟩,⟨(R u62 Z3192 62),Z7809,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3613,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u82 Z894 82),(R (R Z5182 u63 63) u127 127),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u36 Z1834 36),Z5759,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7154,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z3840,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1032,Z5316,Z1032,Z1032⟩,⟨(R u36 Z2042 36),(R (R Z5861 u63 63) u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2719,Z7381,Z2719,Z2719⟩⟩,⟨⟨Z547,(R (R Z4858 u63 63) u127 127),Z547,Z547⟩,⟨(R Z1229 u96 96),(R (R Z5463 u63 63) u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2234,Z6810,Z2234,Z2234⟩,⟨(R u57 Z2939 57),Z7632,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z680,Z5009,Z680,Z680⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5621 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2362 62),Z6938,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,Z7830,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z286,Z3677,Z286,Z286⟩,⟨(R u82 Z913 82),(R (R Z5221 u63 63) u127 127),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1911,(R (R Z5785 u63 63) u127 127),Z1911,Z1911⟩,⟨Z2649,Z7220,Z2649,Z2649⟩⟩,⟨⟨Z456,Z3878,Z456,Z456⟩,⟨(R Z1075 u69 69),(R (R (R (R Z5351 u32 32) u63 63) u96 96) u127 127),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2083,Z6111,Z2083,Z2083⟩,⟨(R u62 Z2780 62),Z7440,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z573,Z4887,Z573,Z573⟩,⟨(R u121 Z1277 121),(R (R Z5507 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2250 36),Z6856,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7701,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z5040,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1591,(R (R Z5638 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2432,Z7015,Z2432,Z2432⟩,Z3427⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3756,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z956,Z5264,Z956,Z956⟩,⟨Z1957,(R (R Z5813 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2668,Z7260,Z2668,Z2668⟩⟩,⟨⟨Z484,Z4769,Z484,Z484⟩,⟨(R u7 Z1143 7),(R (R Z5389 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2162,Z6683,Z2162,Z2162⟩,⟨Z2852,Z7471,Z2852,Z2852⟩⟩,⟨⟨Z599,(R (R Z4908 u32 32) u96 96),Z599,Z599⟩,⟨Z1381,Z5564,Z1381,Z1381⟩,⟨Z2275,Z6878,Z2275,Z2275⟩,⟨(R Z3069 u127 127),Z7772,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z771,Z5091,Z771,Z771⟩,⟨Z1756,Z5710,Z1756,Z1756⟩,⟨(R Z2477 u64 64),Z7048,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u32 32),Z5111,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1761 u97 97) u100 100),Z5722,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u128 Z2488 128),Z7061,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u71 Z330 71),Z3762,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z967 u67 67),Z5272,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5822 u63 63) u127 127),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u36 Z2674 36),Z7266,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z489,Z4791,Z489,Z489⟩,⟨(R u71 Z1158 71),Z5401,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6715,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z2863,Z7481,Z2863,Z2863⟩⟩,⟨⟨(R Z625 u5 5),Z4942,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1388 u92 92),Z5581,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2287,Z6884,Z2287,Z2287⟩,⟨(R u128 Z3103 128),Z7790,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5154,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u36 Z1823 36),Z5745,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2551 121),Z7119,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3822,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u82 Z999 82),Z5301,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u71 Z2016 71),Z5848,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2699,Z7300,Z2699,Z2699⟩⟩,⟨⟨Z526,(R (R Z4830 u32 32) u96 96),Z526,Z526⟩,⟨(R Z1203 u32 32),(R (R Z5434 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,Z6774,Z2220,Z2220⟩,⟨(R u128 Z2909 128),Z7608,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z652,(R (R Z4982 u32 32) u96 96),Z652,Z652⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5610 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2339,Z6909,Z2339,Z2339⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7814,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3649,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u82 Z902 82),(R (R Z5195 u32 32) u96 96),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u36 Z1839 36),Z5771,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2632,Z7167,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z421 65),Z3861,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1053,Z5336,Z1053,Z1053⟩,⟨Z2059,(R (R Z5867 u63 63) u127 127),Z2059,Z2059⟩,⟨Z2744,Z7393,Z2744,Z2744⟩⟩,⟨⟨(R u28 Z554 28),Z4863,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1234 u96 96),Z5478,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2239,Z6817,Z2239,Z2239⟩,⟨(R u57 Z2946 57),Z7639,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5016,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1509 62),(R (R Z5626 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,Z6967,Z2401,Z2401⟩,⟨Z3378,Z7838,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z291,Z3712,Z291,Z291⟩,⟨Z924,(R (R Z5239 u32 32) u96 96),Z924,Z924⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z5795 u63 63) u127 127),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2657,Z7231,Z2657,Z2657⟩⟩,⟨⟨Z470,Z4741,Z470,Z470⟩,⟨(R Z1101 u18 18),(R (R Z5372 u63 63) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2115 121),Z6337,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z2789 62),Z7456,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z581,(R (R Z4893 u63 63) u127 127),Z581,Z581⟩,⟨(R u28 Z1291 28),(R (R Z5514 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2255,Z6861,Z2255,Z2255⟩,⟨(R u57 Z3021 57),Z7714,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5056 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5643 u32 32) u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2449,Z7029,Z2449,Z2449⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3522,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z795,(R (R Z5120 u32 32) u96 96),Z795,Z795⟩,⟨(R u36 Z1770 36),Z5730,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u128 Z2499 128),Z7074,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z334,Z3778,Z334,Z334⟩,⟨(R u28 Z975 28),Z5281,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1986 7),(R (R Z5831 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2679,Z7273,Z2679,Z2679⟩⟩,⟨⟨Z493,Z4796,Z493,Z493⟩,⟨(R u71 Z1167 71),Z5405,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6732,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z2874,Z7485,Z2874,Z2874⟩⟩,⟨⟨Z631,Z4950,Z631,Z631⟩,⟨(R Z1392 u92 92),(R (R Z5586 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2292 u100 100),Z6889,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7798,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3586,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u65 Z849 65),Z5167,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1827 36),(R (R Z5749 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2582 u18 18),Z7124,(R Z2582 u18 18),(R Z2582 u18 18)⟩⟩,⟨⟨(R u71 Z366 71),Z3826,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1006,Z5307,Z1006,Z1006⟩,⟨(R u71 Z2022 71),(R (R Z5852 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2707,Z7330,Z2707,Z2707⟩⟩,⟨⟨Z538,(R (R Z4834 u32 32) u96 96),Z538,Z538⟩,⟨Z1209,(R (R Z5438 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2224,Z6786,Z2224,Z2224⟩,⟨(R u128 Z2913 128),Z7616,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z663,(R (R Z4986 u32 32) u96 96),Z663,Z663⟩,⟨Z1469,(R (R Z5614 u32 32) u96 96),Z1469,Z1469⟩,⟨(R (R Z2346 u110 110) u125 125),Z6913,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3326,Z7823,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3658,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u82 Z906 82),(R (R Z5207 u63 63) u127 127),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1893 u5 5),Z5776,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2640,Z7195,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1060,(R (R Z5344 u32 32) u96 96),Z1060,Z1060⟩,⟨Z2076,(R (R Z5871 u63 63) u127 127),Z2076,Z2076⟩,⟨Z2764,Z7421,Z2764,Z2764⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4867 u63 63) u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u57 Z1248 57),Z5488,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z6834,Z2243,Z2243⟩,⟨(R u121 Z2956 121),Z7672,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5020 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1520 62),(R (R (R (R Z5631 u32 32) u63 63) u96 96) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2423,Z6985,Z2423,Z2423⟩,⟨Z3386,Z7845,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3718,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z942 u3 3),(R (R Z5243 u32 32) u96 96),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1931,Z5800,Z1931,Z1931⟩,⟨Z2661,Z7240,Z2661,Z2661⟩⟩,⟨⟨Z477,Z4746,Z477,Z477⟩,⟨(R (R Z1126 u94 94) u118 118),Z5377,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z6465,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2826,Z7463,Z2826,Z2826⟩⟩,⟨⟨Z590,Z4898,Z590,Z590⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5519 u32 32) u96 96),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2259 36),Z6867,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u57 Z3034 57),Z7725,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z746 71),Z5070,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R (R Z5647 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u127 127),Z7033,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3545,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z805 u96 96),(R (R Z5124 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z5734,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨(R u57 Z2509 57),Z7080,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3784,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z979 28),(R (R Z5291 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1993 7),(R (R Z5836 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u36 Z2683 36),Z7278,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R Z515 u3 3),Z4802,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u71 Z1174 71),Z5412,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z6756,Z2198,Z2198⟩,⟨Z2878,Z7579,Z2878,Z2878⟩⟩,⟨⟨Z638,Z4960,Z638,Z638⟩,⟨(R u28 Z1398 28),(R (R Z5601 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2304,Z6894,Z2304,Z2304⟩,⟨(R u62 Z3182 62),Z7803,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3609,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u65 Z856 65),(R (R Z5177 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1831 36),Z5754,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u82 Z2590 82),Z7148,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨(R u71 Z370 71),Z3830,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1015,(R (R Z5311 u63 63) u127 127),Z1015,Z1015⟩,⟨(R u36 Z2031 36),Z5858,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2716 u100 100),Z7375,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R Z544 u67 67),Z4852,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1221,(R (R (R (R Z5442 u32 32) u63 63) u96 96) u127 127),Z1221,Z1221⟩,⟨Z2230,Z6791,Z2230,Z2230⟩,⟨(R u128 Z2924 128),Z7628,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z677,(R (R (R (R Z4990 u32 32) u63 63) u96 96) u127 127),Z677,Z677⟩,⟨Z1487,(R (R Z5618 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u62 Z2356 62),Z6925,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,Z7827,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3672,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u82 Z910 82),Z5215,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1899,Z5781,Z1899,Z1899⟩,⟨Z2645,Z7200,Z2645,Z2645⟩⟩,⟨⟨Z440,Z3875,Z440,Z440⟩,⟨(R Z1072 u69 69),(R (R Z5348 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2080,Z6031,Z2080,Z2080⟩,⟨(R (R Z2770 u118 118) u125 125),Z7436,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z564,(R (R Z4882 u63 63) u127 127),Z564,Z564⟩,⟨(R u121 Z1271 121),Z5495,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2247 36),Z6849,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u121 Z2963 121),Z7684,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5035 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5635 u32 32) u96 96),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2428,Z6991,Z2428,Z2428⟩,⟨Z3422,Z7850,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3739,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z948,Z5259,Z948,Z948⟩,⟨Z1950,Z5808,Z1950,Z1950⟩,⟨Z2665,Z7246,Z2665,Z2665⟩⟩,⟨⟨Z481,(R (R Z4755 u32 32) u96 96),Z481,Z481⟩,⟨(R u7 Z1137 7),(R (R Z5381 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2159,Z6639,Z2159,Z2159⟩,⟨(R Z2849 u63 63),Z7467,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z596 u92 92),Z4904,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1349 28),(R (R Z5550 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2271,Z6874,Z2271,Z2271⟩,⟨(R u121 Z3058 121),Z7732,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z754,Z5081,Z754,Z754⟩,⟨(R u36 Z1726 36),(R (R (R (R Z5651 u32 32) u63 63) u96 96) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2463,Z7042,Z2463,Z2463⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z809 u96 96),Z5141,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1819 36),Z5739,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2538 121),Z7107,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3806,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z989,Z5296,Z989,Z989⟩,⟨(R u71 Z2007 71),(R (R Z5842 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2693,Z7287,Z2693,Z2693⟩⟩,⟨⟨Z520,(R (R Z4813 u32 32) u96 96),Z520,Z520⟩,⟨Z1194,(R (R Z5418 u32 32) u96 96),Z1194,Z1194⟩,⟨Z2214,Z6761,Z2214,Z2214⟩,⟨Z2897,Z7602,Z2897,Z2897⟩⟩,⟨⟨(R Z647 u69 69),Z4972,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u28 Z1408 28),(R (R Z5606 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2320,Z6898,Z2320,Z2320⟩,⟨(R u62 Z3193 62),Z7810,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3620,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u82 Z895 82),Z5184,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u36 Z1835 36),(R (R Z5760 u63 63) u127 127),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2613,Z7156,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1044 u5 5),Z5320,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2044,(R (R Z5862 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2735,Z7382,Z2735,Z2735⟩⟩,⟨⟨(R u28 Z549 28),Z4859,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1230 u96 96),Z5466,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2235,Z6811,Z2235,Z2235⟩,⟨(R u57 Z2940 57),Z7634,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z683,Z5010,Z683,Z683⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5622 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),Z6939,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3372,Z7831,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z287,Z3696,Z287,Z287⟩,⟨(R u82 Z914 82),(R (R Z5222 u32 32) u96 96),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5786,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2651,Z7223,Z2651,Z2651⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨Z1076,Z5365,Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6321,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2781 62),Z7442,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z574,(R (R Z4888 u63 63) u127 127),Z574,Z574⟩,⟨(R u121 Z1279 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2251 36),Z6857,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7703,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5046 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1600 u96 96),(R (R Z5639 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2434,Z7017,Z2434,Z2434⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3757,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z958,Z5265,Z958,Z958⟩,⟨Z1963,(R (R Z5815 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u36 Z2669 36),Z7261,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z485,(R (R Z4771 u32 32) u96 96),Z485,Z485⟩,⟨(R u7 Z1145 7),Z5393,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,Z6689,Z2164,Z2164⟩,⟨Z2854,Z7472,Z2854,Z2854⟩⟩,⟨⟨Z609,(R (R Z4924 u32 32) u96 96),Z609,Z609⟩,⟨Z1384,(R (R Z5565 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2278,Z6879,Z2278,Z2278⟩,⟨Z3071,Z7777,Z3071,Z3071⟩⟩,⟨⟨Z773,Z5095,Z773,Z773⟩,⟨Z1757,Z5712,Z1757,Z1757⟩,⟨(R Z2480 u64 64),Z7049,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3510,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z784 u32 32),(R (R Z5116 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5724 u63 63) u127 127),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2489,Z7063,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z331 71),Z3763,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z968 u67 67),Z5273,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1977,Z5825,Z1977,Z1977⟩,⟨(R u36 Z2676 36),Z7267,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨Z490,Z4793,Z490,Z490⟩,⟨(R u71 Z1161 71),(R (R Z5402 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6716,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z2864,Z7482,Z2864,Z2864⟩⟩,⟨⟨Z626,Z4944,Z626,Z626⟩,⟨(R Z1389 u92 92),Z5582,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2289 u100 100),Z6885,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3105,Z7792,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3570,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z5156 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u36 Z1824 36),(R (R Z5746 u63 63) u127 127),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2556 u97 97),Z7120,(R Z2556 u97 97),(R Z2556 u97 97)⟩⟩,⟨⟨(R u71 Z363 71),Z3823,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u82 Z1000 82),Z5304,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u71 Z2018 71),(R (R Z5849 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2701,Z7302,Z2701,Z2701⟩⟩,⟨⟨Z529,(R (R Z4831 u32 32) u96 96),Z529,Z529⟩,⟨Z1205,(R (R Z5435 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2221,Z6775,Z2221,Z2221⟩,⟨Z2910,Z7613,Z2910,Z2910⟩⟩,⟨⟨Z653,(R (R Z4983 u32 32) u96 96),Z653,Z653⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5611 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6910,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7815,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3651,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u82 Z903 82),Z5197,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u36 Z1844 36),Z5772,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2634,Z7169,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z422 65),Z3862,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1054,(R (R Z5341 u32 32) u96 96),Z1054,Z1054⟩,⟨Z2070,(R (R Z5868 u63 63) u127 127),Z2070,Z2070⟩,⟨Z2757,Z7395,Z2757,Z2757⟩⟩,⟨⟨Z555,Z4864,Z555,Z555⟩,⟨Z1235,(R (R Z5480 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2240,Z6825,Z2240,Z2240⟩,⟨(R u57 Z2947 57),Z7662,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5017,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1510 62),(R (R Z5627 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,Z6971,Z2402,Z2402⟩,⟨Z3382,Z7842,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z292,Z3713,Z292,Z292⟩,⟨Z926,(R (R Z5240 u32 32) u96 96),Z926,Z926⟩,⟨Z1924,Z5797,Z1924,Z1924⟩,⟨Z2658,Z7234,Z2658,Z2658⟩⟩,⟨⟨Z472,Z4742,Z472,Z472⟩,⟨(R u82 Z1103 82),Z5374,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2119 121),Z6339,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z2790 62),Z7458,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z583,Z4894,Z583,Z583⟩,⟨(R u28 Z1300 28),(R (R Z5515 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2256 36),Z6864,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u57 Z3022 57),Z7716,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z740 71),Z5058,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1605 u127 127),(R (R Z5644 u32 32) u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2450 u127 127),Z7030,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z797,(R (R Z5121 u32 32) u96 96),Z797,Z797⟩,⟨(R u36 Z1773 36),(R (R Z5731 u63 63) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u128 Z2500 128),Z7075,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u7 Z335 7),Z3780,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z976,Z5282,Z976,Z976⟩,⟨(R u7 Z1987 7),Z5833,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u36 Z2680 36),Z7274,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z500,Z4797,Z500,Z500⟩,⟨(R u71 Z1169 71),(R (R Z5407 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,Z6733,Z2189,Z2189⟩,⟨(R Z2875 u127 127),Z7486,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z632,(R (R Z4951 u63 63) u127 127),Z632,Z632⟩,⟨Z1393,(R (R Z5598 u32 32) u96 96),Z1393,Z1393⟩,⟨(R Z2293 u100 100),Z6890,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7799,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),Z5168,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1828 36),Z5750,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2584 u18 18),Z7126,(R Z2584 u18 18),(R Z2584 u18 18)⟩⟩,⟨⟨(R u71 Z367 71),Z3827,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u82 Z1008 82),Z5308,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u71 Z2023 71),Z5854,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2710,Z7332,Z2710,Z2710⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4835 u32 32) u96 96),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1212,(R (R Z5439 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2225,Z6788,Z2225,Z2225⟩,⟨(R u128 Z2921 128),Z7623,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z667,(R (R Z4987 u32 32) u96 96),Z667,Z667⟩,⟨Z1472,(R (R Z5615 u32 32) u96 96),Z1472,Z1472⟩,⟨(R Z2347 u125 125),Z6915,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3328,Z7824,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z247,Z3663,Z247,Z247⟩,⟨(R u82 Z907 82),(R (R Z5209 u32 32) u96 96),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1894 u5 5),Z5777,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2642,Z7197,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z430 65),Z3868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1064,(R (R Z5345 u32 32) u96 96),Z1064,Z1064⟩,⟨(R Z2077 u100 100),(R (R Z5872 u63 63) u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7423,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z560 28),Z4869,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1265 121),Z5491,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2244 36),Z6835,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u121 Z2957 121),Z7673,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z710 7),Z5026,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R (R Z5632 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2425 u63 63),Z6987,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3388,Z7846,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3719,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z943 u3 3),(R (R Z5244 u32 32) u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1937,(R (R Z5801 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2662,Z7241,Z2662,Z2662⟩⟩,⟨⟨Z478,Z4747,Z478,Z478⟩,⟨Z1129,Z5378,Z1129,Z1129⟩,⟨(R Z2131 u97 97),Z6507,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2831,Z7464,Z2831,Z2831⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4900 u63 63) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1341,(R (R (R (R Z5520 u32 32) u63 63) u96 96) u127 127),Z1341,Z1341⟩,⟨(R u36 Z2260 36),Z6868,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u121 Z3046 121),Z7726,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5072 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R Z5648 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2454,Z7034,Z2454,Z2454⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨Z806,(R (R Z5125 u32 32) u96 96),Z806,Z806⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z5736,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨(R u57 Z2512 57),Z7100,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3789,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z980,Z5293,Z980,Z980⟩,⟨(R u7 Z1995 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2684,Z7283,Z2684,Z2684⟩⟩,⟨⟨(R Z517 u3 3),Z4806,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u71 Z1175 71),(R (R Z5414 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z6757,Z2207,Z2207⟩,⟨Z2884,Z7584,Z2884,Z2884⟩⟩,⟨⟨Z641,(R (R Z4965 u63 63) u127 127),Z641,Z641⟩,⟨(R u28 Z1402 28),(R (R Z5602 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2310,Z6895,Z2310,Z2310⟩,⟨(R u62 Z3183 62),Z7806,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,⟨(R u82 Z891 82),Z5178,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R u36 Z1832 36),Z5757,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u82 Z2596 82),Z7151,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨Z386,Z3833,Z386,Z386⟩,⟨(R Z1021 u92 92),(R (R Z5312 u63 63) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2038,(R (R Z5859 u63 63) u127 127),Z2038,Z2038⟩,⟨(R Z2717 u100 100),Z7378,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R Z545 u67 67),Z4853,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1224,Z5457,Z1224,Z1224⟩,⟨Z2232,Z6807,Z2232,Z2232⟩,⟨(R Z2927 u118 118),Z7630,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z678,Z5002,Z678,Z678⟩,⟨Z1490,(R (R Z5619 u32 32) u96 96),Z1490,Z1490⟩,⟨(R u62 Z2358 62),Z6927,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3353,Z7828,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3674,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u82 Z911 82),Z5216,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1900,(R (R Z5782 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2646,Z7201,Z2646,Z2646⟩⟩,⟨⟨Z452,Z3876,Z452,Z452⟩,⟨(R Z1073 u69 69),(R (R Z5349 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2081 u100 100),Z6041,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 Z2774 62),Z7437,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u28 Z565 28),Z4885,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 Z1274 121),(R (R Z5502 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,Z6852,Z2248,Z2248⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7687,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z5037,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u63 63),(R (R Z5636 u32 32) u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2429,Z7009,Z2429,Z2429⟩,⟨Z3424,Z7851,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3750,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z950,Z5261,Z950,Z950⟩,⟨Z1951,Z5809,Z1951,Z1951⟩,⟨Z2666,Z7247,Z2666,Z2666⟩⟩,⟨⟨Z482,Z4761,Z482,Z482⟩,⟨(R u7 Z1139 7),Z5382,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2160,Z6647,Z2160,Z2160⟩,⟨(R Z2850 u63 63),Z7469,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z597 u92 92),Z4906,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1358,Z5552,Z1358,Z1358⟩,⟨Z2272,Z6875,Z2272,Z2272⟩,⟨(R u121 Z3059 121),Z7769,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z758,(R (R Z5087 u63 63) u127 127),Z758,Z758⟩,⟨Z1729,(R (R (R (R Z5652 u32 32) u63 63) u96 96) u127 127),Z1729,Z1729⟩,⟨Z2472,Z7045,Z2472,Z2472⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3563,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z810 u96 96),Z5142,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1820 36),Z5740,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2542 121),Z7111,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3808,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z990 28),(R (R Z5297 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2010 71),Z5844,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2694,Z7288,Z2694,Z2694⟩⟩,⟨⟨Z522,(R (R Z4827 u32 32) u96 96),Z522,Z522⟩,⟨Z1195,(R (R Z5430 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2216,Z6762,Z2216,Z2216⟩,⟨(R Z2899 u64 64),Z7603,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4978 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u28 Z1409 28),(R (R (R (R Z5607 u32 32) u63 63) u96 96) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2332,Z6899,Z2332,Z2332⟩,⟨(R (R u62 Z3194 62) u64 64),Z7811,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨Z179,Z3644,Z179,Z179⟩,⟨(R u82 Z897 82),Z5185,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u36 Z1836 36),Z5761,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2619,Z7157,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z398 1),Z3858,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1046 u5 5),(R (R Z5326 u63 63) u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u36 Z2047 36),Z5864,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2740,Z7388,Z2740,Z2740⟩⟩,⟨⟨Z551,Z4860,Z551,Z551⟩,⟨Z1231,Z5467,Z1231,Z1231⟩,⟨Z2236,Z6813,Z2236,Z2236⟩,⟨(R u57 Z2942 57),Z7635,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z689,Z5013,Z689,Z689⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5623 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),Z6941,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3373,Z7832,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z288,Z3707,Z288,Z288⟩,⟨(R u82 Z915 82),(R (R Z5236 u32 32) u96 96),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z5787 u63 63) u127 127),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2652,Z7224,Z2652,Z2652⟩⟩,⟨⟨Z461,Z3881,Z461,Z461⟩,⟨Z1078,Z5366,Z1078,Z1078⟩,⟨(R u57 Z2089 57),Z6323,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2783 62),Z7443,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z576,Z4890,Z576,Z576⟩,⟨(R u121 Z1280 121),(R (R Z5510 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2252,Z6858,Z2252,Z2252⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7707,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5050 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5640 u32 32) u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2438,Z7018,Z2438,Z2438⟩,Z3430⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3758,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z961,Z5266,Z961,Z961⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5816 u63 63) u127 127),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2670,Z7262,Z2670,Z2670⟩⟩,⟨⟨Z486,Z4774,Z486,Z486⟩,⟨(R u7 Z1146 7),Z5395,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,Z6695,Z2166,Z2166⟩,⟨Z2855,Z7473,Z2855,Z2855⟩⟩,⟨⟨Z615,Z4935,Z615,Z615⟩,⟨Z1385,(R (R Z5571 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2280,Z6880,Z2280,Z2280⟩,⟨(R u28 Z3091 28),Z7778,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z779 u32 32),Z5098,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1758,Z5714,Z1758,Z1758⟩,⟨Z2485,Z7051,Z2485,Z2485⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z785,(R (R Z5117 u32 32) u96 96),Z785,Z785⟩,⟨(R Z1763 u97 97),Z5725,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u128 Z2497 128),Z7064,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3775,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z969 u67 67),(R (R Z5276 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1981 7),(R (R Z5827 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2677,Z7270,Z2677,Z2677⟩⟩,⟨⟨Z491,Z4794,Z491,Z491⟩,⟨(R u71 Z1163 71),Z5403,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u122 122),Z6727,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2872 u127 127),Z7483,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z628,Z4945,Z628,Z628⟩,⟨(R Z1390 u92 92),(R (R Z5583 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2290 u100 100),Z6886,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u128 Z3114 128),Z7793,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3583,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5158,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u36 Z1825 36),Z5747,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2560,Z7121,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z364 71),Z3824,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1002,Z5305,Z1002,Z1002⟩,⟨(R u71 Z2019 71),Z5850,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2703,Z7303,Z2703,Z2703⟩⟩,⟨⟨Z531,(R (R Z4832 u32 32) u96 96),Z531,Z531⟩,⟨(R Z1206 u32 32),(R (R Z5436 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2222,Z6777,Z2222,Z2222⟩,⟨Z2911,Z7614,Z2911,Z2911⟩⟩,⟨⟨Z654,(R (R Z4984 u32 32) u96 96),Z654,Z654⟩,⟨Z1447,(R (R Z5612 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2344 u110 110) u125 125),Z6911,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3318,Z7818,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3653,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u82 Z904 82),Z5204,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1871,(R (R Z5773 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2635,Z7191,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z424 65),Z3863,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1056,(R (R Z5342 u32 32) u96 96),Z1056,Z1056⟩,⟨Z2071,Z5869,Z2071,Z2071⟩,⟨Z2758,Z7397,Z2758,Z2758⟩⟩,⟨⟨(R u28 Z556 28),Z4865,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u57 Z1239 57),Z5481,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z6831,Z2241,Z2241⟩,⟨(R u57 Z2948 57),Z7668,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5018,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 Z1518 62),(R (R Z5629 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2406,Z6981,Z2406,Z2406⟩,⟨Z3384,Z7843,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z293,Z3715,Z293,Z293⟩,⟨(R Z938 u3 3),(R (R Z5241 u32 32) u96 96),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1925,Z5798,Z1925,Z1925⟩,⟨Z2659,Z7237,Z2659,Z2659⟩⟩,⟨⟨Z473,Z4743,Z473,Z473⟩,⟨(R u82 Z1108 82),Z5375,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2121 121),Z6343,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 Z2792 62),Z7459,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z585,Z4895,Z585,Z585⟩,⟨(R Z1313 u18 18),(R (R Z5517 u32 32) u96 96),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u36 Z2257 36),Z6865,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u57 Z3032 57),Z7717,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z742 71),Z5059,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5645 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2451 u127 127),Z7031,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,(R (R Z5122 u32 32) u96 96),Z799,Z799⟩,⟨(R Z1791 u3 3),Z5732,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2502 u110 110),Z7077,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z336 7),Z3782,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z977,Z5283,Z977,Z977⟩,⟨(R u7 Z1990 7),(R (R Z5834 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2681,Z7276,Z2681,Z2681⟩⟩,⟨⟨Z503,(R (R Z4798 u63 63) u127 127),Z503,Z503⟩,⟨(R u71 Z1171 71),Z5410,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,Z6744,Z2194,Z2194⟩,⟨(R Z2876 u127 127),Z7488,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z635,(R (R Z4953 u32 32) u96 96),Z635,Z635⟩,⟨(R u28 Z1396 28),(R (R Z5599 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2294 u100 100),Z6892,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7801,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3595,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u65 Z853 65),Z5174,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1829 36),(R (R Z5751 u63 63) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2585 u18 18),Z7127,(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨(R u71 Z368 71),Z3828,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u82 Z1009 82),(R (R Z5309 u63 63) u127 127),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z2024,Z5855,Z2024,Z2024⟩,⟨(R Z2713 u100 100),Z7351,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R Z541 u67 67),(R (R Z4836 u32 32) u96 96),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1215,(R (R Z5440 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2226,Z6789,Z2226,Z2226⟩,⟨(R u128 Z2922 128),Z7625,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z669,(R (R Z4988 u32 32) u96 96),Z669,Z669⟩,⟨Z1484,(R (R (R (R Z5616 u32 32) u63 63) u96 96) u127 127),Z1484,Z1484⟩,⟨(R u62 Z2351 62),Z6916,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3335,Z7825,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z267,Z3666,Z267,Z267⟩,⟨(R u82 Z908 82),Z5211,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1895 u5 5),(R (R Z5778 u63 63) u127 127),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2643,Z7198,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z431 65),Z3873,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1067,(R (R Z5346 u32 32) u96 96),Z1067,Z1067⟩,⟨(R Z2078 u100 100),Z5999,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7433,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z562 28),Z4874,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1268 121),Z5492,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,Z6837,Z2245,Z2245⟩,⟨(R u121 Z2961 121),Z7681,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z713 7),Z5029,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1574 u32 32),(R (R Z5633 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2426 u63 63),Z6988,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3390,Z7848,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3733,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z945,(R (R Z5245 u32 32) u96 96),Z945,Z945⟩,⟨Z1945,Z5804,Z1945,Z1945⟩,⟨Z2663,Z7243,Z2663,Z2663⟩⟩,⟨⟨Z479,Z4749,Z479,Z479⟩,⟨(R u7 Z1132 7),Z5379,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z6603,Z2145,Z2145⟩,⟨(R Z2846 u63 63),Z7465,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z594,(R (R Z4902 u63 63) u127 127),Z594,Z594⟩,⟨(R u28 Z1346 28),Z5532,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2262 36),Z6869,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u121 Z3047 121),Z7728,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5075 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1723 36),(R (R (R (R Z5649 u32 32) u63 63) u96 96) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2459,Z7036,Z2459,Z2459⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3547,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z807 u96 96),(R (R (R (R Z5126 u32 32) u63 63) u96 96) u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R Z5737 u63 63) u127 127),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R u57 Z2518 57),Z7103,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3801,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z987 28),Z5294,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1996 7),Z5839,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u36 Z2685 36),Z7285,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R Z518 u3 3),Z4807,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1177,(R (R Z5416 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2210,Z6759,Z2210,Z2210⟩,⟨Z2885,Z7586,Z2885,Z2885⟩⟩,⟨⟨Z644,(R (R Z4966 u32 32) u96 96),Z644,Z644⟩,⟨(R u28 Z1403 28),(R (R Z5603 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2316,Z6896,Z2316,Z2316⟩,⟨(R u62 Z3191 62),Z7808,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3611,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u82 Z892 82),Z5181,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u36 Z1833 36),Z5758,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u82 Z2602 82),Z7153,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,⟨Z1023,(R (R Z5314 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u36 Z2041 36),Z5860,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2718 u100 100),Z7379,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨Z546,Z4856,Z546,Z546⟩,⟨Z1227,Z5460,Z1227,Z1227⟩,⟨Z2233,Z6809,Z2233,Z2233⟩,⟨(R u57 Z2938 57),Z7631,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z679,Z5005,Z679,Z679⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5620 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2360 62),Z6928,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3355,Z7829,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3675,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u82 Z912 82),Z5218,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1905,Z5783,Z1905,Z1905⟩,⟨Z2647,Z7216,Z2647,Z2647⟩⟩,⟨⟨Z453,Z3877,Z453,Z453⟩,⟨(R Z1074 u69 69),(R (R Z5350 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2082 u100 100),Z6043,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 Z2777 62),Z7439,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u28 Z566 28),Z4886,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1276 121),(R (R Z5505 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2249,Z6854,Z2249,Z2249⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7700,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z5039,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1590,(R (R (R (R Z5637 u32 32) u63 63) u96 96) u127 127),Z1590,Z1590⟩,⟨Z2431,Z7012,Z2431,Z2431⟩,⟨Z3425,Z7852,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3754,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z952,Z5262,Z952,Z952⟩,⟨Z1954,(R (R Z5810 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2667,Z7257,Z2667,Z2667⟩⟩,⟨⟨Z483,(R (R Z4767 u63 63) u127 127),Z483,Z483⟩,⟨(R u7 Z1141 7),Z5384,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,Z6675,Z2161,Z2161⟩,⟨(R Z2851 u63 63),Z7470,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z598 u92 92),Z4907,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1378,(R (R Z5558 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2274,Z6876,Z2274,Z2274⟩,⟨(R u121 Z3060 121),Z7771,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z762,(R (R Z5089 u32 32) u96 96),Z762,Z762⟩,⟨Z1755,Z5709,Z1755,Z1755⟩,⟨(R Z2475 u64 64),Z7046,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,Z5150,Z811,Z811⟩,⟨(R u36 Z1821 36),Z5741,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u121 Z2544 121),Z7114,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3809,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z993 u18 18),Z5299,(R Z993 u18 18),(R Z993 u18 18)⟩,⟨(R u71 Z2012 71),Z5845,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2696,Z7289,Z2696,Z2696⟩⟩,⟨⟨Z523,(R (R Z4828 u32 32) u96 96),Z523,Z523⟩,⟨Z1198,(R (R Z5432 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2217,Z6764,Z2217,Z2217⟩,⟨(R Z2900 u64 64),Z7605,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4980 u32 32) u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u28 Z1410 28),(R (R Z5608 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2334,Z6900,Z2334,Z2334⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7812,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩⟩,⟨⟨⟨Z181,Z3645,Z181,Z181⟩,⟨(R u82 Z899 82),(R (R Z5189 u63 63) u127 127),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u36 Z1837 36),(R (R Z5767 u63 63) u127 127),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2620,Z7163,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z415 65),Z3859,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1049 u5 5),(R (R Z5327 u32 32) u96 96),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2054,(R (R Z5865 u63 63) u127 127),Z2054,Z2054⟩,⟨Z2741,Z7390,Z2741,Z2741⟩⟩,⟨⟨(R u28 Z552 28),Z4861,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1232 u96 96),(R (R Z5472 u63 63) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2237,Z6814,Z2237,Z2237⟩,⟨(R u57 Z2943 57),Z7636,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z699 u94 94),Z5014,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1499 u125 125),(R (R (R (R Z5624 u32 32) u63 63) u96 96) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2367 62),Z6942,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3375,Z7835,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z289,Z3708,Z289,Z289⟩,⟨(R u82 Z916 82),(R (R Z5237 u32 32) u96 96),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1921 u69 69),(R (R Z5788 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2655,Z7225,Z2655,Z2655⟩⟩,⟨⟨Z467,Z4736,Z467,Z467⟩,⟨Z1079,Z5369,Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z6333,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z2786 62),Z7453,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z577,Z4891,Z577,Z577⟩,⟨Z1282,(R (R Z5511 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u36 Z2253 36),Z6859,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3018,Z7708,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z733 71),Z5052,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5641 u32 32) u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2440,Z7021,Z2440,Z2440⟩,Z3441⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3759,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z964 u67 67),(R (R Z5267 u63 63) u127 127),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5820,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2671,Z7263,Z2671,Z2671⟩⟩,⟨⟨Z487,Z4776,Z487,Z487⟩,⟨(R u7 Z1148 7),(R (R Z5396 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z6701,Z2171,Z2171⟩,⟨Z2857,Z7479,Z2857,Z2857⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4939 u32 32) u96 96),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1386,Z5573,Z1386,Z1386⟩,⟨Z2281,Z6881,Z2281,Z2281⟩,⟨(R Z3092 u64 64),Z7787,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z780,(R (R Z5102 u32 32) u96 96),Z780,Z780⟩,⟨(R (R Z1759 u97 97) u100 100),Z5715,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u128 Z2486 128),Z7052,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39559 ok39559)
