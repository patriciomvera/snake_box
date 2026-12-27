import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s33536 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 92369446961180) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 8855464070661142249516) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 7305604284502109274124) (lf 1663051) (lf 1663051)) (lf 7181262891)) (node (node (lf 106507) (lf 1026937273474383956) (lf 106507) (lf 106507)) (node (lf 1053944579064430763) (lf 1026940573888315482) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 132506252353741) (lf 8191048005539336503318) (lf 132506252353741) (lf 132506252353741)) (lf 8523800663)) (node (node (lf 12013707411) (lf 12215287976) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 1080990361923141704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 8191327234213792120864) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178785)) (node (node (lf 50031738724379) (lf 1080990365681320038) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 5903588682303826657288) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915530088654) (lf 936857581124190278) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3375457))) (node (node (node (lf 1335431) (lf 116559508078676) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 128655075737706) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173398212802) (lf 7969786150348663422988) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 630829)) (node (node (lf 918820095555379332) (lf 1053967667331678308) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686285) (lf 1144040761269928038) (lf 11879686285) (lf 11879686285)) (node (lf 14295916691) (lf 891795196571336726) (lf 14295916691) (lf 14295916691)) (lf 17114783967)) (node (node (lf 117108525670547) (lf 116560447733844) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 8855491109851092566092) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441764505) (lf 7969786166841337839658) (lf 119311441764505) (lf 119311441764505)) (lf 3309867)) (node (node (lf 1279039888305635348) (lf 1080962878159061036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377182403) (lf 7674566185375712411656) (lf 125908377182403) (lf 125908377182403)) (lf 1013431976446263456) (lf 3408249))) (node (node (node (lf 9463472261) (lf 1026915283241828396) (lf 9463472261) (lf 9463472261)) (node (lf 127005338443943) (lf 119858847760456) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713499443340) (lf 7969687075554907602964) (lf 112713499443340) (lf 112713499443340)) (lf 17114652847)) (node (node (lf 1433735) (lf 100067639001116) (lf 1433735) (lf 1433735)) (node (lf 1433771) (lf 1144046258962284656) (lf 1433771) (lf 1433771)) (node (lf 118761551708308) (lf 7969849208440028119066) (lf 118761551708308) (lf 118761551708308)) (lf 3211529)) (node (node (lf 1252017190627065862) (lf 119858042454088) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1532085) (lf 8412724221582542372950) (lf 1532085) (lf 1532085)) (node (lf 122060489244874) (lf 7674737344151785357360) (lf 122060489244874) (lf 122060489244874)) (lf 3227975)) (node (node (lf 4228112411) (lf 1008900880974020652) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 7674728314962298044424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 6778806309) (lf 12215058567))) (node (node (node (lf 1237127) (lf 139650057568382) (lf 1237127) (lf 1237127)) (node (lf 92919873962120) (lf 963886880570130516) (lf 92919873962120) (lf 92919873962120)) (node (lf 14966972615) (lf 7969786154746709934100) (lf 14966972615) (lf 14966972615)) (lf 974899)) (node (node (lf 10805715085) (lf 8412670146501176623132) (lf 10805715085) (lf 10805715085)) (node (lf 797232803100295312) (lf 1053958868151468104) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 8191147090228696973344) (lf 119311441748119) (lf 119311441748119)) (lf 3162391)) (node (node (lf 88520954929289) (lf 1053958872312397908) (lf 88520954929289) (lf 88520954929289)) (node (lf 139650796044470) (lf 9372026973210245202010) (lf 139650796044470) (lf 139650796044470)) (node (lf 105785658228184424664121374) (lf 7969930293024530235454) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424597)) (node (node (lf 123156108116112) (lf 8486457131592242069548) (lf 123156108116112) (lf 123156108116112)) (node (lf 57730333745223) (lf 6051198665889813790732) (lf 57730333745223) (lf 57730333745223)) (lf 15504007335) (lf 123157382692871)))) (node (node (node (node (lf 155659) (lf 85772108103708) (lf 155659) (lf 155659)) (node (lf 1315106069726666756) (lf 9371981911925203976236) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 99740291233317385788735498) (lf 7305631306099873546252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15772246187)) (node (node (lf 1155085) (lf 1008923974476496982) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 1144034164200161370) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670284) (lf 7010501420816051503126) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114783927)) (node (node (lf 14161207443) (lf 116560313516116) (lf 14161207443) (lf 14161207443)) (node (lf 12148056213) (lf 8412670172889455689804) (lf 12148056213) (lf 12148056213)) (node (lf 1777753) (lf 765702103586127908) (lf 1777753) (lf 1777753)) (lf 3195173)) (node (node (lf 120409073885339) (lf 1144046258022760560) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 7010393326728413020168) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 972888577166475338) (lf 53332287299617) (lf 53332287299617)) (lf 3514795))) (node (node (node (lf 1597603) (lf 126455112728678) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 918836590645182522) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388921869) (lf 855760901994168332) (lf 44535388921869) (lf 44535388921869)) (lf 16175161519)) (node (node (lf 385041) (lf 774711505353801756) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 954865387798429754) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 6125039693076896153626) (lf 14698569923) (lf 14698569923)) (lf 3162371)) (node (node (lf 99516071190661) (lf 126456052383846) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576115755) (lf 8634040113371674230868) (lf 34638576115755) (lf 34638576115755)) (node (lf 1008925627905638552) (lf 7969849217236121141290) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3326257)) (node (node (lf 88521223397525) (lf 918834391085056044) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 6493992579054663139336) (lf 125908377182341) (lf 125908377182341)) (lf 7181492323) (lf 3506553))) (node (node (node (lf 10000375941) (lf 12215287960) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 128654940913736) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 7305631310497920057364) (lf 5436465223) (lf 5436465223)) (lf 1144046262452601006)) (node (node (lf 1187857) (lf 954862087518715932) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 8412679170193105797178) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 8191327230915257237530) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 10256777031044682629126) (lf 128654135607368) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482909) (lf 8634103164865969160278) (lf 1482909) (lf 1482909)) (node (lf 1826911) (lf 8191327243009885143088) (lf 1826911) (lf 1826911)) (lf 3408201)) (node (node (lf 6375858207) (lf 1080958476085690412) (lf 6375858207) (lf 6375858207)) (node (lf 963883583311200390) (lf 7969885227341442498568) (lf 963883583311200390) (lf 963883583311200390)) (lf 125909316706469) (lf 12080971911))) (node (node (node (lf 1188959098322862084) (lf 128655075508330) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 1035944474608189524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 855765300040679444) (lf 62128917192783) (lf 62128917192783)) (lf 2023651)) (node (node (lf 11879456905) (lf 100067102228524) (lf 11879456905) (lf 11879456905)) (node (lf 1080961228892078224) (lf 1026938369496236104) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804250415303) (lf 8191210140623480274976) (lf 135804250415303) (lf 135804250415303)) (lf 3293463)) (node (node (lf 119307817394325) (lf 1035945573314510934) (lf 119307817394325) (lf 119307817394325)) (node (lf 516145) (lf 9371972933313251541088) (lf 516145) (lf 516145)) (node (lf 123710025195727) (lf 972881980096708670) (lf 123710025195727) (lf 123710025195727)) (lf 3359063)) (node (node (lf 2885984291) (lf 8486466138791496826924) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 7010429357724455305228) (lf 57729796874309) (lf 57729796874309)) (lf 15503777959) (lf 128654940913671)))) (node (node (node (node (lf 548883) (lf 1080949682677350428) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 12215287880) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 7969732107153134878732) (lf 120410282221763) (lf 120410282221763)) (lf 876645)) (node (node (lf 81000834017453136398098442) (lf 1144031963297857622) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 1080987067951743072) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653840) (lf 7010555464011580047382) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1144050110474928310)) (node (node (lf 1220629) (lf 125356406538340) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8855419052257054507084) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 7231979450987862016036) (lf 53332287348809) (lf 53332287348809)) (lf 3211559)) (node (node (lf 119859250954395) (lf 918833291573428268) (lf 119859250954395) (lf 119859250954395)) (node (lf 46734412161093) (lf 7969660047360073564168) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401054597152) (lf 999917871512141912) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506535))) (node (node (node (lf 1409359877) (lf 98967590469676) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1026922981702271034) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 972854492306014220) (lf 44535388872717) (lf 44535388872717)) (lf 17114734799)) (node (node (lf 385031) (lf 981877088213221404) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 1080976072969683020) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 7305631313796454940698) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3252619)) (node (node (lf 117110136283269) (lf 102265856262202) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814563866) (lf 8486529211176512684116) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794139) (lf 8191327239711350259754) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 88521223348365) (lf 1080963977670688812) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 7674638242969750470664) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15369789603) (lf 3416479))) (node (node (node (lf 13221666949) (lf 116560313385044) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 963882482523619404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 7969732111551181389844) (lf 6375989319) (lf 6375989319)) (lf 7584161873)) (node (node (lf 5435957261) (lf 1035926880811532316) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 1008918473160097864) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65427317907527) (lf 738678306798600224) (lf 65427317907527) (lf 65427317907527)) (lf 3162383)) (node (node (lf 118209782145171) (lf 963882481718313036) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341807) (lf 9371981935014948159574) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034719) (lf 7674728344649111994430) (lf 53332690034719) (lf 53332690034719)) (lf 3244363)) (node (node (lf 6509830161) (lf 8265060173910305767468) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 8191291192222633558024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15369535652) (lf 12215287943))) (node (node (node (lf 92918464454789) (lf 116558433779784) (lf 92918464454789) (lf 92918464454789)) (node (lf 129204361732267) (lf 981902378591273046) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750363153) (lf 7969903248337021779988) (lf 53331750363153) (lf 53331750363153)) (lf 1859763)) (node (node (lf 14027202705) (lf 954857690277511212) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 1035947767908483144) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 7969876233336327274528) (lf 122609976631447) (lf 122609976631447)) (lf 3277083)) (node (node (lf 7969714099905612644488) (lf 1053962170847281242) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926021586976) (lf 8855473108646722584676) (lf 175926021586976) (lf 175926021586976)) (node (lf 140202833862863) (lf 891820485338775620) (lf 140202833862863) (lf 140202833862863)) (lf 3359067)) (node (node (lf 12013838499) (lf 8634058105779951190060) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 7674512144379207122956) (lf 57729259970569) (lf 57729259970569)) (lf 7584161895) (lf 12214919240)))) (node (node (node (node (lf 1204357) (lf 12215189656) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 119858982715482) (lf 99517145063557) (lf 99517145063557)) (node (lf 129207314768067) (lf 765688909446594572) (lf 129207314768067) (lf 129207314768067)) (lf 925773)) (node (node (lf 112710479093893) (lf 1053965468308422752) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 1080989266974998628) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 792716004769005590) (lf 6107619411) (lf 6107619411)) (lf 210015244697694)) (node (node (lf 10182981046450943836164) (lf 139650057699454) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 8634103159368411021388) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 7231979452087373643814) (lf 6510288981) (lf 6510288981)) (lf 3326247)) (node (node (lf 18143888236565) (lf 1008905284121002028) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 5903651732698609958920) (lf 55531042086981) (lf 55531042086981)) (lf 123709622460577) (lf 3482023))) (node (node (node (lf 2483134469) (lf 918828892184739884) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368627269638) (lf 1144016572014116922) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912724033677) (lf 7010456383720266088468) (lf 114912724033677) (lf 114912724033677)) (lf 15772475567)) (node (node (lf 81605370723245044590002182) (lf 810742501396021276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1080989267109216356) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 7969741122048971030554) (lf 119311307530389) (lf 119311307530389)) (lf 3482023)) (node (node (lf 7822230218758660702340) (lf 1080966176425508922) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550758555) (lf 8855491114249139077204) (lf 12550758555) (lf 12550758555)) (node (lf 1558295504352788506) (lf 855780693203468336) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195205)) (node (node (lf 2214846487) (lf 8633913990591875072044) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 7674701293364533772296) (lf 56630687899719) (lf 56630687899719)) (lf 15772442819) (lf 3441023))) (node (node (node (lf 188423) (lf 125356406407268) (lf 188423) (lf 188423)) (node (lf 97318121808009) (lf 1035940076561678412) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712335) (lf 765693307493105684) (lf 1712335) (lf 1712335)) (lf 1657386792259289136)) (node (node (lf 3288604689) (lf 1026920781068402716) (lf 3288604689) (lf 3288604689)) (node (lf 97318390276241) (lf 963886874261880904) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511405016791359471638) (lf 765699904562872352) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293455)) (node (node (lf 963870385950048390) (lf 963886879764824148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911309487) (lf 8855446081551400173658) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451415) (lf 7969885257028256448574) (lf 69825364451415) (lf 69825364451415)) (lf 3244369)) (node (node (lf 123705863938193) (lf 9371864818334892130348) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 999873891047030792) (lf 40136939708425) (lf 40136939708425)) (lf 13208400238713586335782) (lf 112162266734668))) (node (node (node (lf 684626317392527492) (lf 126454038577224) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082649251) (lf 1053959972629332054) (lf 102816082649251) (lf 102816082649251)) (node (lf 101553901350691461298454544) (lf 5903651740395191353366) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1040503)) (node (node (lf 1812111379) (lf 1035922483570327596) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 1053967664244621384) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 7969903254934091546656) (lf 135804653068439) (lf 135804653068439)) (lf 3391773)) (node (node (lf 972865490711117960) (lf 1035953269895905380) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13356277955) (lf 8855491124144743727206) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973774) (lf 8191327254005001420868) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244383)) (node (node (lf 15235080355) (lf 8634085127377715462188) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 7010438364923710062604) (lf 57730333745161) (lf 57730333745161)) (lf 7047258185) (lf 126452897726536))))) (node (node (node (node (node (lf 155653) (lf 774704908015599644) (lf 155653) (lf 155653)) (node (lf 1315075282931302404) (lf 9371972904725949218860) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829979623499) (lf 7969687071156861091852) (lf 58829979623499) (lf 58829979623499)) (lf 58830516477995)) (node (node (lf 221195) (lf 1053958871238656084) (lf 221195) (lf 221195)) (node (lf 1053944578930204834) (lf 1035947773143072858) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 123709085556881) (lf 7010483406417541988374) (lf 123709085556881) (lf 123709085556881)) (lf 7986798679)) (node (node (lf 14161191059) (lf 102266662355002) (lf 14161191059) (lf 14161191059)) (node (lf 12148170917) (lf 1144040757645852744) (lf 12148170917) (lf 12148170917)) (node (lf 9076770979996205891734) (lf 972865487422292000) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211553)) (node (node (lf 50031738740763) (lf 1144040760464621670) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 6051162634893771505672) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 8191327255104513048646) (lf 1843297) (lf 1843297)) (lf 3408225))) (node (node (node (lf 1597575) (lf 117659019706454) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 131953610621040) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 792710507210866700) (lf 1679437) (lf 1679437)) (lf 16175161575)) (node (node (lf 918828891648401540) (lf 1080989265095950436) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611185293) (lf 1080992565509881962) (lf 11611185293) (lf 11611185293)) (node (lf 14698602707) (lf 7969903249436533407766) (lf 14698602707) (lf 14698602707)) (lf 17114783935)) (node (node (lf 117110136283283) (lf 119858982617178) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 9372026965513663807564) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509721) (lf 792726999885283370) (lf 123709622509721) (lf 123709622509721)) (lf 3178801)) (node (node (lf 1279039888305635340) (lf 1144013272942362668) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377247941) (lf 7969714090555602108424) (lf 125908377247941) (lf 125908377247941)) (lf 123709555343520) (lf 3424633))) (node (node (node (lf 10000343173) (lf 1035922482496585772) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 123157382692936) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362968211596) (lf 693635713455046676) (lf 114362968211596) (lf 114362968211596)) (lf 1144046262452797646)) (node (node (lf 1695879) (lf 837768497206870044) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 1026922976333332538) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 8191210137324945391642) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227913)) (node (node (lf 10256777031044682629126) (lf 123156577386568) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1532077) (lf 8486511197877514797142) (lf 1532077) (lf 1532077)) (node (lf 122060489244826) (lf 7969885249331675054128) (lf 122060489244826) (lf 122060489244826)) (lf 3260743)) (node (node (lf 6375596059) (lf 1026915279751938092) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 7969876220142187741192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731139018789) (lf 116558434197588))) (node (node (node (lf 1368199) (lf 102266796441658) (lf 1368199) (lf 1368199)) (node (lf 96768366002312) (lf 981901279079645268) (lf 96768366002312) (lf 96768366002312)) (node (lf 1695943) (lf 792714905257377812) (lf 1695943) (lf 1695943)) (lf 811091)) (node (node (lf 11879456909) (lf 8486529180390187106332) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328744) (lf 1080980466318344264) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122610110881991) (lf 792721502327144480) (lf 122610110881991) (lf 122610110881991)) (lf 3211543)) (node (node (lf 119307817394327) (lf 1080980470076670036) (lf 119307817394327) (lf 119307817394327)) (node (lf 139650796044462) (lf 8486529217773582450784) (lf 139650796044462) (lf 139650796044462)) (node (lf 105785658228184424395685918) (lf 8191291221909447508030) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3473749)) (node (node (lf 123156108083344) (lf 8634031084182186917932) (lf 123156108083344) (lf 123156108083344)) (node (lf 48933166964745) (lf 6124985642184786214924) (lf 48933166964745) (lf 48933166964745)) (lf 127008828350631) (lf 123157383012448)))) (node (node (node (node (lf 286731) (lf 963856092365504540) (lf 286731) (lf 286731)) (node (lf 95119098552483) (lf 8855491092258906521644) (lf 95119098552483) (lf 95119098552483)) (node (lf 113813212455107) (lf 7969714092754625363980) (lf 113813212455107) (lf 113813212455107)) (lf 129207851638955)) (node (node (lf 80999653353768227677749252) (lf 1026938372986011734) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1026943872423198816) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322190992) (lf 7969732112650693017622) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16577781975)) (node (node (lf 12013756563) (lf 117659825143894) (lf 12013756563) (lf 12013756563)) (node (lf 99517749035156) (lf 8634031101774372962380) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348821) (lf 7010555471708161441828) (lf 53332287348821) (lf 53332287348821)) (lf 3227941)) (node (node (lf 120409073868947) (lf 100067639132204) (lf 120409073868947) (lf 120409073868947)) (node (lf 8338874188302428700867) (lf 5682263782215928414216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 8191327260602071187536) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391845))) (node (node (node (lf 873787397950718084) (lf 128654135984234) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 954865387664212026) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336231399437) (lf 7969876222341210996748) (lf 42336231399437) (lf 42336231399437)) (lf 17114734823)) (node (node (lf 647185) (lf 98967322066972) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1026922981836488762) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 6493974574551758274586) (lf 14698569875) (lf 14698569875)) (lf 3187075)) (node (node (lf 117108257235077) (lf 128655075639402) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 8855401042256591503444) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311374647448) (lf 855777394668585002) (lf 119311374647448) (lf 119311374647448)) (lf 3359035)) (node (node (lf 88521223397517) (lf 1026920782142144556) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276964839618) (lf 6494019600652427411464) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 15504023779) (lf 3539321))) (node (node (node (lf 11074117765) (lf 102266662223930) (lf 11074117765) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 131953475846216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6376005711) (lf 7674566191972782178324) (lf 6376005711) (lf 6376005711)) (lf 1144046262184165550)) (node (node (lf 1140957193) (lf 981883685282988060) (lf 1140957193) (lf 1140957193)) (node (lf 7583703087) (lf 8486529196882861523002) (lf 7583703087) (lf 7583703087)) (node (lf 52232775721031) (lf 972862188887408666) (lf 52232775721031) (lf 52232775721031)) (lf 3178765)) (node (node (lf 100615582834835) (lf 131952670539848) (lf 100615582834835) (lf 100615582834835)) (node (lf 1417373) (lf 8855464093750886432854) (lf 1417373) (lf 1417373)) (node (lf 53332690034775) (lf 972874283515314224) (lf 53332690034775) (lf 53332690034775)) (lf 3457353)) (node (node (lf 1318945) (lf 7822338316140471222316) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 8191246156226359771144) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15369781444) (lf 12215189639))) (node (node (node (lf 9740205138888510980100) (lf 131953610391664) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1053958873117704276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 7969876226739257507860) (lf 53331750395977) (lf 53331750395977)) (lf 2023635)) (node (node (lf 14026940553) (lf 837764099965665324) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1053959967663112264) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 855771897110446112) (lf 119311441649815) (lf 119311441649815)) (lf 3326231)) (node (node (lf 119307280490633) (lf 1053959971824025686) (lf 119307280490633) (lf 119307280490633)) (node (lf 516129) (lf 8634112177562782056544) (lf 516129) (lf 516129)) (node (lf 140202833862875) (lf 999903577860980798) (lf 140202833862875) (lf 140202833862875)) (lf 3424599)) (node (node (lf 2886000675) (lf 8634040091381441675308) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 7231790286609372577804) (lf 44535120437257) (lf 44535120437257)) (lf 135805189808295) (lf 128654941151338)))) (node (node (node (node (lf 548899) (lf 1144000077460652060) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 112162401321036) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206375243971) (lf 738667311682322444) (lf 129206375243971) (lf 129206375243971)) (lf 876621)) (node (node (lf 112709673787525) (lf 1008926173499752538) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 1144037462735044704) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 7305703369191469744150) (lf 1728595) (lf 1728595)) (lf 860249)) (node (node (lf 46731190509587) (lf 126455918166118) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642742935) (lf 8486511192379956658252) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 7969903257133114802212) (lf 6510288983) (lf 6510288983)) (lf 3227943)) (node (node (lf 981886983818403986) (lf 954862088592457772) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55530505183301) (lf 7010438362724686807048) (lf 55530505183301) (lf 55530505183301)) (lf 123710025179345) (lf 3309929))) (node (node (node (lf 2483101701) (lf 100067102097452) (lf 2483101701) (lf 2483101701)) (node (lf 1324083581831888902) (lf 1035930180957028410) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 114912724082885) (lf 7010438369321756573716) (lf 114912724082885) (lf 114912724082885)) (lf 17114734767)) (node (node (lf 385055) (lf 1008898685977493532) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1144030865799495764) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 7969714100451206758426) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260675)) (node (node (lf 6641530511650192507012) (lf 918836589839876154) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819325099) (lf 8634103163766457532500) (lf 12819325099) (lf 12819325099)) (node (lf 52232909840411) (lf 972870984980430890) (lf 52232909840411) (lf 52232909840411)) (lf 3506497)) (node (node (lf 10805813389) (lf 1144014372453990444) (lf 10805813389) (lf 10805813389)) (node (lf 8412670172895966150788) (lf 7969786148149640167432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772475619) (lf 3359103))) (node (node (node (lf 13221798021) (lf 117659825012822) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 981896881033134156) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448523) (lf 747678908983590932) (lf 14027448523) (lf 14027448523)) (lf 7584161841)) (node (node (lf 2214731785) (lf 1053941279321047068) (lf 2214731785) (lf 2214731785)) (node (lf 97318524526761) (lf 1026932871938015304) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232641372183) (lf 7969741125347505913888) (lf 52232641372183) (lf 52232641372183)) (lf 3211535)) (node (node (lf 819738705199775878) (lf 1026932876501614668) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228341791) (lf 9372026971011221946454) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701911) (lf 7969876249829001691198) (lf 69825498701911) (lf 69825498701911)) (lf 3342667)) (node (node (lf 10625756950164884652048) (lf 8412634126500250615852) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453701) (lf 936823496263729160) (lf 44535120453701) (lf 44535120453701)) (lf 1892455) (lf 12215287819))) (node (node (node (lf 92919001325701) (lf 117657945423944) (lf 92919001325701) (lf 92919001325701)) (node (lf 102815948431523) (lf 1008923976355545174) (lf 102815948431523) (lf 102815948431523)) (node (lf 62127843385361) (lf 7969930269934786052116) (lf 62127843385361) (lf 62127843385361)) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 963864889532268588) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170915) (lf 1144034160575987784) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 7674737335355692335136) (lf 118211661586583) (lf 118211661586583)) (lf 3293467)) (node (node (lf 972865490711134356) (lf 1080983768611553370) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4765294659) (lf 9371981942711529554020) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 7969903274725300846660) (lf 122610245099727) (lf 122610245099727)) (lf 3391835)) (node (node (lf 15235063971) (lf 8855419034664868462636) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 7969660049559096819724) (lf 57730333810761) (lf 57730333810761)) (lf 62129454243913) (lf 116560447463508)))) (node (node (node (node (lf 1335429) (lf 102265856917562) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 123157517598816) (lf 125906229469349) (lf 125906229469349)) (node (lf 981897982156300482) (lf 7010555458514021908492) (lf 981897982156300482) (lf 981897982156300482)) (lf 925741)) (node (node (lf 112711552835717) (lf 1080987066072694880) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611234445) (lf 1144039661758300260) (lf 11611234445) (lf 11611234445)) (node (lf 14430150867) (lf 7969849206241004863510) (lf 14430150867) (lf 14430150867)) (lf 210015244697662)) (node (node (lf 86321931657363) (lf 102266796572730) (lf 86321931657363) (lf 86321931657363)) (node (lf 855784546461073558) (lf 8855464088253328293964) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 855775195645329446) (lf 5973385289) (lf 5973385289)) (lf 3162411)) (node (node (lf 18143888236557) (lf 1026919682630516780) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 6493947543058389352456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123709958062288) (lf 3473779))) (node (node (node (lf 2483200005) (lf 954857689203769388) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707747) (lf 112162266251336) (lf 100616656707747) (lf 100616656707747)) (node (lf 114362968260804) (lf 7231817312605183361044) (lf 114362968260804) (lf 114362968260804)) (lf 17114685647)) (node (node (lf 1187975) (lf 7527046286976412385308) (lf 1187975) (lf 1187975)) (node (lf 1450159) (lf 1144039661892517988) (lf 1450159) (lf 1450159)) (node (lf 117112149942421) (lf 7969759136447480545306) (lf 117112149942421) (lf 117112149942421)) (lf 3514795)) (node (node (lf 7822230220957683957892) (lf 112161460944968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276699) (lf 8412697199984778100822) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 7305793455477668479024) (lf 122610245066955) (lf 122610245066955)) (lf 3227973)) (node (node (lf 4228128799) (lf 8855274919476792344620) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 7969849198544423469064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15772442787) (lf 3506559))) (node (node (node (lf 319495) (lf 126455918035046) (lf 319495) (lf 319495)) (node (lf 792726454291169416) (lf 1053954475071193164) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893198023) (lf 7010555462912068419604) (lf 13893198023) (lf 13893198023)) (lf 16174948529)) (node (node (lf 5436088337) (lf 1026906483658915868) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833321) (lf 1008922871206674504) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215052822) (lf 7305703374689027883040) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326223)) (node (node (lf 88520954929301) (lf 1008922876038611028) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200551866551) (lf 8486529214475047567450) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451407) (lf 8191246185913173721150) (lf 69825364451407) (lf 69825364451407)) (lf 3342673)) (node (node (lf 123705863905425) (lf 8043735273822407524396) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933703852103) (lf 5534689831825006821388) (lf 48933703852103) (lf 48933703852103)) (lf 108203214755541699262988326) (lf 116560313245780))) (node (node (node (lf 756683911430455428) (lf 131951596798024) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167022243) (lf 1080981570393604182) (lf 129205167022243) (lf 129205167022243)) (node (lf 123709085573325) (lf 6493947550754970746902) (lf 123709085573325) (lf 123709085573325)) (lf 974951)) (node (node (lf 1812127763) (lf 1053936882079842348) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 1080989262411497544) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 909815092638990368) (lf 135804116066455) (lf 135804116066455)) (lf 3440925)) (node (node (lf 1269787) (lf 1053967668405420132) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 9372026979807314968678) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479638) (lf 972885278631592004) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277151)) (node (node (lf 12013887651) (lf 8855446056262632734764) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485877828) (lf 7969669056758351577100) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7584161865) (lf 963886877550231636))))) (node (node (node (node (node (lf 286725) (lf 98966516727836) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 8634112148975479734316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 7010483400919983849484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15772442827)) (node (node (lf 352267) (lf 1080980469002928212) (lf 352267) (lf 352267)) (node (lf 1053944579064422562) (lf 1053962171652587610) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 132505178579089) (lf 7969714098252183502870) (lf 132505178579089) (lf 132505178579089)) (lf 17114783975)) (node (node (lf 10403111059) (lf 12080971848) (lf 10403111059) (lf 10403111059)) (node (lf 12148170901) (lf 1080992560946430024) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061472918) (lf 999887085186564128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244321)) (node (node (lf 85232590957989897410068490) (lf 1080992564704575594) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 6272523563778688778248) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 972886378143219782) (lf 53332690018385) (lf 53332690018385)) (lf 3440993))) (node (node (node (lf 1335443) (lf 123156577845344) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 139650192015486) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388921925) (lf 7231979437793722482700) (lf 44535388921925) (lf 44535388921925)) (lf 17114734827)) (node (node (lf 918828892453707908) (lf 1080990364607578214) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 792728653582860428) (lf 1144042960293183594) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 936831192845123606) (lf 14430134467) (lf 14430134467)) (lf 17114587327)) (node (node (lf 86321931657349) (lf 123157517500512) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 8265105231896812109908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493337) (lf 7231979454286396899370) (lf 123709622493337) (lf 123709622493337)) (lf 3211569)) (node (node (lf 1279038238836817932) (lf 837769597792239660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289221) (lf 720650714149552136) (lf 117111747289221) (lf 117111747289221)) (lf 1859683) (lf 3449251))) (node (node (node (lf 11074084997) (lf 1080958478770372652) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360931) (lf 125356405981256) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695823) (lf 7010483405318030360596) (lf 1695823) (lf 1695823)) (lf 1144046262452797614)) (node (node (lf 1695919) (lf 98966516072476) (lf 1695919) (lf 1695919)) (node (lf 1433767) (lf 8633995063081749282874) (lf 1433767) (lf 1433767)) (node (lf 117112082825364) (lf 7969885237237047148570) (lf 117112082825364) (lf 117112082825364)) (lf 3260681)) (node (node (lf 1252047976952643590) (lf 125355600674888) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1532061) (lf 8855446079352376918102) (lf 1532061) (lf 1532061)) (node (lf 122060489179290) (lf 7969903263730184568880) (lf 122060489179290) (lf 122060489179290)) (lf 3293511)) (node (node (lf 4228112407) (lf 1035922479140896812) (lf 4228112407) (lf 4228112407)) (node (lf 118211393151171) (lf 882780300735184904) (lf 118211393151171) (lf 118211393151171)) (lf 6778560549) (lf 117657945825366))) (node (node (node (lf 1630343) (lf 12215058504) (lf 1630343) (lf 1630343)) (node (lf 96768365985928) (lf 1008922876843917396) (lf 96768365985928) (lf 96768365985928)) (node (lf 1827023) (lf 7969849205141493235732) (lf 1827023) (lf 1827023)) (lf 679987)) (node (node (lf 14026940557) (lf 8855464061865049227292) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 981902372551442504) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653084887) (lf 7231979448788838760480) (lf 135804653084887) (lf 135804653084887)) (lf 3227927)) (node (node (lf 119307280507017) (lf 1008923975550238806) (lf 119307280507017) (lf 119307280507017)) (node (lf 139650796011694) (lf 8634103170363527299168) (lf 139650796011694) (lf 139650796011694)) (node (lf 105785658223678075989245982) (lf 936853183077679166) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490133)) (node (node (lf 1335331) (lf 8855392013067104190508) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 6272559594774731063308) (lf 57729259986953) (lf 57729259986953)) (lf 16577781959) (lf 123157382692875)))) (node (node (node (node (lf 548875) (lf 1026906487148806172) (lf 548875) (lf 548875)) (node (lf 99517145063587) (lf 9372026947921477763116) (lf 99517145063587) (lf 99517145063587)) (node (lf 120410416455883) (lf 720652913172807692) (lf 120410416455883) (lf 120410416455883)) (lf 129207784521898)) (node (node (lf 81000833945388945089052676) (lf 1053959970750283862) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1035951071677956192) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823360118928) (lf 7010528442413815775254) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16577781943)) (node (node (lf 14161240211) (lf 119858848399450) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 8855401037858544992332) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603593) (lf 7969786163542802956324) (lf 48934106603593) (lf 48934106603593)) (lf 3309861)) (node (node (lf 102265051635858) (lf 837768498280611884) (lf 102265051635858) (lf 102265051635858)) (node (lf 1613893) (lf 5903624711100845686792) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 972891875701358672) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359079))) (node (node (node (lf 1089541) (lf 131952670867568) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 981886985428484154) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996941) (lf 7969885229540465754124) (lf 5167996941) (lf 5167996941)) (lf 16175128783)) (node (node (lf 253963) (lf 92369446305820) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 125356540198984) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 7010483408616565243930) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195139)) (node (node (lf 117110136316053) (lf 131953610522736) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371814629418) (lf 8412724220483030745172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123159866687640) (lf 891806191687614506) (lf 123159866687640) (lf 123159866687640)) (lf 3391803)) (node (node (lf 10805813403) (lf 1035927981396901932) (lf 10805813403) (lf 10805813403)) (node (lf 954875284410613892) (lf 7231916385199915925512) (lf 954875284410613892) (lf 954875284410613892)) (lf 15772459235) (lf 3187075))) (node (node (node (lf 13221601413) (lf 12080840776) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 139650057355336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214727) (lf 7969714097152671875092) (lf 5302214727) (lf 5302214727)) (lf 1144042963649282222)) (node (node (lf 2214731789) (lf 1008905283047260188) (lf 2214731789) (lf 2214731789)) (node (lf 7583703085) (lf 8634103149472806371386) (lf 7583703085) (lf 7583703085)) (node (lf 48934106488855) (lf 7010501426313609642016) (lf 48934106488855) (lf 48934106488855)) (lf 3195149)) (node (node (lf 118207768879251) (lf 139649252048968) (lf 118207768879251) (lf 118207768879251)) (node (lf 102266662387868) (lf 8634112172065223917654) (lf 102266662387868) (lf 102266662387868)) (node (lf 53332690034767) (lf 999895881279586352) (lf 53332690034767) (lf 53332690034767)) (lf 3162443)) (node (node (lf 2214846493) (lf 7896125292435443646508) (lf 2214846493) (lf 2214846493)) (node (lf 1035945575395639430) (lf 891787499989942280) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15369781412) (lf 98967589584903))) (node (node (node (lf 9740205138888510980100) (lf 139650191786110) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 1080980470881976404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843418185) (lf 7969885233938512265236) (lf 62127843418185) (lf 62127843418185)) (lf 2023603)) (node (node (lf 11879587985) (lf 94569274867756) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 1080981565829988424) (lf 3959840803) (lf 3959840803)) (node (lf 135804250415255) (lf 7305793446681575456800) (lf 135804250415255) (lf 135804250415255)) (lf 3195163)) (node (node (lf 119307817394313) (lf 1080981569588297814) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228259873) (lf 9372026976508780085344) (lf 4228259873) (lf 4228259873)) (node (lf 123710025162959) (lf 7674737355146901635140) (lf 123710025162959) (lf 123710025162959)) (lf 3473751)) (node (node (lf 11208532131) (lf 8855401020266358947884) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 7305577262904345001996) (lf 57730333745221) (lf 57730333745221)) (lf 1108012517094375590) (lf 128654940913675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94569275523116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 116560447832148) (lf 95119098552453) (lf 95119098552453)) (node (lf 129207314784459) (lf 7969741114352389636108) (lf 129207314784459) (lf 129207314784459)) (lf 876589)) (node (node (lf 112710479126669) (lf 1144034162321113178) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686315) (lf 1035953270701211748) (lf 11879686315) (lf 11879686315)) (node (lf 5839167571) (lf 7674638250666331865110) (lf 5839167571) (lf 5839167571)) (lf 206716105719896)) (node (node (lf 46731190509573) (lf 128654941421674) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322663) (lf 8634085144969901506636) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 8191327236412815376420) (lf 5973401673) (lf 5973401673)) (lf 3260711)) (node (node (lf 119859250946194) (lf 963869287847215148) (lf 119859250946194) (lf 119859250946194)) (node (lf 55531042054213) (lf 7969669054559328321544) (lf 55531042054213) (lf 55531042054213)) (lf 123710025179297) (lf 3285391))) (node (node (node (lf 4630585349) (lf 837764098891923500) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1053944579466543162) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 675621314945531924) (lf 114912724082829) (lf 114912724082829)) (lf 17114685671)) (node (node (lf 647199) (lf 1026913084487008284) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 1035953270835429476) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522401300) (lf 720660609754202138) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293443)) (node (node (lf 7822122132367603810436) (lf 1026922980896964666) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819325083) (lf 8855464092651374805076) (lf 12819325083) (lf 12819325083)) (node (lf 1558297154224275530) (lf 7969849220534656024624) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522881)) (node (node (lf 720662262378037388) (lf 7527109346167288709164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026937276964839556) (lf 7231979435594699227144) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15504007363) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 119858848268378) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 1008918478797406284) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448519) (lf 7010528441314304147476) (lf 14027448519) (lf 14027448519)) (lf 7583965233)) (node (node (lf 3288473609) (lf 1080962877085319196) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 1035940071326974024) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 747685506053357600) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244303)) (node (node (lf 963853893275631750) (lf 1035940075756372044) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341883) (lf 8412724223781565628506) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701903) (lf 882809987549134910) (lf 69825498701903) (lf 69825498701903)) (lf 3178833)) (node (node (lf 88521223381137) (lf 8633995055385167888428) (lf 88521223381137) (lf 88521223381137)) (node (lf 48933166964805) (lf 8191327221019652587528) (lf 48933166964805) (lf 48933166964805)) (lf 57731273252903) (lf 102266662084666))) (node (node (node (lf 92919001391241) (lf 123155503644744) (lf 92919001391241) (lf 92919001391241)) (node (lf 129204227498147) (lf 1026938374865059926) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553310987325458780586000) (lf 8191327227616722354196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 135255098540210)) (node (node (lf 1204243) (lf 981879288041783340) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 1026943867054456904) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 7969885240535582031904) (lf 135804653068487) (lf 135804653068487)) (lf 3326235)) (node (node (lf 972861642219094152) (lf 1026943871617892448) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5033730115) (lf 8855491123045232099428) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612375) (lf 7969930296323065118788) (lf 140202699612375) (lf 140202699612375)) (lf 3440987)) (node (node (lf 11476983971) (lf 8412724198492798189612) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 8191020978444014092300) (lf 48933703852041) (lf 48933703852041)) (lf 7047274569) (lf 123157517230176)))) (node (node (node (node (lf 1597573) (lf 11275534408) (lf 1597573) (lf 1597573)) (node (lf 125905424130181) (lf 125356540854372) (lf 125905424130181) (lf 125905424130181)) (node (lf 1053955576194228418) (lf 7305703363693911605260) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 827469)) (node (node (lf 112711552966797) (lf 1144037460855996512) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686309) (lf 1053968768722354278) (lf 11879686309) (lf 11879686309)) (node (lf 14698586323) (lf 8191210135125922136086) (lf 14698586323) (lf 14698586323)) (lf 1720444884563509310)) (node (node (lf 99516071190675) (lf 12215189576) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161190) (lf 9371972922318135263308) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288969) (lf 891803992664358950) (lf 6510288969) (lf 6510288969)) (lf 3195179)) (node (node (lf 15944730714125) (lf 1035926881885274156) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 7231844327605877866504) (lf 117111747289283) (lf 117111747289283)) (lf 123709958062240) (lf 3252619))) (node (node (node (lf 4630683653) (lf 963864888458526764) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774371) (lf 116560312827976) (lf 127004935774371) (lf 127004935774371)) (node (lf 936861435992506508) (lf 7305604288900155785236) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114685615)) (node (node (lf 1433745) (lf 8412490002516081475612) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1053968768856572006) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 7674638252865355120666) (lf 119311307415701) (lf 119311307415701)) (lf 3383707)) (node (node (lf 7822230220957885309060) (lf 116559507521608) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015911211163) (lf 8486484176279750525014) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 7674728336952530599984) (lf 122610245066907) (lf 122610245066907)) (lf 3162439)) (node (node (lf 6375612447) (lf 918828887084433452) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 855758702970912776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8634112179769926238370) (lf 9060286475))) (node (node (node (lf 581639) (lf 128654941290602) (lf 581639) (lf 581639)) (node (lf 96768366002340) (lf 1080976072835465292) (lf 96768366002340) (lf 96768366002340)) (node (lf 14966972619) (lf 7305703368091958116372) (lf 14966972619) (lf 14966972619)) (lf 16174940336)) (node (node (lf 5436219409) (lf 8412634117704157593628) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 1026937269984591944) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110882003) (lf 7674638256163890004000) (lf 122610110882003) (lf 122610110882003)) (lf 3195157)) (node (node (lf 84122774184073) (lf 1026937274548125780) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200551833775) (lf 8855464095949909688410) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364418591) (lf 891817186803892286) (lf 69825364418591) (lf 69825364418591)) (lf 3375445)) (node (node (lf 88521156264080) (lf 8265096202707324796972) (lf 88521156264080) (lf 88521156264080)) (node (lf 57729796874311) (lf 5682263784414951669772) (lf 57729796874311) (lf 57729796874311)) (lf 13208400238713586106406) (lf 117659824873558))) (node (node (node (lf 756688309476966532) (lf 963886878691082324) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 837765199746654370) (lf 1144031965176905814) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 132505178595533) (lf 7010456384819777716246) (lf 132505178595533) (lf 132505178595533)) (lf 974935)) (node (node (lf 10134659219) (lf 1080958479844114476) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1144039658134208584) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 7969930276531855818784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3490077)) (node (node (lf 32437673631771) (lf 1080989266169692260) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161584323) (lf 5460866824533992112136) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621479630) (lf 7969930297422576746566) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3318163)) (node (node (lf 15235113123) (lf 8486529189186280128556) (lf 15235113123) (lf 15235113123)) (node (lf 99135754527523827993837576) (lf 7010456379322219577356) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 13282160193960349040712) (lf 1008922873824018516))))) (node (node (node (node (node (lf 548869) (lf 100066028355612) (lf 548869) (lf 548869)) (node (lf 1315106069256880132) (lf 8855473077860397006892) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291179273090748661770) (lf 7231844329804901122060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15772442795)) (node (node (lf 614411) (lf 981902376712224854) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1080983769416859738) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 720658410730946582) (lf 132506252353681) (lf 132506252353681)) (lf 17114783959)) (node (node (lf 12013723795) (lf 112162267005004) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 8043735291414593568844) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 7969759141945038684196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178789)) (node (node (lf 120407060603027) (lf 1144042959487877226) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 6493884492663606050824) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 999907975907491910) (lf 53332689952801) (lf 53332689952801)) (lf 3490145))) (node (node (node (lf 1597587) (lf 125355601100900) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 102266661568570) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436448843) (lf 7969849200743446724620) (lf 5436448843) (lf 5436448843)) (lf 16175161551)) (node (node (lf 253969) (lf 1080992563630833770) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1144046258828066928) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 8191327228716233981974) (lf 14430134419) (lf 14430134419)) (lf 140204243140798)) (node (node (lf 117108525703317) (lf 125356540756068) (lf 117108525703317) (lf 117108525703317)) (node (lf 1531963) (lf 8412679184486756958292) (lf 1531963) (lf 1531963)) (node (lf 123159866687700) (lf 7674701312056231444522) (lf 123159866687700) (lf 123159866687700)) (lf 3309873)) (node (node (lf 1279039888305586188) (lf 100067101442092) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840311429) (lf 6272631650169745866760) (lf 125907840311429) (lf 125907840311429)) (lf 6913040483) (lf 3473785))) (node (node (node (lf 13221568645) (lf 1144008873553674284) (lf 13221568645) (lf 13221568645)) (node (lf 127005875298467) (lf 126455917625416) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 7231844334202947633172) (lf 5436465227) (lf 5436465227)) (lf 1080992568866095278)) (node (node (lf 113261375783046) (lf 918833290499686428) (lf 113261375783046) (lf 113261375783046)) (node (lf 1564847) (lf 8412670162993851039802) (lf 1564847) (lf 1564847)) (node (lf 118761551593620) (lf 7969903251635556663322) (lf 118761551593620) (lf 118761551593620)) (lf 3293449)) (node (node (lf 1252047977422446598) (lf 126455112319048) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1482925) (lf 8486529212276024311894) (lf 1482925) (lf 1482925)) (node (lf 120410617757850) (lf 7969930285327948841008) (lf 120410617757850) (lf 120410617757850)) (lf 3342663)) (node (node (lf 6375596055) (lf 1053936877918814252) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 7674737322161552801800) (lf 127008023044291) (lf 127008023044291)) (lf 13134550210374361710628) (lf 98966516588572))) (node (node (node (lf 1122313) (lf 125356540624996) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1026937275353432148) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 8191210134026410508308) (lf 1712209) (lf 1712209)) (lf 1666396739890462770)) (node (node (lf 10805715081) (lf 98967590600748) (lf 10805715081) (lf 10805715081)) (node (lf 1080961229026295952) (lf 1008923970718318664) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610110881943) (lf 7969849211738563002400) (lf 122610110881943) (lf 122610110881943)) (lf 3277079)) (node (node (lf 88520954912905) (lf 1026938374059753558) (lf 88520954912905) (lf 88520954912905)) (node (lf 1144019321196298414) (lf 8855464099248444571744) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025195735) (lf 8191327250706466537534) (lf 123710025195735) (lf 123710025195735)) (lf 3539285)) (node (node (lf 2617548835) (lf 8412679162496524402732) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 6493920523659648335884) (lf 48933703852101) (lf 48933703852101)) (lf 16577781927) (lf 126455917895782)))) (node (node (node (node (lf 286739) (lf 1053928084913078300) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 102266796671034) (lf 125905424130211) (lf 125905424130211)) (node (lf 129206509478091) (lf 7010501415318493364236) (lf 129206509478091) (lf 129206509478091)) (lf 925803)) (node (node (lf 81000834017446539126980612) (lf 1080981568514555990) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251149) (lf 1053965470187470944) (lf 3020251149) (lf 3020251149)) (node (lf 1080987069898670224) (lf 7969759134248457289750) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 123157383282784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 8412697194487219961932) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401685) (lf 792723701350400036) (lf 5973401685) (lf 5973401685)) (lf 3162407)) (node (node (lf 119857237680274) (lf 98967589814316) (lf 119857237680274) (lf 119857237680274)) (node (lf 46734143692867) (lf 7010429355525432049672) (lf 46734143692867) (lf 46734143692867)) (node (lf 12986944728738332016672) (lf 999913473465630800) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3457383))) (node (node (node (lf 872488965) (lf 139649252262014) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855876) (lf 1008908583192756282) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436448837) (lf 936825695286984716) (lf 5436448837) (lf 5436448837)) (lf 16175128751)) (node (node (lf 385035) (lf 963862689703706652) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 1026932877441138764) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 7231844337501482516506) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 117108525670533) (lf 139650191917182) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414164371814629402) (lf 8486511196778003169364) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123159866671256) (lf 7969903260431649685546) (lf 123159866671256) (lf 123159866671256)) (lf 3440955)) (node (node (lf 10537361557) (lf 1053942379906416684) (lf 10537361557) (lf 10537361557)) (node (lf 1026932878448541828) (lf 7305703361494888349704) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15369789635) (lf 3219847))) (node (node (node (lf 11074183301) (lf 112162266873932) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707362447494) (lf 954875283268862028) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6375989323) (lf 720657311219318804) (lf 6375989323) (lf 6375989323)) (lf 1974385)) (node (node (lf 3288473613) (lf 1026919681556774940) (lf 3288473613) (lf 3288473613)) (node (lf 7583703057) (lf 8855464078357723643962) (lf 7583703057) (lf 7583703057)) (node (lf 52232641470535) (lf 7969732118148251156512) (lf 52232641470535) (lf 52232641470535)) (lf 3244301)) (node (node (lf 118209782161559) (lf 954875282463555660) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 8855473100950141190230) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 7305793463174249873470) (lf 69825498701915) (lf 69825498701915)) (lf 3195211)) (node (node (lf 6509830173) (lf 8043699245025388494892) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865442438) (lf 7969930263337716285448) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 125909249589412) (lf 100067101958188))) (node (node (node (lf 1188989885118226438) (lf 112160387203144) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 96218878664867) (lf 1144030865665278036) (lf 96218878664867) (lf 96218878664867)) (node (lf 62128917192777) (lf 7674755343157132083220) (lf 62128917192777) (lf 62128917192777)) (lf 1859795)) (node (node (lf 14027071633) (lf 918828893258481708) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 1008926169741606984) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631495) (lf 7674728328156437577760) (lf 122609976631495) (lf 122609976631495)) (lf 3244315)) (node (node (lf 720660063086346376) (lf 1144031964371599446) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 401441) (lf 8634112179761805312100) (lf 401441) (lf 401441)) (node (lf 140202833862871) (lf 7969885260326791331908) (lf 140202833862871) (lf 140202833862871)) (lf 3490135)) (node (node (lf 11476967587) (lf 8412697176895033917484) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 7453151215494289850380) (lf 48933166948361) (lf 48933166948361)) (lf 7047274597) (lf 139650057429118)))) (node (node (node (node (lf 1106053) (lf 12080971928) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 117659959459926) (lf 125905692598437) (lf 125905692598437)) (node (lf 129207314800843) (lf 7969759128750899150860) (lf 129207314800843) (lf 129207314800843)) (lf 925797)) (node (node (lf 112711552868493) (lf 1026943870544150624) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234469) (lf 1053967669210726500) (lf 11611234469) (lf 11611234469)) (node (lf 6107603027) (lf 7969786155846221561878) (lf 6107603027) (lf 6107603027)) (lf 2089087)) (node (node (lf 1243008891726479364) (lf 131953476305008) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802505322647) (lf 8486529206778466173004) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332425) (lf 972867686445547556) (lf 53332287332425) (lf 53332287332425)) (lf 3309863)) (node (node (lf 1286173) (lf 981883686356729900) (lf 1286173) (lf 1286173)) (node (lf 46734143692805) (lf 675614717875765256) (lf 46734143692805) (lf 46734143692805)) (lf 123710025113761) (lf 3457393))) (node (node (node (lf 1409392645) (lf 94568201125932) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368157466630) (lf 1080966177230815290) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 112713566560397) (lf 5903651739295679725588) (lf 112713566560397) (lf 112713566560397)) (lf 15772475599)) (node (node (lf 647215) (lf 1080956280015552540) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 1053967669344944228) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 7969732114849716273178) (lf 119311307530437) (lf 119311307530437)) (lf 3318163)) (node (node (lf 7822230220957885309074) (lf 1053944578661236794) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550824107) (lf 8855473099850629562452) (lf 12550824107) (lf 12550824107)) (node (lf 1558297154224275482) (lf 8191210149419573297200) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567)) (node (node (lf 2214846491) (lf 8412553061706957799468) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 7305766411889671651336) (lf 1630279) (lf 1630279)) (lf 15504007331) (lf 3408255))) (node (node (node (lf 73735) (lf 123157383151712) (lf 73735) (lf 73735)) (node (lf 97318121824393) (lf 1026932877306921036) (lf 97318121824393) (lf 97318121824393)) (node (lf 14966989007) (lf 7969759133148945661972) (lf 14966989007) (lf 14966989007)) (lf 62129454063665)) (node (node (lf 5435957257) (lf 1144013271868620828) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849705) (lf 1053954470104891464) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038939215151126) (lf 7969759139746015428640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260687)) (node (node (lf 963870386017198214) (lf 1080976072030158924) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8523341871) (lf 8486511200076538052698) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701855) (lf 7674737351848366751806) (lf 69825498701855) (lf 69825498701855)) (lf 3211601)) (node (node (lf 123705863938201) (lf 8855355984270085161004) (lf 123705863938201) (lf 123705863938201)) (node (lf 57729259987013) (lf 972852293282758664) (lf 57729259987013) (lf 57729259987013)) (lf 13208400238713586335814) (lf 12080701512))) (node (node (node (lf 6198790635083801870468) (lf 125354526933064) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 1035945574119817302) (lf 129205167038635) (lf 129205167038635)) (node (lf 101553901283135817486237712) (lf 972858890352525332) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023543)) (node (node (lf 1543675923) (lf 1026915284315570220) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 1035953265466703944) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 891800694129475616) (lf 122609976533143) (lf 122609976533143)) (lf 3375389)) (node (node (lf 972865490711134344) (lf 1080987067146436704) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5033746499) (lf 9371999957110039068772) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612367) (lf 936856481612562500) (lf 140202699612367) (lf 140202699612367)) (lf 3162463)) (node (node (lf 12013854883) (lf 8486511174787770613804) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 666609717644263436) (lf 57729796874249) (lf 57729796874249)) (lf 7584161893) (lf 125356540485732)))) (node (node (node (node (lf 1204359) (lf 112161461567564) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 126456052482150) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173398221003) (lf 7674638245168773726220) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 827437)) (node (node (lf 774704907479523460) (lf 1035953268822163556) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390243469) (lf 1080990366486626406) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 855766399552307222) (lf 14295916739) (lf 14295916739)) (lf 210015244501054)) (node (node (lf 117108257235091) (lf 112162401222732) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161174) (lf 8855473095452583051340) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509781) (lf 972868785957175334) (lf 123709622509781) (lf 123709622509781)) (lf 3244331)) (node (node (lf 18143888187405) (lf 1053941280394788908) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 7305631303900850290696) (lf 125907840311491) (lf 125907840311491)) (lf 123709957996704) (lf 3375481))) (node (node (node (lf 4630814725) (lf 981879286968041516) (lf 4630814725) (lf 4630814725)) (node (lf 100617059377319) (lf 117659824472136) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362968260748) (lf 7674539170375017906196) (lf 114362968260748) (lf 114362968260748)) (lf 17114652879)) (node (node (lf 1695889) (lf 8855211860285916020764) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1144040761404145766) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708356) (lf 7969786158045244817434) (lf 118761551708356) (lf 118761551708356)) (lf 3178761)) (node (node (lf 1237015) (lf 117659019165768) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 8855419057754612645974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 882802290967740464) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 2080595991) (lf 954857684640268332) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821732469624815622) (lf 7305793433487435923464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1876069) (lf 12080840839))) (node (node (node (lf 1122439) (lf 131953476173936) (lf 1122439) (lf 1122439)) (node (lf 792726454291169416) (lf 1144026467618766924) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695947) (lf 7674638249566820237332) (lf 1695947) (lf 1695947)) (lf 974947)) (node (node (lf 9731940489) (lf 8633995046589074866204) (lf 9731940489) (lf 9731940489)) (node (lf 132503030800529) (lf 1035944469373550664) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441748167) (lf 7969786161343779700768) (lf 119311441748167) (lf 119311441748167)) (lf 3227925)) (node (node (lf 119307280507029) (lf 1035944473802883156) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015844192430) (lf 8634112174264247173210) (lf 105015844192430) (lf 105015844192430)) (node (lf 105784551419033653416149022) (lf 7969903271426765963326) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391829)) (node (node (lf 123156108116120) (lf 8412670155297269645356) (lf 123156108116120) (lf 123156108116120)) (node (lf 44535120453641) (lf 5903624713299868942348) (lf 44535120453641) (lf 44535120453641)) (lf 15504007367) (lf 119858848129114))) (node (node (node (lf 756688309946753158) (lf 1008922874964869204) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1053937981860438178) (lf 1008926175378800730) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 132506252353743) (lf 7969687076654419230742) (lf 132506252353743) (lf 132506252353743)) (lf 8523800679)) (node (node (lf 10403094675) (lf 1144008874627416108) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1053968763756265544) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 936836690403262496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522845)) (node (node (lf 32437539397651) (lf 1144039660952993892) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235326147) (lf 5682227753418909384712) (lf 15235326147) (lf 15235326147)) (node (lf 1144037465621446862) (lf 8191291226307494019142) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3342687)) (node (node (lf 8338730055520019054755) (lf 8634103141776224976940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99135754527527676485877768) (lf 7231817308207136849932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1925227) (lf 1008923973335646294))))))
set_option maxRecDepth 524288 in
private def p33536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf321e7c065079d0f2603283c89baf0e046eb4ef5808e371a6cbc0631b2d3bce02080df00f13bc61638e8c9ca701840ad8e529ddf16e40154eed81c20772775c0e10546027a774c06102c2054a1e8c06507a13b9e2be857f1d0b128c2a3471781aa3942379c6f30e2d1d4e39887529bdf01146f7470188b210fa35ac0150d6a1c5a368c0d9010e3a142c487010da13b9607b81409dc7009c1d9407b80be01ea770c0ff0055370e0228dc29dbf052c0874edd83da08a238ec71d04d936c60238db08daf0b0432640b98dae02e2742c4471d093b6e0788ed988aa031a76bc0f11dab115c063470f8e1e023a475c8eb06aa23fa769c5950a053b4604281489d9f1cf435f4ecd8dda1cfa731ce630171390e1578e429d9703c4764474f8f5e1d3a764c2b5018d01b602b80b90da21eb435f806d000a39123a0c2dd018d1b5605c86d10daa1eb43ce86bf0e8201ac00383ba9d8f0c4c1b34ec580c60adc0634ec38b0611e2760c0fb02913afe017808e8d63035422686b09d77111c02b83771d753af602b8ebb87be0ef275cc0b90daa1b0c03646db8db602e275bc05702851ac61f280570d613ad636880b89c8b391411a491b86aa246a759c057006601a2758c0d305563942757c58708f1394602b8e6b0efa1c5c119800f000a3942735c0570d8e1ba47354e639cc608e2369ce670ddd1ab600a80b90da61ab2390c77d0e413ab615d864c9d57018427381548e771e7439d47478e621d1a379c77d0de51c3e38780b89d5307bc11246dd8062015c069819900d61b7408b4ea781c60b82752c6c30d9d09a619582689c7b018c71e4ea385720d8a750c08504d13a7e3db872d8f621cb274ec0e3053e0b82740c0e3053e3a0274dc51b14911ad63be86b48d771aec3b24e3d856e38f274cc4910b193a5e3db87738f621dca3d1c7a50f451b6636c80b89d2b1dbc3c487ba8ebf1ec43af4e93847e0c72748c24306393a3e34085530d3906c607081b08f671ed43d98e228dbb1b743d786c09d1b11640634e8b88ca15f2744c04300f91ade06f86b68e3b02e4369871c8e371eb438d4e878b26140a389c79d0e25399638286c38f3a1b0a0a4c059017239940a44e8581ba02e2395c7b50e553a0e077859903c51c9638e872505a11b363d786cc8e471c8c16846bd8d7a1ecc34e4e818096027a739c08500b607ac739826b0e2239fe3d7871c9cc7398c3894e5f80b639ca387c6d10f5a1b2a35bc041013d1aae38787170d561adc35f87451cbd39f636a80b88d6302e436886d50d561ac435f87411cbf397c0364e7b8f3a1d0273cc57d09f939de38b877d0e8939d622e85809ce707ac11a4e7186ee134c1e14de180863782737c0451b6d39b602c80d50dcb02e436886d50d561ac435f86e51cd701a400181408e4b1ebc3924e6988a6031a730ce610171399e3ce86e49ccb1b94731c79d0da9398636b8ddd02811c9e35b87269cbf001c1de4e5d8a6625c20d8c1b11c7d1b863d686e09cb7016401980d31c8301a405c8e410d7d1bc63ca86f09c9b39343874e59837e050203cc05f00f1395e3d6870e80ef017c03b46ed8f5e1bb239ec7ad0e79395605c86ed0da71ebc36947018d561c040e94e5381fa054a373c6e70f2a1c52728c14100d2393e3708e4d8f5a1afa725c1e9040700ec1014e498d6e1c5a723c2c30641391638b80b90d6e1b62117c2bf0501089e113801b045d390e0f582328e4702e43918e418f5a1b4271fc049013d38f60f6824a80fb017c03e479780c60b0c0f6824c8d731ae43cb4e3b8a92167a71cc6790d3636866d086949c6f007471ac029044938ce0238db69c6311842cd4e2f8a3a11bc2fd8dfc9c5b07dc0fc86748d771aec3d44e2b829e0c82714c0950885389e33d85f50d2938960c081a09c4719e434e4e2181de078270fc6830772135270ecdd90055386e2c684950f0a38663b084b29c2f126c2908e15824e13023b0c7a50ec1384e08586749c231d743b8c7b50ee1383e07682e09c1b13543ae87698f6a1da2705c025004e16f2704c1fd1c0f0b0413f4e05857e09f2701c2bd04fd38061d1843a9bff105421d4dfd8d2a37ee2c584918f461e943c24489891202fc2484df98a1a37de24a84b09beb006401383ac9be707bc14b827c9be313dc277810e9bdf017c074825900ed0c1e1838101026537b622d8381084137ae0ad8de981fa04ca6f3cde7179e0f745e44de79bca2f4c1f08bc69bcb0fcc1ed8bcc9bc701941e5868b0791378602f80e702ce01e26efc7431bbb1e543734ddb818600aa6ecc1f103e619d227fc68b09fe019422d83ca9baf019422d83c89bab11742104dd381ce05840ee4dd18cba0aec6e7c465018d373608184ac9b9719a433785009b93009c1be837f02760c1c33a4dc781ce017c0b680788eef1eb43bb4dc5817607826e1c05f01d2096403d4dc181da0b923aac73d0f5a1d52282c5050cd613fa6dfc21b0ba136f628084ff0d1636ea6d7c37b1b5d36ee22a8db980ca0de41e54db780be03ac03d4db58b2e36ce22b857c9b63017c07580789b5f10cc229841a9b5b11541e44dab8446084c0154da985820a026d3c1f504f91e2e3d8878a9b4b19cc33582430641368e2f48d969b431e7c6cfc7b50f653676086818e9b37127c250802a9b33085c10f89169b2f07d415e82509b2b152c24c85349b27144423583b907f5) (ReplayFast.packedGroup 6 0x40663b987830b19405e04282a90db13f267e4834b014140562ca857ea0273f5421050118566072473e500f867a0632806c67f0d35402e07680c6a013118c1e75007856a0a4c802c1ef04f9400e0138feb1b3604d2580c5f90bee2c02800c5f10bea17bc57d47b38f661e7a7fec0611ff93e5e2518f969fff10a42128bea9edf3dbc1dd4e979d2e14da7fec0650a093fee07780e117e13fe622483df1ede0f027fbc3851feb177c1e54ea58bd20942045cea501153fce06b844702913fc615f80c69fdf03dc07d8bdc9fdb014c0154feb8b6a3fa634686749fcf02fc05e86a50c913f9615481e9051209aa7f1c10502b13f862718461079d0ed622d83b49fbf0cf415f835e85d30cf470240a381c6028a171c2e9017a0b8a7eec4950a1612ca7ebc4951fad3f6e2a98e8f1fb316343c387ba9faf142c74784b30ec21ee27eac4a30a8504f607f818c826f04f400c81369fa70d3c7474fd18df21e0a7e7c66f0b953f3624e84be9f970b046f943b587020f2a1d5c3ab003a0ed27e4c0e501453f1e02684371f8b0dec1d64fc38a9e16327e0c49d09813efe24e84c49f6719e420a8fb30a813ef624e83a309893eee0a78fb98d1e141a7dbc2ef1f453ed6347831e9f67152434c4fb18cde17342e5805306fa0eb27d7c49b09813eb6177830a9f5710542a34fa98a92388a7d3c3a30b9d3e9624085a29f471a3c0a7831e9f4315242a14f9f882a15027cec04f0ba13e6e2d785ca9f331a3c0a785210a013e5e0c485429f2b16c40154e199c321dd27c9c2bf06c51c263848756825f04bc2624f918b6216bc0154f8f882600aa7c6c4670b153e2e24e85408e830b543a04f89890e167a7c3c633018d3e1616386469f0716b42e64f81839e068a7bfc457090e031a7bec45f0c8d3dee24b85389ef3016c3a28e7b1c9239f400582349eef03840634f7580320892333c5d90efe199a661c04d0141327620f842119030dec2214c7d98fa06fc64e4c7d990231f40e38cc2990307140e081c919013cde0778f36993b070c0e08c9c9b3b0ddc1f284ef9ede0ef20ecc46109de367429e81d90af13dce0778ed49ee3016426987a51bbe050a365c03700b203347b8879d0dc21b2a7b8c19f01153dbe767806a9edb0aec32d84590c8d3ba60828ee89ed715cc25185409ed304140c64d9d8a7a3672794c08b1e52074a7b3c10b05e206327b2c4a30ace15027b1c15302b2139c0bc41a981fe06a40c64f61831a064408685409ddf16ec77745e58bbe179433a4f5f8b7a19d27aec2b905c93d6e2b7859a9eb303b40ee4f57870a0e0c33a471d810a0ac4195871c9eab39fc1364f538e1a1ba27a8c0f71c861b9c0a04f4f8e72158a7a6ceaf07593d2e22a83ca9e93126c25f4f4783ce3acc72682329e8b118c1e54f438d0e15bc3534f418b5a172a79fc34b05c13cf615d82e09e7701840634f39818a122a79bc59703c13cd615c8ed68e3f07a4135871f04093cce32586490b661832798c0e900f13cbe07e81589e5b014c1d64f2b80c23bc2794c6cd0e053c9e022807a9e4b3abc1d84f23846a004c1de4f0588ca3c12790c37907913c7e18b830f0ce9373e1638dce9e2f118478b4f1d8b5a183208bc08b022e1b7e36f86ce9e37396478cc6e704713c5e27b83ce9ccb39940e94f058d4a3c1278acddd00293c4e1bc84e307913c461bc83ac9e1f00a41d74f0d87ea01ba785cdd904513c26035800707753c1e26981429e0b0b1c3254f038d4a1602780cdd904593bfe2318db89dfb1a941b14efb858e0d7a77cc2c7018d3bde07e81529dd70b1c772c463018d1c96154872504d53b6e38987589d7f06cc04f4ebd8d4a0b1c1b24eb79c861b9c72c4eb58dc2396206fc0df00f53ac6193835e9d5f0dfc1be86749cef01a47278e588e3f1c2c38f4e738f0e162a738c0ef0915398e02280789cb7012c0d98eea86470554347831c86370c6c33683229c8b08e473b83bc8e1f02043874de580b639126e4c05b1cc51ed60288dc88f63010c03c46b1810e1ac2355c05d0d551ebe0dc8e5a89ff13fc2804269810a09a23d6c44b1d5d1e962278e708dbb03e436e479d83723b923cdc0651db51e660dc8eb68f2b06e4758479388923af23c7c0811d7d1e361578e728f130fd46f2406980ae01a2035c05700d501be02b806e8467016c119408f8102023a135c08504d506160418184877f01741df43bd80ba0ef2045c0810115101e0438406877701741dd43c380ba0f0a1e0c05d078108de02d8236846b016c11a423980b608e20a1c0590285051602c8144828f01640a3414180b20502202c08708090236040808c81230204048426d810a09b2204c08708111dae3d2876a8df31ec437c46af8f3a1aba385c79d0e151b7e3ce86de8e9b1eb475a46a98f5a1aa239bc7ad0e991cd639b87348dff1cdc37f47878f121e1a3b7c7890edd1d963c487648dfb1e2437e477f8f321e3a3a5c7990e951df63da878c8e631cc43bf475b8e621d6a3bdc77d0f251c363be870c8e731e543bd47098f5e1ce2359c7af0e11199e3cd8666802b1acc00a46af8d5e0052354c6a90029390e02d8e429cb303ec02c8e58860f013c1834dad80ca36b26d1c0631b45092e031824a84a3018c128424d80c60932127c063049d0f2e03283ca82a701840a9415780c2055a0acc06102b101fe02f807e82ab01840aa43cd80ca)) (q (ReplayFast.packedGroup 6 0x19d2899c02b05fe44c625386749bcf141c27e814d0a5d1e266f38788a25f125c7bd8e1109612d0e2ac8b42a25b129c0a88fb8a257014c1d850b5872a42d2894c7710f01449e28c84b49e5f3cbc0bb51258772175a891d0430d2a19f453e5121872a37e288fc7650f52410a88ece2f1491446e3b287a91c4d44667478a78a22f0e9c88ac2210b9d444e1d38442a2230ec4221510f80c2017c0b787bea21b073c0d04fd1839e16447e881a0a21707d415e8284a21302f414280250319441e3d19042a1bf3ca454b860f15313ca630b861115453c260668f288e3b070438e4c1b81ae3c22607cc1b181d404602d90109ff3035c7fc501d8a4240727b8c1c71ee13d460e28f508e2f0aac38b47b181d61ec2812c67d2049429623390de806300c4034509980724292837c2b720dd422e1f2908aa12f425c84c506183864182580c5ef1601441615c900aa20707140a04269856209a23d6c0db0f591e9602e87a4880b111c20250cd82da4332061cd0b018540ce34390329d4b0b147524fc981ca3f223cec0590f391e3e065878ea1770afc85d40df8082037a704c6071c11369e15e8da6a203107c20e849d21ff0dec26241898312151287ec46521f70b040634f1388c23c4a87cc18921a543de17b831ca1eb0adc12750f38daa00040068f6ea1e303f400c80271f5e0ec2855c0e321553afe0708ebe89df13bc11b50ef8d1a0c84876c6710bd943ae06a86aaa1d308e47268068a1cf19cc1904e3d84a638f2797c1571e5e05e2872c45f0582182432346ab89de1aaa871c4650d4a15f2870c5751fa92ce6027813a960f278c30d8b3893b72c1c31089daa04b143c24a84d8a047409466046df8dbe408c65950df87be42b286ec5f1128d423e2f888789bcf423c6f3509581d20b9a3c4d08f17a61e245eb508fa12a423a86dc5fb128940061cc839512752bde8008af6811700bc045453d821a14f286cc6e7028d435e0f382b3046543560f78228a1a712742a150d18cea3abc867c5b70055368633c8da10d3110161ba84250809380e0fa8e028117032c0458068a19b039c03f50cb81a601a2864c03f07d2170c1cd50c788ba14fc2be4f3f81da3cfc0ee47ff80620354034464583da0942321c643018a1912369c6d303091ff6026809e8ff71ffc3fe85130ff51ffe28c850f0ffd4316367870b0409430e24b84b0a1831e8424b90b4a17f14fc0c750bd88a2052285dc3331be542e60dc80d90291405e7508721202d42de6ef83c2a16b1d7c25850b38fba0ee43f350b1895a19d236fc19f0332300a061c06100ca14140618fc10dbe15f2857c52503b93c1e0e38f06a15b42b41f583f11b0142b66b683f71ae142ae15082e0a1531a3c19250a7803e06b419a818c811b00dc066808c9743172c5cfc66f09892e765ce8ba107a62e7a845c3dd21154296148808ea147157c39886eaa1430194030866f213f19a428346bb8d761a5284ec0d505561d340a486bf000601a284dc3e107da2efa84cd0991ade0fe46b8509987de0fc46c2509787b20f941f18d7aa12b0f8c1ef83e51b19424e00f8017068e0d2c099509183d6379272fc2af1cbd4076347901ca0f32f341ea8bc499df1a2483c4ced99da0f7c6774e659cca3aca847d08f07ea0fdc6c2508f9afa0fe46c0508d8f421d7c25a508b87ae2f02844c5ab0b99421e33786690a0542162d585ce9d830acc7284cb183722f6a604c02f1c8102360cf808c98033004658819d181130060cf819918012e363708140971719e434c4b8186aa388a5bfc1bf1d811b7e343907e823304645c68b7d03362e2a08cc119170206745cc4119833e06645bf408d811a1b7c08c44ef802600142775083839605ba840c4951c3d2f661ef83dd17b141f6061806500c215fc83e857ca0ff0194030849b0a0541f62518502a0f708d437381429ce71a7473987baa0f3018c030835b05ee0c9283bc5ab0bd941d61159073868e08a2838c1e70e7e1acc103506f84ae01dc00d824a9e131b143a183df1e111aae3558234a0db19bc33981fea0d70a141a1827ea0d30dcc1ea83ba8ea3011c03e473b8e761d42833cddb07953b1e1618ec6a0cb02fc05e86a50c99418e1bd841a8a7b14f40ca50618a66061207dc1bf01f6050a82fc1c501ee050282ec4a520b70e2433a505980a20eba82bc1c502853dae2068f6aa0ab06bc09e4b2196421884505409d813a10fa829c45f0c0a0e2420e50338ade3d0c28f8d0b187240cc2cd8e53061e126c27e84bf1b76177c33a5051993a10fa827c063018d413633d8694a097126c824c68f0ce9411e0a7868f208b128c2a083b50a0d410e33c8694a0833f2c78e503f882a11027e2c5cd0b96014c7e2503d8d1e13f2771c0191dc540ee2928fc0a073013405250378a3a389a81ac3770d5940ce24d856f0d0e1402818cd9f0d35342e28f8fae98370a341448c1a981f303c1458d0a8807100c29a502f892e12ca816c49b0a421302815c5490d4d36762268d9ca05316ac33a4c058a4630e25fecc0517f94096632819d184d30168128c45033a30125fecbfd1959409e6608ce70336309a61cc56f0b392ff661c819f17f940960cc819b17d1408e0ce8c0aa0430af40fa824ca03f393c0a04663856e07b4129824c872725744a783931279197e32f866309a940760a7849b097e140428184611b71406e0fd81fd0ce9) (ReplayFast.packedGroup 6 0xe446ba8d73085230aa908c5cb00a60892907c0bf0afd48361dc8d84a41712946d55209894a45ba7c6c7871f19481e2528674a40b1dd4901c7612185480622e841c8d7719f435d8df8a3ff0e446fc5195894643e2585cb0b0c42184c4f14b0b961618544e5518da31a4652854c4970a6d3fa60a790a8962b006c01483ac93f316ac7f449d193f2184c30a89d093f32c5431089f892bf257c2fa893ca3fb08742e84f978aea3e5a8fdc5190a3621d2583cb070c1e18544f251138b62083c2e740998132444a8fcce531b7946ae8fc8519235547e6521851b14c947de3c4884ca3eb115c206843aa3e711742bf4adb80be01840bb4ad995b6146456c51f18bf620b28f7cd8d1a06161c6c84b25a3c62b6e8f78b250a2a2b6a8f7c50f0a362b9a8f6c485087d2afe33c867b157d473e2898a3e951312fc8e784c494fb47b4544854b14f947b62a9854f14e142862be90a090a7215c2898852a3d7245c2fd8904a3d317ec52351e7954647962fd8a48a3c7144c28e8872a3c3126c8b751df90ea145444451dd817e15e28edc07502dd0bfe17e82ff00553fce0438ff2a3b316c40ff5163a2c611028ebc37b083946f617e85b10ce927564ea86130c2a183c4eb4e918d1a3a428d6c459091d46862ac8b8aa2ff091c87cc5ed1c37118c1e44b758aa6144c6d04b219bb20892505c50b1c350e261c485ca93ff00ac17e90d093ab2c8430c861b13a90346068861b0c2e27fa068cb750c3e282a011c0d1004646827e9c1cf0b192c666cf8fd2804746f48148b19093a150c8bf90f9004612042cf859b0a4a46b40ee517b8c3a2a5a8b8c51d14912c661a180d122e2460458c517181a245ec8b880d1205243e420691a1093a0e8c1a181a5098a110c024809f017a19328b8d029093a150c06890f90866131408891710a12119c0bd8a8f1fa2234a8eac2d704b5474e122835906352cee2a78b3aa3a3154c5a351cf824e14b28e6c68d237f16dc33a51b18092038c04f40d1868603448df51a588d6162a8cdc1271741464617b904a87c30fcc1f683e11ad92d062ac8b409dc3127477047cd8b62083c2e640d1a322466c30a90290746069424e84c5022212fc28490f90a8605ec1a1899d1172263c2d4867b1c4e17d406887a70efe175c8d883b9132906962d585ca81a318544d187cd0846267471387a101a21be44cc81a509024692068c679039e1e843cf87a90df2367c3c38f81221a2e2c34d8591006e034282cc68b0ce90d5e11e85b703fd0346225855701a20d5a770c4bf1f820dec82c4023a39a10740148023003a43fc2928ee0a39b02fc22990af8b3e42bc2cd51cb893a014c02784c49bf737ec82151c985ee0cfa8e3c1d710b9470628b83950961107e229841ea313090c8c4519b8686466a814d029237a470220fc481083d47068e091a1868646828e2c0e1013d470e8cb9172a38340a41a191bfa33646f68a991bb88be1082837c0e920dd46e63bd8744a36f154c34c51b58cd61a9a814d029068646d48bdd17b144146d630a917b131546ce3d3877f0bad46c634390e1066a1a9a8d7c2df0cb944962d491249f2b17442e683a71f2940a681483431326185453551ab8a3a28f28cbc2bb0cb93ab6756865ca26f1e1c3b787650d0212542a99136a05340a41a18345117218544695029a32e065c8148481081a167c8d6859b2356148c0ee51ad81da19728d5c4810a56076c0b1865d1d8a0aec32680c70fa2441e17b903d8d1a0c82814c343232e46ac8d891072052185454750298686465c88381cf0c2a292451082f7235a40f481485ab2112375c2e584330cba370c3c451079332263c28c81cf13160bdc8d690291bae26548d78553086616346c18d790f0a0f5c88351b193461854552503d951e46b45248519153a0ed471387a90f0e16342a98a79094640f2814c4a3207a1a3c81483b4a35f263c6eb89950aa616346c18d8b0f0a0f7488351ad8a5e149c25190470d1e40a28d5c343234546a6347814f0a01469e240859ea34b022422151a3a33646864cf861f152d467e240859aa33b0b7c16b80c6a337184430a899aa30f461c58c5199809602928cbd1810686464458c505b870e416a8caca5b232718844cf5191a3020d0c8c3518f8a1e14645a051878c22461a8c0d1532301463630a86131321462e22f80c6a3131a3487b4b199632187c30e89d4963327fc3108b18a30f185430989d2a30b0e242de50378f4640da8c1cfb9207a053c297518188be10728bfc4ab0316150a8bec453083945ee1ad86890d4d386e2a98e1a95d7143c28d8aeaa2f30bdc7f551778702116c20e51759ac235641e98d52a2e7117c32651718866114c25f849f093a10828b7c6870ce9453e05e80bf229d45b62fa8978a2d7073c44b516988a6166a8b3d0430a9e1eca8b2c5f70bf2292a8b1c42108a6110a87fc02b026643fa8b0c11f1dbd457e0e7880e8923163424886949dc312fc260837b1dc12cee2a98b3a825f0e94097515d835216728adc485088545661c48420a2af117c160914ea2ab198434a515387120dec2e551518d1a0c728a7c285005210828a6c52309f9452e2f8904c86af0d5c38751498bf61a528a3c38d0b9545162f88e38a28704140c7514181de123a89fd05d084144f633f8698a27711bc524513981e20b9a56cc5130a3a2b6289bc4b109aa0f4c2c551359b9a))) (q (q (ReplayFast.packedGroup 6 0x19c43379257073e0e341a289ff256e3e5408d92e519d2043c0a592e699d319a43388105237605ec5128a15143633a450c52e99bda375428352e58cd219bc2848ad9029a35ca951c14b064146ee19092cb063d33860a791a90ce63ed20d6c9ff0b9a495c1cf83450f9a4adc962802b2546046c8dd81ad19c2149c97452e384b21972670c11b029a4b8c21c8e5b0cba09640b741ad82360414085810d035a4b9433a816f0a4e1a3c272825906c2338451252e9a5ce49ac0a592e102ea095419052e7931618545104ce1943633842a78a18a54712ac0c385471f8e10cc206919725454b9608d8105035a05ca971c11b029a4b84253843f036a11f42428d73018e3bd416b82c504c54b86335866d021d4ade92b85ad256e4b661d185caa58b0e9c8fe52b793fe495c1a285ad0b9617349498fc70866103c31492dd2547031c92882df2589495e1a589ff0f9a4adc96992db25b20d1496e92a30056495c59485930cba0b7c6e852a3868a46342d692a30b994b7e346824321f14b7693987d0a5b716bc1d085caa5b346344ff92b725a61f342d685cb0b9a0e8496c92db068a4a4c93992a7082e4aec2bf8b28a5b74adc4ff92d90b5a172c1d085cd25a61f343e88849068a00ac70b92931652105c2bf52d98b5a17341a292a29113222469a836f19cd4ade95b918ca5af17442e685af07594b561aa8a26a5a70ea48fe52d18ce219a418f52cf847607fa966c07904c14b2e11f8362a593179c33a486386aa218a954c5ad25513c4684485ab04864b1c10e8f10a58f1a342f652c580ea03ca961c07504c527fe1a589fea51b1a346cd928ca51316c410885cca40f0bdc9114fcf8d1e481a575c67d15d527fe1a489ff25660e8c7e784c5024e205a7e7c3a31f9d38d609381d70a4a16740da853d098127fe94483492112069402985ab120238d47ba92ab044a1a34123839f00420c8418e85ed21f213cc31789ff06c54a261a492891212146c4824e3b88ce38ea944c919068a4a22960c225257f07b491152b391ce1884483522d85de3faa0d7c1af0a8d44c62b38fd49bcf3cf49594d21893648b2686c3a1093e1312562c6210c2a2b12683c68b2261305e2d88de6982330446908c21051a3432608cc1105120a4460b4c1198220a2c68349a586aa269295ec355065d4aee9359048a573115c2bf51958cd646524c1c5f513052ca60c38b28a093128c82452b78b5a0d14954d2a90b994ad61a78e389c6b069471a9088a56749bc9364ea98b5a173475480530b954ac64af85190a36250a71ac0531c6a0eb2957d27f05720b8279ed26f1e794ab60f78282a5474a8c94952ab8ce207c490852a98b5a3f149494f75804a3dd2953c37b00554a961bd845f08354a8e313915308354a861c3841aa53f0554190529d9a82482e93d920aa537053c9118fb525330b0c12651f38a8647cc2a35297858e193294ac7692101428623083ca9bcf19a43378de721414a4e2d6860d03de49e26a0c2ef20910c8e191831a9a7b18544c34bb1976234f41ec8d409cf303141e58e78a5230f5c5e450a19bb64284015526da4da1972947c68d251b49ac33a528ba4ee19d2944d25512060d5471c52879ec605ba8f1d2790505477e8f191dea50b12c424a890aa5070c84940c1090ce949fe05e83629b1f189c31480c69b0f361c5ec8d8ea4fb13742728dd8a4f71a3c89852798c1a18a413e49bf938214644df4ea98b5a183475485cca4ef0bcc17a802aa4eb0d8c7da526b85f249aa939c0630182492a276c4ed09c219d2938c14b02e149be05e80bf0c9949b622c848aa4d70bec015526988ae122a5cbcb9709a62f32933c2c5049921d6438851910e9427602d909ca4cb0b14128526388d61642930c14b0635497e34784a705f619d292ec4990ab2387a92dcd4d1ad60db468252599246153c49252579b3600ac09084c0a4ab244c2fa89049a6f053c8d48505094a0f2a674c54f2409337e0a7831a957f19cc18e48958a5e3eec2934893957e1a52444c36906d6337a443c887112615644444891912a152c4484ce199c20da41b78ce899c334dc1b58ce0a1e70aac7a34e9f80ba43ca34fc6910ce904e602883ad02720bbc757432d86aa0cb474f869ea4a704040818674a4a30754063524f83d61c72926c3552019145e2358516a49701845a8c36306352ca6255854295d719ec5a845178722145c6ba488d89521072441c8830a1e2232205c43f193a102c6ea483b9076146c41b487d8a3621f241ec83b0a1e20f2570caeb15c2145459452498cf219f45a94ac18cf22b02923c0bd06c949161bc83cca487098c731825ca48317e42fb894aa47f19e43db869a8d331a0426b8698a47b02fc2c0523b890611ec063518fa31e144c593511da23a2a8a91cc68b0cea433e2da90cea46f4734015523594e614545215233873a1312918c49b098a48be02983af005208a226bce9509ad48b634590d0a457199429b52299c2e29aa913c13f0635489610682190055488e3478e2aa44312947f54fdd82223f7280bc2a9202d278e30f861113c5487e3b4879ea43b02e439c855e9d2f1a0424c85591d2e1a727eccfd90d390346068860f0c2a18445004b3f8a9e154c59f48878a9e154c443521b8aee10342a2521988be416c210521780ca3b9290ac0290959481690290a8a4273d5c1e84d738a02140c230857c9857) (ReplayFast.packedGroup 6 0x152c6fe44d78d02135c34e535d892a1a0474785530a16135a39dc525098d0e6e1ba84070e760e6a7ccc49b1f314d6e685851f00a212fa706cdf7092a3832201c49908054d660a78174a6af0b7c311824ca6ab03fc0818542a6a7120421d53518582466a9a7c2b304712afe3358abe9c8b17541598e44a69b190c32384650d4d4d2e1608284980f11541e74bff8b3603bc2ce419f833e06740cc8c06833f2ffc0cf8caea68f4d1c5f6534997e631040cd8c4ca68f31240cd8c3ca18b43144be85f112f143162f785f71301426601c8291218a42629a2c03300d54d0e9298132a6830aec76b533fa03609f299ec33d1ec14cee1f183e518ed4ce680d8e04a66f186c30b89c2a3af114c8eb533380324cca987c05300560e8498753358b924c3a999c027075d4cc6014802706023aba997c0eb00fd4cb602285cb04554cae0fa82bd04954ca607482b705cd4c9e08281549bd3010c6f441e381ce078a992cb630a322cc2991c45b07020f42838c5d520e20ef2990cf79077a4c7e00680131bc94c762a9880b839e202a409c89d039e204a98dc56b0a8545a62b491690a814c660a78176a62f152c2c65315a4d249ac9115311888e11da987c05304594c361238224a57f086c84452698b6a0f1c2f6524b85de4afc94d50ef84361f346df85cd06160dfc028811d005543ae339866d0a014326221848f081e1102834c2c504b940ae02992a69fbb0aac8754eb980ae3ae276ac2250682381256dc25503da092a3fdc42521911fce22484cd20d11f8e075805f1da91f7e15e80c68fb711341bb83ba8fb3041485f47c181d6164c93440a181ca114c21a80a1003a106a2c7c7d10b1e1f223a4c75f0e91163e3ee87e30f821efc2898cef0faa030c031806106420bac339831b069e1f5c3f987a10f521eac396875f0f0e1cd4197817b0fb61f5c3f1806300be005c010858f08d61f643ef8fd30f8e049c1a584c5221e0e8c0e5822d261e0dc22c7c7df0b1d1fce71390ef0fcd163e030805f1fa6163c3e381cb26211f7e2a4854b0fbd1f6e3ee87bf0fc6018402f85270fb63f740ba47c5869e40aa3e1c0d500d51f06061806300c21f0419087d08f83030403187d105ee492a061c7e3261a144c3ee87c11b8a1f8c98685190a12007c00b8adb0266030c3e147c1a61a19ac3e087e30a2614243fd8e150f891f063f1930d0a321a3c3f98e170f814c3698a87e30fa21a3c344930d0fb94c5603180610fa21a34344831b0fce1fbc1a781b30bea1f5a989c60908394c46093816ea61f0b2412d47df8a861f7a986c5530fdd4c2e1ec8d76a6131cb419753078a3a3a647135305827605d23fac06300c219c433483208fc71f8c3fa93038182018c03082ef06820c6c190868906c543be032806300c243ba980c4d318354bfe3af8df6883f107c64e52fd8582406c83552fb8bd2499a35ac1e70d6a435a8abc60922ad42660679098a00700a48014e6580b23982069c0d31cc94be61f5803500d54bde38a86c500d23dbe00282349837306c1ef8ddd0f3200440018f6e96ff020c5bf52f5808a3872979c56f0b3d4bc604a840aa5df01446fa8134a5db085c84452e5868e2122906c5f524194b7602883aca52301d406351f58d4a167a8cdc0ef1d1945ce0ed8c169f0f14942604c178c623e1a594c40d0a8127fe15d900a8f6715ac2cf41b38f66410a0d5c0bd017e1922090c3490696495c090834503664b741d181aa836712048cb81a50b9610ec2d69172835727fc92b81210902197416f81b3165206ac2954b298cba0b7c0eb8dd10b3d06ce6e8859a8357120432e82df232e031c2b6845f0b3e06cc21f412193fe495c96287cd068a06ac1d192db0b9619bc262812125ba00aa0d5c34525ba06ac4ff9257258a1f348cd81a50b9616bc9728c17252200ac59491f50afd4a462979087005605444244c17a4ae466c0d289ff0b9616bc97285ad035614bc9629163012a3bcc60b8ad9109a39e684b8bc325222f5a60bc7cd0b9616bc2d6802b25ca19a433785d10a5e39e460b92eb1baa19149218ed708754b961da8f4b0875466e0d5852f13fe495c96287cd073e00ac8cd866f0b56172496692e51652061c8508547081a15fc975c151210d4b96334866f005614bc9728ad90af60f344268861110e36446c192b707ba36c46c552e986c60c7a966d2cd017a0b5c973c07904c94b9673c92cd25c7054428190a10a014b3612892cd05be09728cdc9ff0f9a495c96281ab073e00ac8cd84ab1652061c2a3840d10924aec2bf519b93fe1f3492b92c503560e7c015884924d64b8c93d8ad923354b8e96f868d04864b560a88320a3370d144ff87cd24ae06ac29785cd109a466c962839f00562124935886124f615ec1e68887256e49bc03c52b79b22360c1f28bd4a337188c9498433076a4b8c3c44ce9a4d649ea0d6c68f109106ae92b81ab0746466a0d5c34525ba27fc92b92c50f9a06b42e5866f0ce216bc97389ff035a172c2d786710cde06941a287cd256e495c962802b02364b940d5810f029605341e68a250af6149c1b08a1b14fa35e46b38d911b060f5c96a41ab823627fc2e585af22c64b1408281ab19d2149c0b94ce98b5e19a433781a525d210ec23e8f4b0afa305a0d6c9ff24ae4b143e6839f035a19bc3388ce925cf00ac08d8b29030e043c2a3814d081a15fa674c1ad0b92)) (q (ReplayFast.packedGroup 6 0x2fbc1b787db17be4eb47fd514f8e7a1b843688313028e2f6a368cda31b2e2fb42e991fb07810afe19e853d00ca11847f880c9057e2f9c0748b7d0da2384e7288be28da3369c16c932b20421a3418685e30ce90afe19e853d08c23fc415f8bef1bae14fc8a784f5032a182c70942bfa7a60cf429e84611fe2032415f8059010e111c36d87530da22fcc78984e317d63ffc1e48375080e00a49eac5ff05091b4602c833d0da2065c80791091fbe006401385b3251d4f4e02c83b521423f845f7802717e6403c0cb86d0a7a30f7c9e7d39f09dd4f3602f80e9018d4f261898e5917b54f1e1ad93c186d62fa239bc3df07c62fc42c98bf2880b03c45f880ed17be032405f8beb1ffe4be41f586bf0d921cdc3ad840508ea14c42c185870af22fd29d8c3e5077a3b3e767806e9c9b0d0c9a54709810a0ac473e406d80c211143848b7d27822fcc9e4806d17da4f1c9d8406d829e11141e78061029e1c249e0817900da2fc45f98b7d0156174c9a885e917ca2f8c5fb8e5f07f23932036c0ab016a1124223844b17da2fbc5fa932313fe01b45f353c18e122df405580b7088a053c9e08bf10892111c5f68bef1e424c8c5f585d30bd24be45f186bf1cae08e29e0c70916fa02ac05b8445029e01848748bed279a11442268bf517de164c9e0857f0af22f8c344853b06220b1433a80c720a618142f08485269943a67908c0707922fac2e9868d1eae00d418890e917c54f06233814b279a2fa49e1806127823fec9e38bf29d970aac1578be71d962f929e6c14f00c211142288bf50d4a373c2bf859327911c260a78161279a2fc49e18be9061e0c5c9e78bed058e1c229e7cf571b594f360a793cca793053c9e4817901d62fc49e6c449088e2fb49e5cdd717dd4f2605580b51ff603b4224844708962f9c5f68bef17ea01b499153c7815602dc22283e3018e0b045f281eb278b08cc726ce4d00dd4f0e1b58bdea783058c7554fed9d5e3fb29dfc0631d6601a45f0802d03da00d40158eaf17d5078e0b6859503c54ef60dc81b717b62f740b284e7264d4eee5f981651d554ee61ee8bf6a76f1a5c2b1539f8baa2fda9bcd3ad17ce0374019806b0d7e395c9bc8be30556079c1195379a75a2f9c06e803300d61afc39e8445276e174c232845f17ea2fbc04387db0992134c2658bdb17e6058c9bc932706262f745f481c1273d4ede75d845f17dd4ed60ac8bdaa76701ec9d3c0e701d241be9d18bde8ff707b412a824c8e1311449d38bf48b870dcc9d6844900ee170c5f380dd0cae41bc2ea8be3058a4ecc22f8bef26221c243fd53b381ce017c06351b981ae01aa838c2ad17d141be8dc83bc80ef1a4c5f98ef517d60dcc0b680e7275a11246f78be11d9a00fc8388be304ae41bc03b8fad0036499c8428910a7632f8c16280c6a75f07b483a447981ba195c23c53ad87be0f6c1e98b7d27572fcc77a8beaa37346e42fe537588ba4dd26f2c05b0db637943a98013081142460429090a3af10cc8eb53a980be03ac6e753a788921f8c5f853a588662faa7aad0bb17c91f6627b8dd680db174c23080650bd22f8c5fb82ab0fb23dcc0638bf101ce2df41fb806d1eaa2fba036c087088e01b27aac46100ca1f6406380e716fa17a45f18dd709ee1c5e38b8bda8fb30b1c3abc36917d1029e21180a717d207040e28bdd17b614fc3ec8105068a0652053c45d014e02cc3528f05252e0d8c32785ff0c120c9c23b8be51eaa1d5a9d1c36f17cd47ee1f28bf69da70dbc5ef4e0586660d2c7024ac79da6141a555c2df0cba03ac132487f90fe2f0c1ef8d7490ff0f4c1ec8bce90eb21d48fd851d10fd276630f861d13b126ce1aa8ac6934b0d5455544e989d2137c33a486d934a26ca127d3a3049d218e431886ca747191413253a189f619d2637d26b1f6910ae3478500884b1094637842b17e11096218842517dd4e7e1568eb887a3118c97d85e900520f429cec4490b120f6c23c539b8dc639fc134539980a60eca9cbc04902754e56028813aa62310949885393808e01ea9c8c37b0761089e95582269c33125c70c8534900320940e78800a71f042c0c653498c3a26f29a3c33524fd42b61ef83d3178941661f48d7c9aff3f141d54bd197a20f946bf503589364162259c4950a1e12ca36fc6df269130060aa831e97530a748444b878486098a356c3e5215905fe226903482fb05f40bf86ac970b30049a34b83970a2ea45c18289170d2ea6145828d175143b633690ec9d9b2f842e18bea9757126c28f850283a7066c0e94ba7848617b4338831c8f4b1e947669060970b2e145d3829117554e361da8f4b087d4e2e12182db04b92e7e1d18b9f1f4d46fe34291bea713009c2549387831a151a9c2c39d0822110288ac3a922294e0e2d882111f4d4e0653a85f9147d4dfe07b8144a6fb079c11b4cc38872330a9bdc0230a8122462438890965b146c5964add95ea146456e4b2d8a3a2cb29bcc153004a09429bbc2d7047e098a44ec51b127d22460ed85a2910f221c448889ca6eb0e1c29d8420a6e7494c015537186424a0c8258154a6df1274260936d827a151a787c01b1e1d226e315889b0c1e18d444c536b843e42229b4c2170b994d9e1d184be99d333a401549ff88ca27fa9b2c4a325414d8e02b80d5055202e28b0c49d05ee062c8b0536189361a3c0a78502a6bf153c5c54dfd8cfa) (q (ReplayFast.packedGroup 6 0x3c0c5fa45618686380c19f40b184a219341ad906b239102be5f182b3055e2fa45f2833317c60aac5f382a7015e4f345be82b317d2007c8828bdf248e2fc41578be5016e02a40138025050a181c1af8f9305f649ec35290130c6a2fd408483cd17b64c045f640af97c60acc5f482a7015e0d8c1578be505660ccc5f440af88be2fbc2318bed06ee11945fa801f248e2fc41578be505562f9c1598be9016e02cc05880af054e03d401286970c7609fc1428293064e0cf45f08bdd03ce14cc83086ef0dea1abc39880330ac22df42c393aaa48f11647654e1b9c360abc5f150138d46181c33a479388be18148094011858a00cc06b8bf707ee4ea40358ec50d7e03b416f82d90e7a1b843bb8bdf248e2f6c9da80110f26306c3258be51b4e4f1c6cb524797be491c9e053bd85622f92923c2c506263af49238bf50d2e1a8c22581bd0b0e158c2648ec303f2178412853b597be06e40a053b386d603b45ef53a988c6109c5f6537980d63cd61fb8bf68f27174c3c98fe295a3118c772472385763a32212c1631d050e0e04282890e450c3e0078bdf061e2f9c9d48ef4861f017c0078bdf1e6a4f0206dcbf701b60e045f7837917d611840078bdf00be0c3c5f8843d084a035c22383e910de0e0c7f093bd0ba62b440748ec5279a3b245f182a721222f92568c05f17ce0da449d8be900ea373a1c1cbf107d2003c5ef8bf30b12168c568430f81b60e0c013800f17be4de45ed8f1709ee05647f5836b061e2fa29bcc0db06f20e049bc80eb003a01e4007813f02e54de622087c081b7428406d82bf8bd22f8a06dd37901b62fc4230800f17be0afc15382ab279a2f9a15fd0a10ba611841e484c909ee2f6c0dc90d917d2035c8488b7f17ca0afc5ee5379801e2f7c23083c909ee2f6c0dc84c92142174c05b8deea1b343649a740db801e2f7c23083c909ee2f6c0dc84c92142174c02f80eb018e051c16086e917ca392472f40d781ae036c9bc53ab801e2f7a9d1c65b091d4e7606c80d526f32f7c0078b7ca6af003c8375311879e2fb2881c4d307813b367668bdea16f1afc37091029deb0db45f44ecd86da2f9a722c2a917ce06ec60d4e1b85522f9c6e3c0f108b23b12277c3e50baa13ba3f1cbdf0ca30c4c9e04427889200cc1fb91b90d921d6c06b845f17de194421384768e872f6c38ac3130ead170e03183110cea3abc0848d9b0959081616281e388c6191a06ec07f17ce095c933801b276501fe0078ed280ef01dc5f4800f17be06e403f8be301ba1c546ee814709a64ea45fa40dd83ce4e7c11b407f801e2f7c03f8257274501fe16180eb001e2f7c0dc8e3300f61f8c5f5801b17ea0dcc12684d30ba642dc0a34077a786003e0078e450b862fa412b9356801f2fdc0738be3219a2fcc0b68ef503c62fd40078bed26f2371c7318be5003a00b45f08ecd03d63d1470d85d309d6397c5ed87110d660814144807f17cd003e8668bf303c62fd477a8beb17c62fdc073805f0baa0f5c1b98451077a1d1473d8e490eb2397c5f282c1001e2f6c79d919b08be2fc45f7807717ce037432b9310801f2f8c5fb85d5219a2fcc77a8beb07ae0dcc0f18bf508a20ef43a28e490e86377411b800f1e0d43363498bf69e33031c16382bb26ae2fa2772c2bb279939165fb90cd0d262fca2e1c0e71dca01ec16180e700be09545f08bf71c8a031c5f6845917e2170c34993aa9dcb0b0c02f8045008e2f845f58bf71c8a2fb42e1919b17e1391602f80e705863b926f7cf19028d01fe02f816d1dea37bc5fb908500fe2fa48828e8317e201dc557c46317d901fe77a816d1bde2fdc7668beb01d204fc1a78e4517da4e746e3807f0992007412b8dd71b5a0c6c21e8425155d39160b68bf71dea2fac228837300ee0f5c5f88e45265e095c5f1539d9bde2f84074939d00fe1ba412b8e4921ae2f8a9cec1c5028d4de623180e700be43ea9abc36917cd3bae2ea8eeb17d94d161b68bdea0f70cac0c2400b8012002c83d532b97b61ca61898be8837702142f48bed00ba2fdc06480bf017a06ec5be80eb01ce4f345f88bdf17ce112432b82a905121c8c16881bd0e522fd43ad93bd273a2fca0ddc1e9040217a45f68bf70ba6032405f803307ca01ac6ce86bf0d821b1c5f7871b03761acc3938be705520a247f2820505a217fc766865706f62fc4219841c837703c45f881bb08923f8e2f48bec837703b45ef80f117e20324370873d0066174c04285e917da3fe43c984c9002206ec05982b117d217842f38ec302822f6a761c31302b23ac608392808377015c3d7874d17b606dc0dd8bdd17d20c4c7f147d981e22fc4223844908962fbc5f687d917e9306e0748b7d006603b45ef80f117e203240dc8c1b088e11245f78bed264613240348e4f028d306e06480e916fa03b45ef8eb117c606e40198085017e02f460d8bed2656094403487af0d7e0ac43708be9028e0c3418a84c92425306e0768bdf01d22df40dc805701e22fc406480bf07be306c269934509922fd436486c30eb61c245f48f050d4a193c761857ea65700a405f83ca9d6306e41578e509d430aa41448eb11d4144b626484d327693ba60e381c3037a2f6c5ee8bdf1dd24de45be50658586009408590650cea49ec3458250a0cb03d4013802509920b0c03185e104a2051437587471e8a2fb48968dcf1e0a41949ab860517ce) (ReplayFast.packedGroup 6 0x2e20c1c0a9058a2f8c1608be503d60aec5f3939d058e2fa4062810517ba042408380770ba617945f68f030de608d205cc53108422fba057c0a9017a04145ee801f038607045fa8dcf17d102a600f80a9018e032418c8be9015e2f8c02d810517ba020c084810700ee009c05c82390bfe19245f785650d46386c33a860706ca2f940a881eb1c861c443898e7f0e9e39f4136818308111a8e18c871d17d11596083810906322fa411c864917de174c2f2856517d91926302871d0ce908e605c801f0152031c064831917d202bc5f18109020e01dc01392970c92174c2f2864f17da2fdc2b28bef083a108c2428bf108920f7423b8edb0471159600f80a9018e03240578be3020a2f7403b844d0aca06dc5ef800f1ff64eb43558b7c8acb020c6e440b9803e02a406380c906322fa40578be300b604145ee80830212041c03b80f5004e009434b86a30d4a19d45fa81c3155e2fbc227853301721b6436d86f10e7239243a990610aca0c9c2648409050a390c5f244098bfe16cc20483cd06ee2fb2557c6051e7d1c76351831706c902a655780af17c61e940548be5088a016c0828bdd010601dc232845f17ea2fbc0e1853306ee1b6c3a98601081102a60828bdd0152070c2328bf4815311140578be300b604145ee808300ee02e436d86f10ea6111407a802508c6119422f8bed17ea2fbc299906106ee02a218cc0af17c6016c0828bdd010601dc07a802503821e9456d86f10e3a1114231846508be1b6c5f68bf517de1d4c299906106ee0cac18c84088e3b2b6c37887a5020a2f740e080af17c6020c084810700ee009438e85d30bca2fb47818be520d63b342ff860917ea2fbc22885331bc93c0e0e0807701ea009c0f5832b2122397c0c2844d0e2214c45f78e7f084217fc1364ecda0d6181c30486750a8e3ffa38ec01f018e2b6c37887a5020a2f740e080af17c6042408380f5004e009470d8f710e3a2fbc781906b1baa2f94298907a8e3b009c7b88eb917da1e940828bdd010601dc0e080af17c6016c0838109003e031c70d86db0ea61b64390802506ee3b348358be503d609a430a871c9d9b016c2ff84090a623ffc33a86071d993ffe35084f90b013dc63d2810517ba020c03b81c1015e2f8c02d8027020e042400f80c71c361b6c3a98adb0de203d40128bf51ee22fbc299906106562f9483586070bfe19d4204837717da13ec1e64f7197ba3c0c79fc54308413c0e02d85ff0c123b369278be49c37386c5fa8451089e2fb45f78793879a1e4c9d04e1b9d722fb42248bf11c3611345f74e1b9c361214243920120a6189433a84f90afd3ae627b83cc95b71e940828bdd038202bc5f1805b010604240838077004e02e456d8bf51d7211242238bed17de13dc2f293229d73009c0838109020a2f740e0808300ee02bc5f1805b0f4a02e400f8445018e2b6c5fa8bf11ff63b5c7664e1b8c8e192c3028dc78d4219d256dc45117da17947a247a5803e1e9218cc5ff20d62f92057c0af02960c4c5f4831904860da41b58be71e7e2f7a18cc01f06321e9606480d7018e11645f84319804a093418c8bed020a2f74057831317d2070404180770f4a2fc4224836906d62f9c5ef866304ae4eb45f08b7d00663ae23d2c0af06262fa400f919b278517ae7fd80f120dd0c66057810702120c6433a8151004e178c1e640b18bc617ac33a40af8212041c01286af04a102a6204832727a901de01282a7015e01dc12880a917b6041c08486ae81530a9c0588025015e01dc12886370c6a1e945f680b301ea02a4783814317ea1324266857f17e616549da40a9854e007c0588025015e01dc1288637018e2fdc31a85d30f4a2fb405b80a9004e00643758ddd0e8e1b1420383dd077a440c1e0800706ee0dcc5fa84c900d62fbc5f5858116fa14ec29f8fab075e2b6c844440797e203ac5be83e500dd01de3d28bed016202bc05b80f505f601dc2e985e10c6a18dc3578bf724f604242558bdb0b022fd47838f710dd62fbc3a3860922062f941ee8e1b17e101de17d87a517da02c42ff80af016e02cc05482a701ea009c00c801f004a09346e38be705520ab45f28be90c0e182418983150cea2fbc5ed8d9b021a0ddc5ee8f0316fa09545f08f8327921b8c3a780770762101c7ff8bf09e0705046ee86c51db347ec0374dc78cc6095c5f08b7d0022371c5f84ec7804e009475285e90c0a0bec93d83cc9bbf007c0758ed88f4b02bc01385e91e891cfe3d28142816303d4058845908c6119422f8bf117da2fd45f793b90e7e2f6c2698f070f4b377c3ed473f804a02bc153873f04a2042418c831317d24bf49de473f8162118c5f6845f17de0ddc2328bf508b22fc405780b701ea009c00c801f0ba62fdc1ee83bd0e7e1bb43d2832705fe4184357810d17b91e96058863f0ba6117c5f7846517ea118c5f680af054e03d4012828517ca0ac45f48ec703773dc45ed40b1815e02dc05482a7004e006400f8025018e02c41428be505520ac45f38be9279a2df437a85d30bc217a40dd8bf717da2f8471e928f06264ec40868bdb000e39dc5ee46f58c8e0b7c12640b1854e007c06380af004e006401282ff01621abc1288647049a193416f835b20e22f9a357c5e1259102c6013801f00320bfc19380af054e03d40128109095604342538bdb08422f745f780b10ba617a45f685610f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c26484cd17b60c4c0ac426da73a1b0c037423988f22fda119c5ad0b9d060e7fd906e82871c5c5be410580161324265815502c62fca054c2b725f62fb412683730ba6018c5fb80a9015702bc5f840a981ae11249d840a78572383a03bce05201d016e5be80ab016a02dc03b934100b501de0318e1280b72f7c5f38ef517be2df40538be3088a016c09f86a5015215fc8718077218e2fbc2268bed09c62fcc0b88fc110e901de22286a50afe132402d80ab00163fbc5ee8077064e1e641b38ddd061a0c5436293be81532df409f84450b2648ec7bf8bf302e23c142f485e717da4cec22684cd10e62fbc9b28502814f02ac05a80b71ca101de35280b5088a15fc87184c90a621b4c3cc405b858a1e545f1400b803e009c02d8bdb00162fb40548bdd0216043403b844508a211342248bf517de2fc429f84210836181433a86a11b6a431c5ef923b058a0aec5f18be7061e1e545be407780b62f6c03b80f5003e050c5fa8105057a08e423280c7014e2fc47fd8ed717be42e45f340a7857a050c5fa82390466041402d8bdb00ee03d40538bdf03720522053c14317ea09b45f1800b17da01dc00f800f13fe4eb45be8be7014e1d143a38e490d92060a053c00b17da09b45f193ad003e050c5fa89ff17ce003c5be8fdd0ba6016c5ed807700b2041415e823304721b5423280a917ba009c3ed83bb17de004c29f80a708350af615e810500b62f6c03b80f5058e0b045f48be5038a3b4215ed39d050904160a18bf5020a4e74119828585762f9a082c00b17da016c5ed84cd17e613240a18bf5057e002c5f6826d17c6041411c939f00ee09b46e48be2820b041404282c117c9041602d810517b509b6162814317ea02a45ee810d00b62f6c03b80f5003e08cc136823908ca031c0a481c517d21a9483282bd247909b60a18bf50466016c5ed807701ea09b45be800f17be06e411c8e6484db002c5f6805b17b613345f984c904da050c5fa823300ee03d41428e65057f06e40e28bdf056a2fa215ec18b06c50ad623286a520290a160058bed07be050c5fa80a917ba009c043800117de01ac22e853f08361b242bc84230eb6160c23a426d82862fd411980a917ba002c5f6805b17b6016403b801f17e23dcc22b8bdf018e06e40758b7d04da13242668bf30b2615e429f8bef010e1d3435f840717ed09b60a18bf501522f740058bed00b62f6c03b80f502923a7c04383d917de2fac29f8dae8467007c06480d7018e115c5f8414382862f8c11982c300b62f6c0e3800b17da134c0548bdd021a042c03b80f5004a3c1c37587470f4a05240428087001a2f945f783c3067a174c88582510c160c5433a4233803e08cc5f4800b17da03d402d8bdb1e0e399c0a18be3038e134c02c807702921c245f282bd0471050e0a18be700b62f6c0e3800b17da134c03b80f505761e940a4823981522f740138025010a021c5f2823917dd050e02d8bdb038e002c5f684d300ee03d49ce814316fa003c5ef8149004a02140438be517de09b4304934a84db02a45ee833d1de9050e9ce81428473117c3048285031610820a1c05b17b601dc0e38e5081b73de498f83c2815302a406d8be300b62f6c0df807705761e940a193cd030b39445be414380b62f6c0df808300162fb402c8077088a117c23284590db62fbc5fa8bf10e8e0ddc26993b9077502a65f380a9273a036c5f1814300162fb402d8bdb003e111422480c717e203ac7fd8b7d0f2a2f7a054d39d01b62f8c02d817b25c22f6c0df800b17da01dc07a8027018a0b1c1608be917ca0cac0548143030a114422684490a622fd45f78bf1084218f42c08e8b094e3a1a06dc01f01b608ce06480d7273a2fc43918be681b7020c02d8bdb037e01dc02c80db00162fb400f845108922fd45f882c523363b5c837414380b62f6c0df8083020b016403b80db81ea398205cc33d17c9002e005846117ea016c5ed8445038e11545f880d701ea01dc22d8bef010e3992005c05b17b601dc013801907920f2c26485d300162fc405c8b7d001e377c0758bdf00f606e41208def17c502e605c8be7004e0f2426483cb00b62f6c07a80db09c62fd40e381431bba4e742e9807725ee0afa06dc0b917ce4e7401383c917e604146ee86c517ee0fe403740b980162fc400f80af81e21c8a005c0270796174c1e4807701ae002c5fa84e317e6036c5be80b9020a0fd45f386e91bba02bc72486c517c63dbc03540b9804e0f240058bf509c62fcc0828ddd07ea1b1405c400b81ae009c1e585d30792129c264805b17b601dc07a81c708960524041800b17ba2f8c08580b081734e7403740af804a02e415b8ec50f3602bc5f841838f860014119410580b62f6c07a84c9028902e602d8bdb01ea009c05c82b705720ad45f18be917ca0f241e584c90ba6415c3738e5e8173016c5ed807701ea007c063879b279a03240768bf116fa2f7c0dc81411cca377400086c526f102be2238bef0bd23b1c37a40a98dde1c4c0f5823280b701dc07a8027020a041c0848bdd010602a405782bb058e0b041628be717d22f945f1939d0656016c0c180b917da3ae45fa879317de41842278e54817302a41628be305822f9472180a9058a2f8c02d810517ba0b1c5f482c117ca0cac0f582bb17ce4e7405780c5010601dc07a80270e221c4c73f86ed1cfa09b40c2844d0bfe) (ReplayFast.packedGroup 6 0x2f7c0788bf100da1324064800f16fa401c5f08f4721ae1f640598be924fe1a9434b8bf50b0e158a06dc0ab000e003407687e2815702ac06d8be28157002c0a98007001a03b4036800f0156004c39e8007001a03c45f8806d0992003c5be83df08924e7c1e040db8016054c006800f16fa38f45f08033000e003c5be800d0022174c0788bf101da01b42648ff9015705e42758bec80271afc003800d01e22fc403680c9001e2df47868bf309d62fb41ef806e801b01b40068bed09d62fcc0078b7d01560fd40098bf0815701b40068bed09ee2fd42758bf3001e2df45f3826d0eb2004c5f8844b0b0a08e2009cbe7000e03bc769400d97ce02ac5f182ab00da132406d86bf0e7a395c006939f046a004c1df400d81b61afc5f380ab17c60aac03684c9001e2df41f18bf3273e139c0068bf481b7003c5be8007019201bc1ef818281572f9c055800b0e2a054a055c06d029e02ac5f684f309f638b475240ab800e03240078b7d01561afc76c40ab8e7a01b40a78be70992003c5be80ab17ea114406d82a90da22f9206dc00f000e02f400685d3049d0036228873d000e03240078b7d00ae0f041e183df001a3fec194874c815701b42648007017a003c00584f109f23d8c7168ffb275a094422485d3078101b6005815902862f9c036871517c501b606d8bed273e050c5f382ab001e2df406d8bed001605640aa806d000e0324055414381b62fb4005815902aa01b400380c9001e2df40788bf107be03745f4831317c601bc35f8e57279d03769d9800681b7002c0ac815500da001c05f800f16fa050c06d8f2101ba03cc20293ca81bb002c0ac8007019202fc05d800f16fa03c48748be71b5a301c76582ad0b6a1a3406e8be28287002c0aa8007001e050c7fd81788287002c0aa8007001e06ec0a18be68377003c5be8bf307ea119c005815902aa01b400380c9017e0b2407981db00de1b243ad82390b0a2fd42bf86a50ead050e0768178800f001c5f68463000e2fb40328f18820b00d41f591b880ff06e45ef4007801601fc05a8143000e13240aa806d02b101fe0dd8be3273e003c5be807f05564e74055c0ab17ed036e0b18154800f050c03080db089a11445f7800717e9036e03f81bb17c60aac9ce939f01b5001e0828bf108ae003c5be8e69000e0f6439b93a50915001e03f81bb17c6003c5be8bf7058217545f28e5f0e32395c3a386bf077e001c3e1414380fe06ec5f1800f028504161db807f03762f8c155800f16fa4e7408283df089207ac5f282c1018e01845ed82850f7a0792142c1c517d20b1c0df81b917ba2f7c85380c683cb015c0f241eb83762f8c0f5828483cb1d340f24285801e2df41ef807f03762f8c155939d2789079635f806e837706ec1618be906d201fa0ddc1bb17e2018c74641bb80c601fc0078b7d17ee0fdc063828508c62fb40f2846508be09445fa8bef064e1d0c269873f0fb6000c3a386c903750a165fb8fe30ba6003c5be83f700fe4e7422f8bef1d9e3aea0dec2a9037901fe5f3807f17ed06ee1ef91b881af1c3436340af80ca031a03fc00f16fa01fc2e981bb17c6018c15f866317c20a145f680af01ad0a16007831916f906ee03f85d517da0aec90b407f80fe003c5be806517da0f943fc807f00ca018c03090ed207a01fc032800f16fa2fb41f287f081d338b412640d7884e2fc2055c3e50d5501fe0078b7d015e0aec5f880c701ae1114231845f08ca2fb45f78bf51d76021c3a28e7b1c9201fc6ce803317c2198c5f190111cbe3d545f4407f815e2fc40078b7d08be2fbc2318bed1d761d1c36487451c9211945fa844507ee035c03f8be30bce01ac0078b7d0016000c01a803317d62f8471e81ed1fda0c440dd407f801e13bc5be400f80be003c9d3807f17ce0aec055862d018d03767618be8801f0a145f68bf7001e2f7c06e8be30baa0d9406480e901d62f9c5f88367055611241ee832b19624c821b2c28517da2fdc06e8be30baa003c5ef805f080e0e0c5f380af05760d945f880c717de11241ee846506ee2fd41de87550f590e0e142805f0706031c22c810517e10e0e007838317bd101e5fb800f17be017c32780ab17ce195c2038bf0815702ac15d82e6850b2b449ab41bd85120b42055c07f17ce017c0de80d7015506f603f8be704b22f8412b8be303ce03a45fb805f050a4f3422281bd248e0acc5f88be915a20d947758bed17de0f741bb83bd0e8a392411b41bd97ee01fc5f38285279a111412b8be3001e2f7c02f80af15a211945f88bed17ea0f742ea81bd26410a1603f8284880f11640638383858e3bd21b3c2ab08920f742ea84790eb239ec3898f2286cb117c772432b801e2f7c00585870b124eec5fa410597da2f8c15580d7088a117c2328bef17ea4ee4082939f264104160de81c717be2f6c007810516fa3b3c3ed4329837a2f7a0f2c2c908be2fbc2328bf527720ddc04381e500ba035c222800b046207b40fa8be117ca0aa4144832b07061b6473e90170cae1c8473d8fe507760ef4301912d09a2133c269866717b60ca4394432b818a3ba4193c1c703924caa18cc463057d0c3e7f090cd17e50afe76280118cc62f840788bf1057e004487a42bf97ee03b45ef82bf0ca22f6a15fc0c901e22fc41fb866317c201bc35f86e101da2f7c60d8e5917ca2f741b5902103ea2fa416c82e8857b)) (q (ReplayFast.packedGroup 6 0x1dcc915832e87070e0c1c98952880f3d5c1e444058036009409a43c1817a07721dfc02500522c547ca83b0877b291451d839914790e4e1c98383072225121ddc0511e490e0e800839286e70134792435f9df61a9a0bfc2c306bd021e043817e86cf173486243658ada168422a8504865714541dc91b31c4d0ca609684c10ce6127c250922506150c9e2e58f410b5e458a18cc2ef245a48da187d26b0a424d8424d82d18162488a15fc13d1d09063e07f818e857b3d5c1e642b5895612a46d542b38d16090c7158cdf029e481c33986710a02140c93f8461078e031c94782b900e6061412d42918486481c66f82858c5e0d8a13fc6210c3a27ba13bc54f203214da002c0050bf617e42fa8b7084db00a411cc2c104f908d62dd803483d705ac3d841e5804a006411441d9808a01f20dfc49b093e4b7a0dec3a5098906ee17781290615065e17781831f450616027804502e9060e1a0836282a70bbc9114143868249fa0a0d27f1e750416152834322ae10fa06ec027003a04ca06dc063058a462a069c45d018d00260048c2318260a2460c40bb8a962d4a05ccb3d0aa62d5a05bcb59167e2d8205ac4c50a5502ce3358673063d02b61dc85dc815721fc1f58bc8815318c444880c680ff2a742f88aa280db018c036407782421a1c2ba8f970d4e411c319835e80df126c9b3406b8a5a130202dc2770c1900d620a860c805b027c05e80e51bfe09fa009c02b1b3648ca008c43b001f1104006c0e5013d002e3388669063900260048d23051a343a004c29105163422003c2bb0cb60b92002cb0115ed000e321864b08be1832000c00917c600345ed800f16fa000400380c90016000c5f382a9055a00145f28be917da2fdc0fa83e500de01dc35f8eb517b9000e0048be3000200345ed80070176003c5be800b002203745f4801317ca39145f08e3d03da094c2f3830d0005004e06e8be900122f8c0068bdb001e2df400380c9001607d403b8bdd1cee00b40198be104a60a4c76a4009801a2f6c0078b7d00122f7c00080b3000e032405e80bb00160aac92382b3055e2f9c5f88be917ca39ac724801317ba0cf48079007032e2f84069834b26fa161c14085d317ea0d8c3128f04802700345ed8001000e02ec9238bf1001e2df40648e591bba1b1479a806e8013000400380ed17ce0ab45f482a917ca0aac5f180b7016600345ed800f16fa00145f680090d7e453c26482bd09a62fcc15a8bf48013001c7fd800f16fa03b45f3800517da0f7c064806e800b00041568be905522f941558be3016e02cc00380c9017e003c5be800b0bd2368c1868315242613249df914f0d7d0006000800517c602d40068bdb000e03240078184800b001c00285eb17e100160028bed08962fd42f4830e800b00345ed8007001e11242288bf11ff6016c5fa400380da02a45f54001801a2f6c035807f00d6002436387270d7e1cf438d800d17b6071c5fa81bf17ba00040028be3006a000c5f3800b01560c3418a80ad17da02e45f080db00262f9206dc00701923f940de85ff0c9e3f9a05cc0071ff600345ed80bb001e2df4005806d17d60fac1b987f307762fcc26482b4815b001c0068bdb038e2fd40df8bdd061e076405840ab800e3fec03580090d8e1dec39386bf0e3600345ed81bf17ba00040028be3006a000c5f380c9017a003c5be8fdf17ca02ac5f086450ba62fdc32b83f70bfa187c16840ab83d23a82035c001000a2f8c01a800d17b6001c064800f16fa015c3724035801602140418be517ba004e0fa8076800b00040068bdb000e02f40098005037e071c5ee8bf500121afc72b86a506c6390c05c4009800e00345ed81b917be3fec0e38bf50192003c5be92f900de2fac9d683f517da3c4c5f9400580122f9c0068bdb000e032405f800f16fa015c3a68e7d1c82427435f8713000a132403782350772174c9884013801a2f6c00380c9001e2df40568e50801300345ed80070192003c5be80ed17be06e47284003801a2f6c00380ed17be06e40788bf1019202fc0078b7d00ae1d3472086bf000600d4037814917d60f7c2648f2117d900060068bdb000e03240078b7d17d20714035800d17b6003c5be800700022f9c0768bdf00262fa40648e3d17c200cc3d78069001242da000c0070192003c5be800d17b62fa40e2800100d73b045f14001802600345ed8be9038a003c5be8057000e0324000874d0d7e01ac5f580ab005a00cc5f081ed000e02f405d800f16fa002c12885d300564a9c1bc8bef17da1ac45fb40ab801a2f6c5f481c5001e2df402b800701920004720406b801e2df401a806a80032fa40068bdb0002002485b806b800e0324007806916f9004e0068bdb17d2071400380c90176003c5be800b00262f8c0558085010e00245f28bef03ea01ac5f5902b17c205047278eb280d702ac0048001001a2f6c0e280070192003c5be80db17ce03c45f883eb203e01aa06dc0ab001200345ed81c5000e036c7fd934481b700345ed8b8d001e2df435f8104815700345ed81c5001e2df406e8e6d17cd01b60f68fec80270034118831a801b060c0098e57000e00340788bf100da03240078b7d01561a3c06d8be302a60b64721814317ca0bdc704867527a213cc5f64183800e1f6400641538156050c036814f0682205a0a1c0db17c6004c72b8e4317ca1ddc003800d01da) (ReplayFast.packedGroup 6 0x16440e786d48d33193c8f3869914f2217429086d30c9e01bc86f469980fe2a3c289867d0d2a1ea43c386990d92234a34cc07f151e144c0e786988cbf197c42e4327864e025460b46d38c32296a34cd13b0b21177e251868f1faa15047b491531f7241142ef81a52112014c94743cf849a198c2d885cc83a329ac53c84950cfa01fc547851903a216343c187850ebe1e8c3b58df70d2a13541eb8a4883a329e433e807f151e447403f8a8f06d629e453587eb0c9e0f3c05f81d1182e2a92217c66714910f3e3278a7914d601fc54781d1079e2a920e8c67d0a32388c0e88e730f6e10bc97f43cf80fe149c1e746678bea182e3158a9c835f15245528679035d0f3e53c860b0c56292453c8a9d079e48320d7c07f035e1324232857e888b24548c48a9d0597389c52441af80fe2a3c8b8885d059629e45528445133e187c54b81af0cbe28820d7c07f151e2a9471187bb0f0e3f4c0d7444594f20b2c42e891500fe2a3c55282db1442111432fc34f06aa3e8c17b8a34888b19742338e7285972a8c524807f1c5e2a3a0c7c24703fd01fe42e8445154a19e41658549031e1b4c535807f0a12197c291879f14f2479c6cf84950366245434c913d069e288409f86d880ff1b4c5358445154a063c16585490fd61b6c53c891514420acc03f86668db71b4c535850f031e479c2228aa5059615246d04699888a2a9416585490d311b4e36986db14f11b4e51089150a4a111416587eb0ada126c15986d326c11b6e2228aa5059615240c78a4923ce14546d046d98636090c54e46d39b7212fa364c34b0d37186c4cf45618a4a3852222c4450696267c0c7861b154511165108689059615ac22282f706b60c7418f91430ac11116165856b150a234c2b78a79093219f40c78aa30a9228d40c085370eea29243d186c8872f16ac7d342cb90ba111452d82cb14f2148c2cd847b072e34dc5104397944246a40a78da512290b2e1658aa5031e1a04369879f1b3e2a8c30d899f072e0b2c34d8aa48dab0d2c46946d385962a94340818f15462924364c5152291197e0c78aa30a12452452444eb8a4a13aa222c18f0c322a8a1cbc34306aa28d2167c1d70b3d0b2e32f82cb0d9229e2165c65f0596119c2cf885d0cfa1324233818f15461424292816d02c629248f38a6b08da452424a8a5b0f421e7c3af87691bf20e341f583d3087613546eb8b968597197c284818f15461fa43f687eb14421a2435382c70d9229e433e885d0a4a29248f38a6b229212543d087a70f3e1d7c3a586b90ed247fc369865914b640941fd83ff09aa0b3c165923b038e0e5c720859f088a076c77c46d3831e2a8c52483b9153a186c86f86c7133d197e32f87eb0d632ffc778859a8cbf1ac435346519df23d0a0c7c65f031e19443f58bff182d197e42e85090ca218ac54e865f14b62924291852514f229ac88d91fe8ca3197c52d86d30a121944090917a8da72174524818f0b3a075c32885150a3629e453584eb9f32342c24d84eb097d1b461e68d848cbf197c0c787eb10ba45cc8d3465f831e469c8cf8509238e194632f865114b51b26291885c8cbf108c32f918c8d7f3c440d2465f91a62a940c78343146a0d5432f8a6b0d7e2a140c08e9714f2147c685849b26b6166c2ce84bf1bd636f235fd0d3027a40ec42e465f8cbe0d0c2118a49031e1afc54291ff14f244c47b2885d1ed245dc361c5230a09197e5528343146a0d5432f46bf94920e445528a3506aa1aae861865f8ebe48fa328c18f0902469c328865f205210fc21d804d01c20d0c04f465f890219741a682db122919460c7865f233d063e328848114b6063c5358a4907221aac2a486bf0d862a142b58567154a29e433c861d1c1a2a5c1dc8a9d0d8f4bb448a46c38ca2120452d8a49031e29ac1c886ab0a92430c3ae8d9f0d862e2c55246c38ca21fac2438c168d7f1944240918c835f0484469418f8d5619442408a5b0b2e164c23f818f035e464a358c689144106be46987eb06861d0451a81af150a06440c08cb306de32fa0d7cfcd1f8212748eb90550a8d063e0c786510902164c23f84870fd6305c92b85811f82127477081ae831f19442408a5b0ace15bc6858aa5031e495c8bd418f8ca2120452d8a850d56165c2c9847f0a921fac469818f0c42267c1a18741146a060465f8cb306da0e4a355c6511492120452d85490a2a146c53c885d14d6159c2b78e17150a2a944698621133e0d0c51a818106aa0e4a351c61f133d19463f5865d0ca23742333ce9b1b41197e292885c8ca30b7c48a4649812e102a305c515149102ae0558d7c8c0f12748e58f0a8c072ffc246859a8bfb020402b80cb181117ae22c93a28bcf1a2c28145d5882a06422c4c689253d041e08383008b0b39341524565882a4db4255813500a2012481f45638c1a0b0432545318a62145443e453190e2143c439450b93fe197227dc5991ce113be7ba8b3889d7166c8fc859c89a30c7c19082c301d1133e177929c899b053c71b818524d64b0223bc57509463e7a0e8ce8f0f7644dc24a850b0d02154c747935d09963f5c73987b90f3a07443b586eb09aa1d6c22484768997142c7ed4479806a19bc7d5447594f228d422bc3551d1d1146777860c8897127420a936d0989109e88b92ba805b16b401a8233207e07bc025829900591026341865f0bb50e4e71187b70e5a))) (q (q (ReplayFast.packedGroup 6 0xd2c1a186e509460d1c193884912021484816871b041612fc15f8021086e1c5c15281f504de4a4412d43279ed60d2c1a186e5068e1d3c38d881706860d1c1a586e51ed61d3c38d84a30eae12fc7e0874d064e0afc1da90f104861d523abc343068e0d2c3728f6b0e9e1a3c25184e70eaa018c11f8243208a15d439b8717018e49ac03891cb04c91d56372871b0d1e128c190867105f61cf49c3927321fe06f48e5804304c11d3e34784a30b0e0be471683cb0642139c3a6471d86860d2c1a3845b0e8a1c723a6cfc109461a3c369850301fa0c9a38ec84f0a421c748164745868e0d0c3a283a10e9a4a2438d474d8e8a0e8c1a3845b109d1d16251834b068e3f3426285210e9a19a427287448e9b0d0c1a584a3098a3f3429084e70e9e16ac82285750e991d3e1a58347222a4d0a3a6c3430ce216ac972873786421d3418f471785a60b64063445b89460d2c1a383430846116c39b928925b61c6c38b8fcd098a3d042e584e7057e45dc900909e8e371484816871b0dea030c83f471788b61cdc1d492db06860d1c1a584230e2e1d547e084e70e9e21223aad2db06860d1c1a582bf097a13fc90085ad26d2205a3a9d15f11311d3e34784a324e64aec9358c6f0b560c843a6c363047e13423a2d11526aa04ca27fc4a31faa3da427f4743842e174239fd27f03c11cf625190e1271e45ba39bc45b0c260d1c03384230e530d0c38a472789ce411238ac5ad0b9a3f14820445b8c3a0d1c22d87150a46216238ac45b0a121c5430c861d0c260d2c1a383431462019c54c8625148a187454d88cf1516299c0e7846b07220d5433c85911ce61e0c2a4872d0ebe3f54258817b0cca4af2273c4e71ed23f5222dc45b068e1874390814f10b11c861a38a1c8a2f269455d445b868e187430c8a990c26019c22d85730946159c2ba87211d0a1c5420c85170a06188c1e54517868e1c8c30e84f508460eac1a38d8f0a2e03ac8d58e791489145e21183ab1516299c28b8a448e47030c83e472188b615cc2b387150c3a108c251834b068e0d0c09e8f69031a4e3c0138ee310b21c8427a8a4502e6078473880e701551c862818ff50ce9116e251834b06863f542a08f690a0a14041c0845b1bc51c56211834b068e0d0c38a8fc10e3b3b8415f471ba262159c8ae471982f63e8238bc4a30aea43843438f8b1ed2141c822863522ed1c56290861d10b11c4e1aa81b28e1b042c0c947098cfa12642a58695243e135237ac11f025600aa379c1e102dd074e0db81d28de303bc77846ef8a1a44da376c681236d1b9e1ee90ac8dcb10449c44085810a4d8a305c66f0c1517ae07885ea82ff0c4c0bf42058bd20812003c0f1000d1b6e12b93288db305746f446d583e64cd2369c52126c11b2634592688d8f018c3ef46a389364d6a34dc0e519851a66177920a827337d409c466780be4bd232fc2fb2505182e25491948bbf19e4575458785f24732249c5f922d911d65728af30aa62bba222c60d08c643ea217c04f1c39074e06681d287ff0adc8054327826604dc0288fcc859301341bd8437075d074629f8dd4835f19ac87340ab815621fc1f183db07aa2f02055c0ab035e0fbc1f38bc6835f35b41fa8bbe815702ac6b741718cd219c415e407f866a3a8a03bc12d2059019e03380770d3210bc551406780fe2a3c0d78aa500ce154c53c854f150a288425180770d322a8c3f58541004629242fc8a970242177a033c0770d262a94033807f151e05c453c858d0cf21e046cf869d0cbe28820b8caa500ce01fc547858d02e22c643c0417189922a94033807f151e16343c287810f46367c510844508e901de03f8a8f02e229e428981d1154a154c03b41d182e229e433e807f151e144c03384910a92288434486a700fe2a3c0b88a790a2619f434a87ab0e6a1a64551834f03a2019c3f5837105920b2c60b41d180ce01fc547817114f2144c33e86950f521e1c52d9263149105c6033807f151e05c455281d1149214745108915064e296c93187850f46182a193c69915461fac318919d06ba031c165c4850cb90a463d084972169074603f8a8f02e22a9434c8aa30c562a7434386a70a92019c9838a4882e31a64551807f151e1a5c0d7817100ee153c54284a303a20d549bd8a3483a31a5c71c8171835e01fc547851914d621747cc8a2080ef019c03f8a8f1d32410a033c067152e01fc54781cf11a60d2c351406780fe2a3c0e788d30d322a8c090807f151e21740338a6b039e234c0938a4900ee29e434c8aa30d3618ac54e82cb0f4e1e7c3a587690cce05c4262838d0746364c52d417180fe2a3c249849d1c3e152c54240678d361a64551807714f20a443af807f151e37dc1c681a5153a0b2c3cf87690f4e1d2c25781d10aa62a942c384b30222125433e885d039629242938667077213641ff813f00ce05c203bc2910ebe1a64551869b00fe2a3c0e788d310ba1fac70b8a6b0d8e1b245248077150a430c1c68391064e296a364c07f151e073c469869902422a8a363c07f151e073c4698699154618ac09042918d3601fc547885d0d322a8c3d087b70596288454e862b154a24541b5829122311a6e03f8a8f039e234c42e85130a3248a453c460b8d322a8c821904d0c162a9234cc6990c9e437a34cc699153a1b1c34d4699a3ca01fc547869914d614648268a4908de186c4cf87a90f0e) (ReplayFast.packedGroup 6 0x15b4080849b0a16192c2f385e50c95021e6da86c08077342c351813302023d2424d85a30e4a342c351813301fa06b45d5402f8e261a5c193845b00420d2c1a38343050e04dc168856d03220db403084f700763104636808300ba00bc2d186df189a028414d82a305421a6c0db8c7118ae31446308c6b089a0ddc15481e9007e03640be9016805f01741a1834b0322310403082870782165c0ee8dd31eee0d8c63980c901da2e4481180010892318401781c1055a111c387843118e100ee1a1834b03220d1c09b8697109621540c08cc500760f047bb86b506c6408a01dc343068e0d2c42588550302064409b85a30dbe028414d82a30542039406382a71966331c65f8cbb196e036401d81e900ba21440e68113010d0db61a187130d2e0db439ec2c706c50db61a1802106960b440c8856d068e04dc3898697064e116c1b685a303ba038481186b586aa212a218c4230862418c63544478852111a1b6c34300420d2c0c88347026e36d436f80a105360a8c150869b01ca1efc06382c506da1ad463f8cc119763d4465c46b58106066407c8c8519ce33e46678cf119a601641ba803b0d690db66268c6506da318239bc44d19ea1c962f28dba888f111c387472386d232fa389c34705a21c2e2b7886085a3116c16846c1893636f425f45739eb61bc461c445b86960d1c402845b068e147c0108343050e2154428884b109a125c1aa81810726152442488170ae6109c861838d072a1d0c42c4573868e0d0c4258355109a072c71c85fb0bf217d442f885910b6469c35f44e78ebe40ba22dc51f00420d2c1a38343064e21443df88610d0e15bc353885510962134163834f0302116c24b84b1225e1d743b2872b0f520cc4713860110b618d442e445b871a0e44427923b0b3e3bb4221442783021d743b387650ee21cac39a86ff0f5214e4197833106e2068c300866105da033c8a48724864f0d2c1a3880485a30d2c137cbff03ba167212fcf930549071668d878d1a5505260e290d8806315d4343806906bd0086018868f0946139c12f814f0a060d0c1a58021029209bc74283b5068e116c1688fab0e2a188c19342d186860d1c1a580310292159c12f868f0946139c0a7850304de3a141688671076a0e0403487230ae6107421390df0e82197424284358c5e031a168c3b509460b42137c68f09464e3c7ab85e52141097e1a38817068e116c42781490ace0d2c1a38021026e0d0c018806909ce1c8c34784a30dca10d497685870d82097c385850304de0ec4935802b0882431c6f8426fa5da09ba385d2ed02a200ac137c215271609ba12fc031086a090c1a583430292159c1a3806909ce1c8c2b9871705463bcc12f443586960d0c37281490ace0d1c01884e70ae6008434784a30796140c7b48e8503be21d409b884d086a1b8636f8804886b3bcc21a8fc701551b167798751265e110a360c4a30b663eac9c7904889cf1b041a1834b09ce14240a485730a9200c4034868f08b6128c1a386e10e1649cc39b8717271e3a14362834324e60d2c372841524d61c6c04d821505491b1652b8a3b0bf21b12385c6e1004205242b3852f0d820d0c1a584e70ae600c4034868f08b6128c1a38737271e3a14483834324e60d2c1a386e5082a49ac10489150e36026c3088a990e8219741528f37009e01140b746e182920d0c1a584e7006201a422d84a3068e1b8438585b324be4e1c20a89068e170d0c018834b00d2052427385670dc21b0428485730a920d1c104890f12322454939861115321d045c5865d1f1a1eea370c24324e60c6c93f8dce8d830d0c1a584e7006201a434784a324e61b04338938f05f20bec74286e120561732370c6710b951b16514871314bd1b064fc87368aaf19c439b414980621a3c1a583431faa3da40a4938f063d1556308891489ff2a2c0e788ce886f120432e432794ae0afe30b8a5c8413183c033414980620d2c1a18fd51ed201a4347836305864e3c1904069894615d4870873d0a82117c7b48ff71f7100c61a18327050e0d0c1a3834b08b6008421b8a0f06c2139c2648a15144a230450987d306aa1b943a28a1b039e212450882bf02920454104816d0aaa01a49bf86e31bba1b3436281e10192025c018808f171101a61438b9300d21b04366878f17f20a6c1518c8d1c963222034c0690ffe032c27f4555850e1c1c38586b30dc21b3c360937f17261e3c3ff84ff97f20a84648420986960d1c4608a15022a320c1048f5326fd08261a38a11142a24040b78073041216fc1ca83b119c908261438a1d0412085c66642bf868e0d2c22d8a1306860afc20a8067120218443078a1d09fe288a0a4c67906860d2c2738509068e3114619816d171e24040a4854903660fdc7394149894613241a583431faa3e7c63381e1031a15542ab80c905b2442407a814918b60aa462a47458a46212227fc74305b610cc32e4437886e0d0c1a5874f06c2008422d834709fe28545128a0f06aa240428c92ed143e28442fa8d6889ff284c50d86e51eca159c27f4437868e1d143a68a1d0c223dac03387d10e8210da3abc567233d1d560e784908e9f128c2ba90e10d0e3da4280474d868e116c50947459446185c50e471d81620c8238dcf9322160c6a137c26f1146184445344378cba12146c740218e8a008438e43278aea1a1c1af426f8c2e183c45040219ed6)) (q (ReplayFast.packedGroup 6 0x284043867100820de41e385cb0009051e1a180fb029e00bc2848ffd21d6028207dc02f0a120d2c1a380fb026f1c2c13741018302215207dc03b068e0d2c010802f0a1203ec2a4826e81f70d54402803910a90366013801d02750246338866f02a2043a043c68f012100ee017850906960d1c1a1884b029e00ec0438017003e017c9824087805e14241a18347109603041a5803b029e1a3c050867305f643ac281856f0ada031c065803f010e05d2065c14f02e64c64021813a8183076c2d180eb263102867d19223058615cc1b1403b829e1a3c24d86a31a1640cc7a4907f023e00ec86785568077497c8258133007649aa02cd0a1210d00ee1bc86d2807306041c9402f868600bc291803b1eb600e402c8083829e1a3c03180650182140c1b186731fd1016601785230076166c2d18f5b0ada076c01c8059007e053c34781750106021c048c503011702cc16181ae810f053c020801d00f608fc042c2c7063501060a7834300ae061402090a104920c6c751825e8107076c0634059829e1a3c0ed85230d463d2483f86d306f2031c02bd26b026d00fe1a1927306960d1c01f8ea306c63e4c161922305f64e5c59c82a4807f053c1a5834725a2337c92f86c7272e2ce41ff82a4807300841a583470686286401c8a0f0302230201cc02f0a460d0c77d8021069606446608039053a1c8a01cc02f0a460d0c77d802106960644660803919760a543914039805e148c1a180210696064477d8cc10072300c1508722807300bc29183431df600841a5819119820ac41338cb7068e2404143808900720a9416d8059144500ee1a18021069600bc0c883470076015c01f40598c2e183c38f40578a46016402b8efb1e8633045128355141d01662918c0519663a8c0434057829e3cdc7fe850519c21154882403f80760d0c010834b005e06442918583099232fc01f814f18fe0da41b78cc11966076c79b8ffd1992141487581c72446015c0a382c3198e1bac1b1844f0e624eda01fc02f0a4600ec1a180210696064465f83691df6330201dc02f0a4600841a5834700762ffc2ce8ffd010a06dc7a1803f029e0584041808b1a9234d46a28bb3039202847348a19144a30841538058810700bc291803b007e053c0428021068e022c0418d48811700bc291803b007e053c7fe8bff01163cec91d847f068e284c30c8a2281170d1c06c403f836e0214017852300763ff45ff858300421324143850508aa015c045829505420a740e082a705a60b54048803f1c66110430140918202357a01fc17b18fa05f40d681e9012203ec6538bfb172a032c01f40918dc61bac73f873104d202446b341c18a46141422a8ffd018d06de042802f0a4600ec7fe8bff0b06008426483431e563bec2828dcb2352115402b8ff10c1a022c15c8f6d0cb6369489c408b9a9235140458c96810b00bc291803b1ffa2ffc1a180851e56141439e84550ca105f66988c8f0117070c0be4085805e148c01d859d0b060084264834b0116028414d8369010906b668a8c8b02fb14cc22790a301f504066978d13194607a49cd80fa810b359c6af8d29038614cc227855f0ef21ce4733808501f62eec6e98c9a811700bc291803b1ffa16745ff817b0b060084264828706d2359c0e1808b1936141407d80570dd6357c39880918a66113c2af408b984e053c72981612046022c5dd40838a66286202ec20b042a00aa02cc55b0bf9015e73483811bda18e47a5403f810614cc227921d16fe015c5ca403b807600bc291856f0b2e024401f805900ba0dbc610405d86863a8c0be4059805e148c01d85970ada15bc1a5834706860a8407281ad00be0104063805d272e05cc0a7805880bb009c0a68173020204dc02cc361111100fe041802109920d2c1a382871816028414d82a30d3633e466b8ccf19e207a401f8375035a01749cb86d901ea321402c8f1501f501760418173189a13dc07c820319ea1c1c02e86a8835b05dc0bc814d272d02462cb856d0ade152401d802f0a46160c04840cd9bea4e52048c34b068e02440b9817700be010c075813b004e0404063813706860d841a380cd120104de3478e4718dd02461a3808900420d0c0bd834b050e053c0a68361142a240450c8091026e067436f8e19272a100421681498882284a09bc061050e022c5d180eb018e033616988888123066c0db80cd03a63c2438180370d9a38642168090807700bc291802106960d1c1a1849b1a1613ac7a4811f0d3600ec030814f09f24cc437a842f20360a9476b80d985a6240201dc5231e9213ac2cb8d0b027a047c819849b099205dc719803b18fe32cc0dc81ad09ea36ec2e980d91972052466081371bdd06b63698361010f0dac660403b8a463d2468584eb2066165c0bb8e330d36047c24d803b18162fec04386d306c205f61b58c26810f132427a8dbb0ba6036460a81491e3604dc613403b8a463d247198d0b00be36bc2758597023e40cc24d85830992021c27a8dbb0ba603640be82b3007505f607d86e91cce392438281d319a64d3c78d8ce7026f0a9c1b140d99c5a02c41218300810f148c7a484eb0b2e40cc24d858309922eac369866d007603ec3758e670e8e1c140e98cf919ea1cdc1bb87db078617d4681403b86c2326c1b58c84805f0d2c1a3802108b600bc685909300760f0438986970d4604cc07e80870b36) (q (ReplayFast.packedGroup 6 0x20143e380c11192045624d902d02561b4c7cc852108c212fc1bc830f079503061a58347005e00844658015205e1d943d48e2711a24bb427f85f90c22410c033863511ad00561a3834b005e03048d580151156008446488cd11962314089c34b068e044c713804111a217e497688ce80830d2c1a390430082235a089c49706960d1c3d0875f218647041c68743119d01061a3834b1c4e23440e1862b11a90056060802f00420d1c1a58137099201040cc81cf039a0dac532890f0fca29fc3f081150226290c0a48e39002a1e847138695151a1984976832f09fe1cbc1ca9202802b125c396875f0ee60cbc8618f7b0a6e0bb41c7844f1e9e00520e1c3470383183c31a8066808300bc0108347026e01040c081c0808300bc01083470082070653f890d1482068c5418e270f521e1c2c8846708de2a1c16d865c83470d1c9768a810c22019c30b8623150d01060608347038201044848a3d0bf217d453392ed14d101060e0802f068e01044878a43029317e42fa8a8b25da2a32020c1c7092e0704017834b038609dc2a4855103460d0c1a58021029206440a78111068e05bc020868f195a337c35383691232095c65540418292053c1a1834b0042064463c84c9068e01041b18a4d054e0b0c2fa8def195101060a4814f022205bc02f8173018200bc020835d00ea031c60b863f08c6001444a866f26d1071e060802f00420d2c1a181c683830304017802106960d0c0e081c783be06442978cb2838742a48948fd2838300bc010834b0686064465a81a383c205241438347069600bc09b802101821a3c0a781c11b8a0d0c0c880bf05b201d407780e10346070c5278443087e0dec21081c70762014c13241c7842e0e9c2d6825b24be08ec01541c38cba186453641a381820d1c0e181a321860e3422183bd1476085c309823300cd068e3ae87670ee21bfc7bd81a3080210b421f8a3a8387044c24b802f068e04dc26482870386071c861912f084e0da41a98351173631ec7f98cbc838f0e341c8844314a9070e24b8347050e070c86191c1071a0e442218a57042e09920e1c4970eba1d7c21387710f060da41a983511ef616445cd8ff318f507064878909092e09dc48c81e101de038448284970382430c90287c5084d07061c683910886241a0dbc0e71e4d05f6044844080830d1c8f5864f0c56010448940a194de0d54050803882930d1c508834700422864017834b1182286c09b8181018228540be8a1d06960d1c46081cf0a3224049768a1f1c4e1e843d486f90ebe1dcc3c38f8121863dec9318089071a10040a4417d839e060428c849704ee289430880670c2e189451140c1868e044425780c106860d1c1a58021005e04440be81b7032240b40ef910f0382019c30888588383126c0de84c5073a49ac0e0809120950706935802b0b76412a0dbc111068600841a58347005e05f48168859035b1874427417da05a077c887849b098a34341d4817d095e03020bed26b20963e440a3c191012104de0888137205a0d0c1a3884a826f04dc1a18347069600840178a0f0d1e28bc4618a2d1456073c24b8147071a12c43b387650ebe1cd43d487831fa616447e1854914721a9c1a783710caa28dc513862b1c4e28ca0a3c3470686051c51887431205051e1a18347028e28dc5158021145a125c0178a2f026e289c8e085f90eca1ea47139043146618ac51c4147868e0d0c0a386171461051e1a38343141e0d1c1a187d50c1e18640338a290b5a497c2e7911704223e3c820413786860d1c01781110a123ebc5158519145d04062a78038818321248168a14814329942a78a6280830d2c1a385ef0bea24145258a45007f085c16d85d125123e0c32e803b8d361612017c34700760d0c1a58021005e283c01f8a2506aa01042a48a1900722302020c5090b3a072c02081111a16285428d8a1080830d5450c88c11c4a19e481886f6807f1a1c2b7835e80770d0c01f803b0c5649cc01f803b0082121c23f8434808300bc284803f0686166c2d18f5b24e6142a01dc041007600bc28483470696053c09b403b80820d1c1a5814f005e14241378549007600841aa885b0cfe1a743db872d0ee62014080885524564af2020c0a101820b1402040a18d1e00bc2848343018202842b780fb8e7a0c6a060c68f005e142428285030ade0d0c059c73d0165010601785090d1e00fc050856f01060d0c1b180c10082168a060c487015d02862cd8501094a3d2a041c4551c610106017850900760d1c7a180b31f6a4b4421582eb0a9215b405783b524de076c3068267065a1c2a01fc02f0a1203ec01f8f4909d61b4c1bc856d079603ec01f86d3005e14247a483791a16047c347907f0d46126c2c3802a807f03ec0a7868f005e142401f856f0d4e3d6c61c835d17fe3ff48d485051b964d44734860d040a06ba01fc34301f600bc2848083007e04440a7868f018205d405086730ce243ac281856d018e01041c083c7088a190a043c24d20420adc152403f868603ec0178509028e15bc041834b068e00fc04340cb8c1e184c52e408781960bec050403f868603ec0178509028e15bc041856d029e076c01f8175010e02840a7868f0ce6140c338817506960d0c04180210322031c020801d0702111403d871b047e310c62c8c351d6e314a043c0fb03b60d0c01785090ade020c2b6814f018e) (ReplayFast.packedGroup 6 0x10a63eb806500c6018418d81af0f7e10a43df8cef00c60184344832105d6142420184358f921f54030806306360d3c3fa806500be4b1c13082630fce42cc80385f51c4e34b46508d1d0f423adc98444298b1e1b4c3529182884f073c265440380c2018c0d78065240e3eec2b7927287ff143c6fb43c986a62f4c9858d80870f154c24842c18c1a0b0499f4353a14a1b9c5e6433b87462e82199d1bd22650cc692984bb085d0cb62d881ed0b9909ae199910a845729f41358a7e840b156420141f7a482436c4be40c9a1120ec201bc05f008a07b412a807b040a02f405f87fb006e178c0fb837924d60e3c1e4403783da011412a820500f602f43fd85e1006e03241a0822a861b0f5c82c422b808a01ec02f82ef0d1a0db41c086751b3603ac05f80df24fe18d40fb90511e9907de022808e82f735ec6c283d31b19032602f804503da095403d8205017a1fec2f0803705de0e3c346836d0b86023e2e59074806f0954482805f008a07b412a820500f602f43fd85e104560d4c0478225068600da047c3a1251900de0f6825501be370c022807b01d602f43fd822504560d4c0e1805f040a076434685e108620a1c1c381b702f600dc0478c2f194a1b2c67f408f850e023c1b7832c811f33743298d98806f01141158225050e076403d80c9017a370c0db80df03ee0c346438cf7181a03dc01b8331011e1b3c7338f0720be341477e8cea8663108c2148d7f19f507de0228225050e08ac0ec8dc3036e037c0fb830d87ba0cc419d8c9283ef07dc365836f184507de1b78c9882f707b412a80df1b86011403d80eb017a1fec112822b038607641c381b7084e05ec1ff81f702d61114627836f18c507de02f804503da095410281d900f602f43fd868d0bc2370c1a98431045608941c381b702e610d40fb8d031d5e0dac1868d6887ff011403d80eb1b8606dc0ec83ff18960dbc62f4445836a0f745c288aa884f07b412a804500f603ac05e87fb06a6081434685e1088a017c7578fed0cea07dc0868426888b011403d80eb044a017c935834b271e0364213443587ba0cc46a14427987a310c1ee8c3e870f017c02281ed04aa081403d850903b202f43fd868d0bc206dc2138353086208ac11284351d5e0e1a21ac50924d60bec0b992db06962ce2218c311029e0db42e144278a121a34075805f05de0e3c33a8d9b0b462b621ffc16b07f7351c1b78cfc8677350c66d8c1d02d60cea1e1c53b08ba4a821dec68f0a06421c339838e859b0b3445443939b3613121c7cfcf19d10e1e0fb817287031a341b843778dea130a1bac191021d0dc6177831e86db19d41afc4ab095200aa07cc03701f10d4e022822b0b564cb21a8c38724590cee3658c5c8663195c6cc432f8a1e14644b2432d992a1b2c60f432781fa0552187c0c503990c062d686390ac50bb625d8dcc85ab1ac435342d196724e542e740f380ea076c07942b987722e12158c23b04b50ab66d3822f06390aa62878884854f117c98942958956043a13bc33b271d09ae549855914e509a65a08b6884cf16e42dd86f484bf008c7c5405980b2372a125c51b0a322702102c07b017a092a0fbc05f00864dca08dc11b0369074e2518500833b105c2b48544822f00dc067828b01f303e40ce8116839b03c424741c98902197421f80e3038f10fc3fe843a8387422414e865c834f14346fc874907f5068e13a85bb259d0686344856b0d4d06669b3866f1f4d052617d8ede828b09d42dd81fe826f16b49b441158cfe153c34e411385b6085c7c1834b042e1d0c32e92890075030630b8a2281430aec89c404185360a8c2e78fc70c1900be24d8587003d008627387a0803f126c81685210da61bd41bc84be802f15247e94015808200bc0108347069600542648343050e005c0ef884b1092215442b87bf0d1e06040e7910d0df61bdc37e87610ee21cac39980c110a2126c050801f003201440218193097e32bc5cc884d0a120fac7e840a1832230da00fc0dd026649ac07a80fd01fe0c7c63c834f028a0dc419783310dc60aa433282ed1cfe14e4300826a802f00bc1a3834b0142005c00f805f00c237140b781770a4204ea050c347068602844818a0f144e0d0c0178347145e01040e78021145a005428e81131466389c98387a10a921d7c7cc902f1455044e1a1802f068e28bc28e8021145a4bb41218a3119be17e41a7811322ce28e2089c6170c5628da050c041005e00841a38015014228640c0811523562854089902e822b01041a38021014228640c0802f14360054816811f0a4204ac08a910d1422287c81b86fa822b126c25f834300420d2c0c98347120200bc50d82870ba61a2c69092ed060207dc80d8a11143a14743088cb90f1a32ea050c115008200bc0108347002a46ac0508a7f14c629040e7890d03462a0c71387a10f521be43af8787034e449c2c8926301120e34233844314a5028601783472356010401080150302044c8178a65014228f47e8910d08de1bec53687a30c56389c5344113868e1d743b387650e561bfc3d481a1221a0dac4878a43065e05248aa40c18a3240ba020c02f068e0d2c46680410a3a2312020c347069622ac1a58347118200841a58347119600bc46680c1118a044c464813700821ea43c3858d0a923e64402413786960d1c2fc85f5119e4bb446840c1868e0d2c462834b068e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a42f085e70622412474547bf8c5e18b45ff80c68f3b121c06345f78bf2146c4ae449982821264142879d050a18ac2fb47bd8902467c2858fa48f6f0ebc7a447af8cde13cc9634795885e1312142c243029e337c883862b050912660a0862b09321e742fbc2430d1a1eba24cc1410c5617dc3ca93810932142428787b70f8912660a0862b0f2a1f0c9c0824309321ef452085f915011ef6317862d0f7e090c311860b0f8e1ef432b47c78a82008c1b147b784861a343cc87b68bef090c34685f70f5e1e722fbc5f7048605043df8795069e1f0c3e281bf27021f1c52185f915151f1e0a0868d0c46019c3cc85530a263a3c3dd87871fa61f1c46285f9119d1f1e3088a45234a295c2c380128f8b28f42fc8a668f8729342fc8a9a8f3b21342fc88588027049c0094533893a14ca2fbc1410c561e74121868d0bee1ebe1778341063a49fc75192428bef1ebc2fc85f68f3b0504315879504861e742fc87af948629343d78a3e8f7f1a345d384630c5e031c3dec73100ea2e1a3cec795048617da3cac2430d1a1e643ca45f795362a2c3d78a74828300140fb879d028217dc2fc887b0bee17e4121815314951e7600281f70f3a05042fb85f910f51e760a082430d1a1e648b2879585de1e3c3ca44d581fe064a24cc4990d1a1e742ac867109a91ee62ac8b808f6f06fc7c384bf02561cbc96f8379258d1ebe24a85530a261a3426a867100160c841a7813f26b9135633c92c7076e135474a8b8a8f5b076c38947ab8ade0b523d2c12300551e8e28788808f3b156424c831d06420d3c09f84d68f330bec951429586922a520c3c187052914ce8e58f0082831e6429981408f370d7c18c4533868217ec52241418f3217ec0a085328f3307dc002868d04862a6445182ef0f1e054c190814b0f2b1cbc9638f5725bd05060fb80050d1a18d412186370c721e542fd814114891e56002868d03ee090c31c86370c6a050454c47938cbe4a7a3c7c21903750506177832102820c72396c4a50e591dee32984028ef314941944777955a28441a3861f134d159e28f8f4883a7159c0e9447588ea153c2ac8ae68eeb04b481d46038c064cdc57d47678c6e18e406347618ca60e4c38f875b82960dd23acc61f106d1d462968fc08e9f1c7c185474d9f5a086410687498ca613023a3c12d1f591d161a7800a8b1f06f401545758aea163a3a0c0bd03c104be05f81dc802704bc009473984c23cc412e473784c209740238f30837f19bc0df453d9c6a1584093852503ae131c2d1859d009a10e429e80608e6b17bc4a34431817e1bda02fc05f08610cc602f83308727017c1c9473380be43f21dec05f07790db602f836c86bf017c1af42d580be0b521c7c05f071d0dde02f837684cf017c133433380be0cca00fc05f003d00be02f802e885f017c217405d80be017238bc05f0e2d1bd602f86f480af017c02b44cd80be1332378c05f0de1142e02f850a8e63017c8ce445180be1142194c05f06510ad602f82b481a7017c06943bf80be0efa397c05f219d1cb602f92388567017c159472b80be4c52393c05f25150c6602f83188153017c054472580be363a391c05f1cd11c7e02f8fec8e37017c815471380be3be2009c05f00251c3e02f8c6e8e17017c947470780be3e42382c05f22651c0e02f93408dff017c98746fd80be466a37dc05f21dd1bde02f8c168dd7017c92846e980be4a9a34cc05f0d311b9e02f92ba899f017c26746e380be49da36cc05f24751b3e02f926a8d9b017c91242ff80be0bfa365c05f1f291b1e02f90d08d83017c76446b580be400a358c05f20151aa602f91048d2f017c3a0466580be3dda330c05f1efd195e02f8dce8cab017c6d540c780be031a015c05f0055194e02f8d9a87330e64437465186822912324c2f706b63e8a301c61f0c2e27222fec56b1f3d05f6200817c8bcb15ac98d888d0a8913e627c89c28bc71a2422645bb8c3e4d222cbc347230d163e34387270e9d16161a48a448b073d842a245738ad61134301866b22d115a617784068abf04447d6455180be12043128649182d13e630a8af889cf13e427385508ab7071c2ad809e8aa318942ab855081c312048cf85a30816038475f81c70ab700746ea45578c3e18444e34551938618543128af889cf13e41a384e70a77189429bc61100cd14ce30b8afb0c1e2be227cc4f90c2e187c4e48347149513e657d84e7266d13de8618e110a6913d6012921489d70d2452344e7868e2912016c4e70cd600b2273c4150b5a183419c8faa8993024c21f44c38672151a052c0a52072012c119427b806a16cc782402d80be0d142d6827b0059118620a8035267a151213dc035074e09ec19b836c88b715ac33786050a81115633a844f80be3bba226c05f0ad60b52224c1db0f65111e02f820d244a16e41b6444583c23cba21ac513092110a62b5859c88070e7425f433d867a0642175ceb102a9030e1ec8cf280cb3ec47dc40638ce61312030cfc90369017e031805f00c1018e981806080bf017c3e5821b068e1fdc30f87ce80bf018c02f82610f950186032806300c21f5c3e881af08520bac2c780c30a050bae03087bf00c60c6c1a784030fba145417592730fde441c22242eb8fba1454030806319de1a2419082eb086910a603080630fa20c6c1a787d7085249cc88385090fde11163f385f51c71) (ReplayFast.packedGroup 6 0xb7c0f047cf82021d0c1cf83a70d9e0e0419992450f46149c09087e90b921f3c0a5865505a21fdc29381790e82179c3fac78912091f3e36787e90fe61f3c08e86548f9f1fcc3d184ef25121fe40bb87cf0fe91fe63a0824d06360d0c1b147e98b9a1b2c33786690fd11fde71987f59b8619723f9c175036e05ca3f1c321063e0cb494c4743866604043d185270ba2172c33487e30e8647f43838799029608fc01b817702ea06c43f6c5e708851f8e1c081010b9619a4338866f0fc61c1c3f4c14b09a11f9e2a98fd28fc70e0419981011e8217443d1852702420114027817924de07823f0c5e70cb91e8e96d83a30676172c2d886f486670404199852100dd0cce0808381029e0ccc02c85cb073e0e9c3d187cd1e8a0ef23d1c6cf0f6a040202cc5af00b10cce08083810d1e1e8c1cf83a70d9e1f843e69223005608fc7d184a71e8a22541b18465252e16b419947e182021e8c1cf83a70d9e0e043dad29b0f5f0cb491147a3829e1a3c1c081010b963d0433786710b5e0c7c7a2889508ca4a5a2f3c48508fa031a27ec98312990e06080868d034a42242d580530702179c1c081010242069484484fd00be014c35f8fb11bea0c6440b405f80a616ac34685e700a616ac3468b15075a149c1bc9077006e1ed402f817489fb0e0408081a52112014c2d5868d02420e8c1cf852715b243e436792df048e0db42bd84fd03be221c4008d008f0302fc0f044fd820206948448053073e1a342d5838121f2091c01586cf0746149c01b925306da170c0ba43818202069484480530b560e0427e868d020216ac0d2908900a6053c3c092db093614843738d728f030a140808381034a42240298b15075a3ec4364917904920d8c7db8735802a08922f3d2db21f2091c2fb44fd89fa4b6c24d870a89fb1a341d68fb10a5e1b241e385e709f90e060d2908900a60e7c36785ab0d1a27e492f806d0f5e0c820a0ce0b24a504061c0810109ce17e40a086250f0117be3988295890e1972080c1010bde0e043f4889e820317bc14a81010e6a0e043bc87e7152914f61a2853c8bdf17e42f7838110f20e0439a8101052a17e42f78779148d13ae3d1888a852b13ac14a87f309d60a542fa838102021cd40a08a4510ee0d1c3c789c30fc21fb214ac38109d605040808735052a2a5444f83470f1e27f43f087e28fe70d243f347f193861fb63108ad28fcf17d452247e38c422c5a275c14102021cd41c085ef0bf213ac30e8a4710f22b541a3878f0fc310dc24081c90b0a0b7c209809f2221161624091c303910406080858509ce050431283810f0317d45b78a95068e18544fe46518c6618c4165c7310596031a2c2c1010bf2139a213ce0b24bd04063f087e30fc21e043f68651020217d43f085850d26109c080867b0bea1f84574855315861fc446d4427884e0e0480e44278fc2109c3f1c1010bea2bd2213c4270fc21e0608085f515f9109e21387e10fce463c08085f50fc216143f087e30aa60d044678fd30f02367c37647e3820217d43f08ae889af12542a984d6884f1f843f3918f020217d457e87e102021f9c33d84271366299c59383490aa61f8c4704427820217d43f08585084d135e26b8fd70fe63f623f8c3550fc5109e08085f50fc21fc41aa84268fe7044409f9082884f236c2138ae88fe304042fa87e115851fbe90781c68fdb04042fa87e110ed1f9e3f38651820217d43f086508fd7225c28c88808fcf04043f087e70fd317d443b47e7820217d43f08735148a132e7db92cb02a504063f0838102022b2c1a08a9482031f841c08b730cf22d8c1aa889f02021a4c54a834911c6073c7ec807723a104063f0838116e62d8c44f83550cf22cc49928a950692238c0e781011fb2132c5ad8549208e2d1a3f2c34f1f5116361b5858c8fc7073c7ec47e18bf217bc1c08a47068e187c4e247df80520074114426984d22d523eed0d308ba1f2239ac3810927124c39a849312891f3e0b98177008636da3e5c16f272613123e4c49d26d91f0e32986748f7f184447d46b5893a19d22fbc6530e15165e0b1832089532564289895a89330794256435986b2031a23ac01d0d690e0624c868d02821f2c17783810f8604b41a38fad03ca181c315862f0c461efc35793af00da127c0259163230d0e062cb87cf028218ac316857f09321f3c2cb87cb05de0504315862f0d1a18b42b487c30f7e1abc1a486230a4e17dc1a083810f923abc25484751b0635e41eb8931128622b44a0835502010e06123868d0fba0d8c1c047dd86920bbc0a58f69005612b406381bb0a8a01b4025915b08391efe177868d03060c7232bc5151045165e3e58597028218ac32b834905de188c1a386af26ea07248c3465785de1a3418e81430cad165e3e582ef0d1a05042cb87c3025a14947c38fad098e1ef42508f0f0e3d1e9609887a48b2f1f2c3e787bf0a560504311862f0c5a0bbc34687d3063e1eb48d385968fa7058c3e947db8fae1f6626084bf073a1bd23ebc49f0ca61bd41d284c68fab16dc33785b50dea130223ac7c908ea17e459d89748fa73e24063437388760dcc21f45f78bee1f4649f850f12791f0e24c87c28f9f12640a0862b0f9618bc0cb87c28f931f244a647cb893224142fc89108f9317e44bf47c7886e3d648d347c58bd214123e1c8270bf220723dfc7bf02811ede35187b68bcf)) (q (ReplayFast.packedGroup 6 0x149491e849d13f21fea1e7c019075200ec1834323865a43e2032c1b7090e11fc0328629018d019608081b70242002c243847f00ca12043e792db25a61f34329831300560c8c7c384ee864711fc36b848701fe0c8c8e4834c86470d641a643138b561c2a032c1b7090222342b6893b0c4223b201fcaff0c2a271201dd2db0b9619bc334879480170404090803b007e00ec005865d05be1c9408081b7024200ec03283130f9e4632005c1b7090e1c943498101036e048401d806506260c8c10e83cf09fa11fc94b864d047e002c6fa831b02aa098c0b281611111002e00585ca89fb11fc2438503029e13be03c9377018d0f3e23f8730864704040db81210076019418987cf1f064632189c4370b0a070e16f872480cb1a340d285ab04861afc1cf889121f100ee032803b0cba0a740e142a18fee12c20e1c1b7020200ec03280a7038613f44af928924ce3ec42e885cd1f060e3477f8ead08ca0d1c15083130e8a48fc3af9284854319a48a68816807706dc03281010242029c150803b043e1ca4425403ba51217447c1803a86270f3c3e842a1836e11fc34b8064838718bc31681c30f3a19720e1cba90201029e21b8481014e070c22f8ead053a3e0a0e1c481054210fa053c4810385019608080a709de00a400e92d7044a01941a092a880cb040405381b70242019419183130adb17d447c862112a913be0808121036e019419180a70cce19c433485b124ce1b2c277865d090e3cac18e44ef8202048403281b70646029c43743cf8bea14544b440a7820206dc090806506461ef421b8585039214ac15d8f830c4e10541e78dc30ada029c18484ee8adb16043e940a78636029c0b74323834a42240298323004e0df420fc3191c6d0c8e0d2908900a616ac34690f90cce1b3c123843703920db4311862d1d02107a032c101024206dc032814f02a21f1c191802911290c8e08081b7024201940a781510ada1f1c191865d10df199c2d68f3c8f8f1ef475587c6864704040db812100ca12044378b150646225600e85af25ae133c1124323820204840db80650ada1204333886f0ce22c549338487029e0544191486f890e04042b68151029e172c33885b124ce0c8e79583228adb1a3c2d588910d921294188867480cb040409081b7112a21bc77f80651f0615b444287428adb3e0c34792ab0fc501962818ead0b0a15b403245038d1e120423f8fb10a06164c7dc83cb1b763e6a44ad0890c5e224425291791c6e0bbc93a4891a112223432e8e810c46069402985ab0c5a199c3738c9d03912236317862d0f3922162d6925e910317340dd87f490ff189c831487d82a21342439c5b1049a002a437c6cb0b95217652886211329212e48388238c2624523fbc497092a29c23fac6cb02961c1a1c0c14b064200dc12ad25302e906de0808255036e0e043e7c7cd05de086c6df85cd061616bc3d292dc8a073ec402c85030b960de433347b58d1e4b8a39bc9f70c422c4a379c3790b95135e17786fa87030e0412a81b70202135c51d86f326d218844c746f38b5a1b8630980668ccf172c79685cc89af04042fa8a590c42184c4ce813700cd10be25b8674836f0e043fd8101036e4b6c1c0842f025a0d047d686550426499c0a580fa885f0e0492a41b787021fec12a81010702048437084d70296053c0db86690b5e1c1c0b8842f044606ea217cfb10e6e174421786670de51cde96e80470de506de26b81010702095437081210b9a06dc10f83412552379a0dbc14f0202172c92285cd25623ec406686f3036e370c78f88888de705e40f080ef0fe9135e080838104aa1b84958812109fa19e436585cb0b9a2c546fa80530fe62ce41d6924b06f21bcc18d87f7069e05dc0f080ef0f1224fc4a184d712791bce12680370e8205da370c1210a4e053c3da86cb05f20bec17b82ef0b9a0b443708cdf24fe3c9c37946e1849a00dc3a0816e86ef4b6c2e5866f0b620dda365c6710f9d0c4e49d861312910c1e2e885cd07521c1a12ac3810d96040441187cd258a1fe401383cd0242095418381df23be212c99380fd0626086c39b8ef30dc11cde9bb85e723ed0c4e08087cd258a1fe401383cd0ba21cdc3fe823f0626179c8fb82571111212e080882304aa0e04425821b106d212e0808255104617442e6873725a208fc0c18255070220de42d85f51099208e12a83810ff51ffe383871f0b951ff619d80fd1f591fee40e85f510511f3e33487e28d970c1c12a838102021b2c3e692c50f9e05443fcc02b0e0e1fa61cf85ca8f9f4b143e68059077a3bfc2e546cb82021b2c0a8833b102e1d0e32a85af099d1b2e34780590b960e7c1d386cf0fc50cee2e8839f0d950c1e12a838102020484297852d25b60e8c24d833b0d1e17442e5804f060e1c1c0a884d10d1e015c19083338bce094c32e426b82ea05cc03a81e084ab09ac1998dc30cba04043a183a7073e1f3c3e6802b029609ac1998255063601d410b8381086611f41ac9293252d0cce08081210e860e9c3d1839f0f9e0ccc29387cd0056052c0bb87f90fd219723fcc7cf26ee179a135c1010e860e9c1cf87cf0f9a00ac0a586cf0df60ccc3d18527070204842e6866925a21e643fc807504ae09ac0f0817284d73e0c3d181110cba0d3c56c8527087209ac1528c110ff617d44c747fb93ee28244f08fd713d11fe613281770fd3) (ReplayFast.packedGroup 6 0x4142331c2651eda198a2f8c54723ae3f1c33182571822210c2fa85f11391198e3c486628a8315ac1af8f7d0a81198e847887a86230c8c18888368ca302fc172431189e6002c18885ef064617da2f7c6330c6217bc06345c38576098a188c101001613cc191803f0a4e0c442fb438185b201d413243118d121cd410e83110e0e052c3cc92d10cc600dc32e86f102ed0c4639a821d0c621f3434485cb07021fe4188871e87030bec1c04311862218c437b873125850c4633180370622197473881768ad313f42e54323801613cc0808689048600fc27e832289e710c40db800b0c6a13cc0058651020200fc84482ef13f20ad434492190d1218fc2b4907705de27e415a8223042619042d585cb1f62170c36c843f0cca47d418f44f3886213cc0db46bf8c76106a349d253026913ce080865105de002c2d58431007e1a242e5852709fa4224036838109e50426084831e8197032c0334651886247aa27ec5ab20ee0de487c4431886213f400581010c561a24109926704460bbc3ff802703561fea27ec4310202002c31588810ff510c6005862b24a9078e2188e0f1ce2197201fc65109fa040401f81e30d5617da328c1010ca213f6080803f03c640743fd41e3893616ac27e403f82021afc01f869303c6199e10d85f683c71a4c01f81010d7e199c00585f709ae1f3c2e687fd0ba20e9c1cf86dd0cde015c297856f03c51a4e08086bf0ca3199c00586310c66194406387cf1556085c8c6403f82021afc2d5824324be00fa197c693065d0c96344832526991afe35f814f0e7e1fea35fc79500161cfc0db81010d121d143f181010b92133c17c86be8e8b18c42e5866f0ce216bc2d8805907961d123cac00b0e7e04042e885cd0f2a054438380511f5a49523cac5cd0b6219c433785d11dfe421c3a2cfb90ade4a6c297473f801604042d5862b24be47ac3a1908883c7078c7dc4325858a0c9239ac6310c661ca655580c68d87053c36146dd873e0cec253c4a70f691afe029873489fb161c02fc0650b9500fe36484a9210a03240238260801700fc02f800b02021aac27e85f68d57086c7d68dbf0f9e12f40cc46a98ca612fa34bc4a1095115862b08a88807f040402f803f0d2e17c42fd887909ae291a34bc1010016017c01f86970bea292c26b887a8d2f2a7c26b88a4807f017c080868d048641dc2d5803f0de64b7a01fc10100be12c4333803f0d2e17ec84746978202017c333800b096200fc45285f510f51a4e307861b1409199e34785ad1f063d0444293690f9a12a438d871f06fa0bdc160403f80be040401f821b001612c42fbc5f70be247a201fc05f020200fc3e78fad023a0cea01fc05f02021734258814f25a2016428485230cce174434786711e9a0d3c1c6803f0d2617c42fd8b0315be1aac57846938016040402f84b10bed00fe005810100be12c42e68671244608fc7b580c700ea099438b85f70be217ec01f46678ba201cc028826502de3a8c35483450f0117de52585f5153d12c62d582430d92497c84484a98f9a0874015405f801606dc005805f095212c408085ab0d1a0dc696d83708adb194c27744b18202126c28f86a3036e12fc2d583a10e1512a600584a9036d05a60b4859a895304042b6936b095217ec30d88ec895304042d585cb071a1a342b685cd04260bbc111836d001625cc4a5898912c6125c25484b10eba367c267896d06821ee449c456d801647aa279d1f1103912a62fd851b12c5017e005805f036d12962d785b10f4910e633486710cde0c9c268441f91fa18544c2432f96f2185450341b7836e43744a541b78bf617d44c041af865e12a20d5c7990ca9019696d81aa80bf040402f800b26d647aa02fc1b705de017c0d791df0a5a019408085ab0d1a42240ec821304460db44fc857b06463abc38f82ed021a0d240ef88871992340463a8bd51b160fdc36e43cf9c6e0dc687c82470356172a0dbc1af020216ac34681b71c6e0dc487c41af820206bc2d584cf211106be0db81010b561a340d7907706e3091c90841af836e38dc7ba81010b561a34191805325561c2c03684f3035d0c8e0d28100836f422408041ab8b560ea42fb405f820216ac34690890b96014c02f80bf1e4e06dc11282ef1d5e06aa0dbc68d065a118c83b405f820242242d585cb00a61a340db837100be0d241128e3706450dc60298371004e129420f437180a60eb4373857d1f3106de08090890b56172c029868d07460e7c36781b721f2149c1238381005506de08090890b56172c029839f036e129c38541b7820216ac2e5908900a60e7c367814f0d1a00ac196832080cb04042d5800b00ca172c71985ab0b9a08842e5928908b21a34244848f08720e8c1cf80ef0d9e00ac1b68db3036e14bc43a838f0e16494c203810d110e0d2c36f92b7101106de05e868d06860d8c7d192530a4e49c2032c101001616ac34684890b9610cc844839f00ca133c87c824908b23ccc1a08df2835719541a4814b023a0d041b8873f02dd019624485ab0b9610cc75481ab2359002e0808065022604040db800b00ca0f3c18992db2512194c3fd84ef8dea3e1a189c3cf25120c4a032c00b020204840db80650cba13bc16f850308ca42ba281c65d05be465c06344fd879e1f34189c65325b60c4a277c1b7020201948cb865d00164b6c1e786cf05c2383c2cf85a30a3e))) (q (q (ReplayFast.packedGroup 6 0x2f141fa8d769193002446448e188760ed41e448df8c22183c4be48258a3a2092140c28103fd233e46788df07d20fac5eb48df979e0fc46c648db8b62173a2ccc5990791235e5db83d31771234e313841a905b20b430b882691a30f243bb48cf9af635d41fb8bc2919b014434948cb80a20ec2464c7bf11ed0e2e804838a918735ec5eb8e7907d6301c6c648c1804e007409a4207896a2c1a06bc0d7040d22b638d837b04260ec21e7cbad07a62eba1e4c3cf079102ee84b9078816f02ec05b48ab8ce20e2a3bec77d0eb902de5a28b6d0ab202da05dcb3f017602da0e9c68f0a46053c0e948a98e0e1b3c82548a7a6a610846ea812f234d22964528b9e8aa312042a8859e914b0e8c686916300960e4c9c1809f017e03942108e009143467c73a935288173e94776840a9133225c2b5858308be10742f280270319225e1ad81a0889318fc32086d90892031a205c4810816467a44ac8e503022d72448cac315924494565486585ee1b94367470b9fd61cbc38547e38cfa219226bc4d70fc6225444886fb1255225626b8ab7112a187c4d74895868e224626b8a20911f06c404f84830b4522065cf8fa7023e04ac38344d78fc6220426b83470c2a1bec47444d791020d1c26b4881911e18543078a231102262a447c6111439018e031830a911b14642c8455b8a463e942408757233e076c2ad840a9103044c48047ab8a461eaa2f8c5ab0be121ee30989b490f321e428d851514c121e651f850f147921ce595851515c521be30a89a08e333f4c38c910c8a831504530851314c921a69c187d726cd21962d4832a90874b6c2b646fb8df6086c33885cc90731e5432a833a906f18543098838906b25ec30b8984901316ac81a47ff87421b8a3fec481039210dc8cb82df08be031a0a0c14102691fee27c8459025e4bca3fbcb6f07722be23f4c3b920490ade15b825084e7194c139906c8fc74b94434861510651f4e3e98fa68fbb2b144dc47d3894a2e7a3e8c3b90e111f3e1a088348f8f118c7fb40598b5601623d5c6870f5515462b585508e13144c38447c38a2637f213bc66d04ed0df6240844285db0df417647bd8066432a3cac5af0fd11d4e24f92328e571a3c395432b8bea0caa34cc66f0d310efe00d83be8e8b0bbc94d473f8ea6184439ad16b1019092e4df824b0a3a2772390c6791582185c55d46f19aba2ef41ec8d548dbb1f2420e813d0fb9198e1a3866285a70b4c12e42778ce609dc98d46678d0a199a331d2bf09ae034431586628d5b19cc250849f0d9a0c2a355c5170c3e21b2333c72f0f8516d62da92088cc71a3412182ef063a0d0439e46458ce648cc17987a5037a1b8a2fbc49f0f4915e611e85788be31a141b6429f893e1952051c29f014515e613981fe85530aa444745418a32143c53944f99f0a3d0a134cb3b04d1093e1278262817302e42a78b4289e7099413182c50c89135e26b89ab0c2226ba26bc6150c3e2ada0dbc185045903fe4f189df0c2a2cca01fc1b701fe00fc00584d70436173433886fb10c9135e26b803f836e0d1c2fa803f00162af430a89ac836f06dc2fa803f0016287a26bc00b123910c621889bd0c26271a218c6150c422b5a217c55709f109de2b582770d4d0f3e356908b177e0fa45e343778a42126c20183238dea40b2035c65300d500fe01f837701fe002c191821b123900fe1bb803f01fe002c2fd8323043624b21bbc1b7007e002c2fd8a2286e30dc4582861513910dc6307861b138d0c8e84480fe807f03fc005803f25da4dac48043119a7a23fa01fc0ff0016422401f821b12561854474403f807e18b431781018596463207fc10101fe002c39041e38bf228420dbc00b1421040600587770bf226ac30a8ab681ff002c2fc8776807f002c480403b83da0932005c10101fe06dc355803b0bee03fc080803f00161a240f1403b820203fc0db86ab0076002c3158836836f002c0808689007e03fc21881b703c716ac1b8405f8c2a237a01dc101007603fc01f800b03c64b6c10e820f0ca61a2425486cf0dea13bc02f41e38076040407f803f2112135c00585f70d124b4c39a85ef25b61f3436787ff0ca61bd402fc14b0cea0c7c08785c906b63efc5448190807703fc08083110076017c17782130446194c4fc81b680bf00ec07f8101036e16ac0f1928900bd078e08080ff007606dc2d58311007e002c34483ce80770c4407f800b0d12040431592db007606ac0cac21324cd00ee00580ff00c2040496d86330c560c44344803b251208841a586530dea1b3c3ff867502961724439810f1f7e0d6c0c840618c661494054403b8202002c34480ff06223dd495583230c621e8c96d8633007e13cc1ad819503c600ec1bb83a90b920cc41a681b500c23a7432e403b82024aac7ba80ff00161a2401d85c9085d13ce34485790d4d0c8e35a85c900750c4607f81010ba20ea484487f50b9903fe005810109e603fc31a86250cce3e0a07fc4f3007e002c344810106460c44177821b09ae0c2c1a484051b7e014409a80fd063e0d7439a80ff0a821a24177821b0616135c1a48dbf00a204d407e831f06ba0d1c3e7852b0db20b542d18ebf081503fe27981010622086c177834909ae002c01f8b250a521a241858dbf00a204d407e8735064203fc1a3840506820a0c2e6866f06461f3c0b885f10cc63bcc03c87b1017e) (ReplayFast.packedGroup 6 0xea43ff41eb9f0607ac038834706820eac120830b1306232a0f5c071009a0d1c120830b038a170a031c4d700c601c41a08985000a0904185838503d509061a383410ce20bcc49880bd129907ae1b081110a2e35546ae83d30de20f540f58d6880c7018c096813100e20d1c4b480790b8501c603884d6838b04b425e8de11155066e35684c480e301341a08361068e16cc1ee8777038a01c41068219060622fc0cd8dd70d56238c13683b107a6120c3b3423d87de0f545db407187ba0d0402685b3068e0d2411e830b0ce619b417982f505820f14178840f082a1c34038807309f236bc12081db09a90906943859e80e310543bb836110c601c41208ea5051a36bc02388a307bd0a363bb836112963552120c86306c20904164804704b60aec6e089488483218c2ff85d306c213e468c86b704820a32038c38d09f201c43b3424184fa0f04443423d87ba07141a0804d0b660d1c1a483c504da232c120811d025200ac31c823d135e096c35b86d908850906162860304821e364d782648c070b144d687ee878b0f741e2428d851a1e3469243dd84363e0a0e2c04d0ef20d041b0834706921ddc1ee8d0b0d5a1314301820d06061aac45f871b1bae0b24999840f082a10cc14590050d5e228c0e2428b878225120e2c5ff0ba60f7c14581c4917f16cc31c90050c19180e1ee86ad098a01341a087790b660d841a38349061619b417982f50c8a0b0481c86e9008e099431c8dc11ece218c4a443dd809a1de41a38349060a0c2409886030c7208f447181310ef21fbc25d83dc8fdf26bc162825a8c07194c1eec6af0e7101361a3804d0436034445f804d0606086410d834706920d041ee87ef0c063c94435c3b10cd209b2301c6030d560e141b083d3001a25a486447ef86820d1c026820d117e0f7410c821b06120d24355865309820d84002886b0a42235c20a8f9f25721fba46bc57b11ae35aa1eec3030432086c106834106c20d1c0cd85b3047210542bd83dd15b2149c35588d71acd0f762bd8dd70682086c3bb8219041a0c241b08347072610cc35588d71ac6356c1ee8d6a91af02dc30b861b04d2235a45fc8bf00990e161c2900891b30ebc99986e90b72260245fc3470436238a026c04d09ad03b6221844101d61c8a026c349068e2694076830b05e222fc1a0866d0ce619c416084150e1a3e0c02648bf8d6e011c03890c8809b1aac1b084f9009a221c3a08dc104c9221e5fe88d90f63185c30f88be89f3103c02a809309ab031c15d8264888b1adc3d88079058a10fc05f920f073a12ec09e8f3e858b1adc3d8844281db135c1628f8301da04444d2834106c20d1c1a48777000a145c26a811d0252113c22285c289ab14bc43a8d68858b03b4096813102461ce46cb8643089e0b1400140ed934a0d041a383492112135427c84d715b2149c84487770222145c2d9888701da111635b8075219209b446540ed8a4e111479780ed04c9221e1b08565110d13e61a08361068e0d24096852d23be1aac44387c9082a034226ac34121121ddc1828111134a0d841a38349134e145c26b868b21120eec3bb85b30cea128c26a84f9128604a40cd8639047a26bc12d86b700ea110c3918440935f46c417280f10885250e0ef88750d2601244a144f98b661a2c84483bb0a5e13a40b584f907cf17ac13243dba2ea0f9c6a883db1a9d0f9e1ea83e71aad05660ac816e935b0aec12d49a5934a135a4d3c305206a04c4091872e934b3e0c1e2c34711c50e161da8f45070a0f142b1499f9eae376c909428b84b20a2a146cd251a220a34612494d8ca2499412e48ab8f62168a1f4c67311550f4e1e9894d1a9e0fa46ab43d39aba0f4c6b24985843608ca4c1c5b904db09b447c49818ac603144984969817a02fc32549638b7249e2328c2bb05c9170e32882c50b8519463258651049d257e2458e7100ea05e21fbcb2d15b905de03a81db02ed0f865e883f717b22f2a003c00704c50c362fa85f9156905ee0bd83e112be35dc1ed8d7082f70c340bd47f192d2187430f89ca8b7716ec3f8430d861a35d41ee8d6e92bf0f9c1ea8d80888b149c2224721a11a1a521efcbbd1aca0f7c6ae45178a2e257c4b185f9072a12d43b287a90e421a524b4c9df0c422c224b1c51b12bf2acc1aa8aa8856f099415b8260847308e4306495b80ea49b2145cd2b1a720a2c614469f889e188c34f43d387a635524a6c3dd07ae3542435c86b0c2e219a4a5c5fb10d516762c0859c92932ff440348a38bf617e445149479ac22eec1ef8d58928b16042cf49399dc21f22178c2f10dc609b449c4943a04e201a4a0c6e924f124fe013892a87b32eec1ec8d58910f15ec4438d669083186c30b8840927319c447c86e2926309f4001492b88324e1a47cc4130c19238e471861b0c32185c4e948e391c628043108b1a91c7187430f89d691af283430b8a02919f186c30f88a289c3138419047b78ace048c5d58eaf20cd0de628f856706f21eda396d2db0ca90fe6272867487e71974242847d0e250fb647188cf07f20fb41f98bc0817739e484b909b017513e627c88d707b20fac6ab44f99aa22ed41ef8d4e833f116427c419b8b661cb208cc2130b561cb2000cb8502320f640cf800111f2066c61d472d9a0e1cb40154903a0c6158a47dc3eb07be34ea47ccc4707b23122471c8cf11c60fbc1f38bd291c7)) (q (ReplayFast.packedGroup 6 0x5f45b8861b13f905f630b861f140d0226471842301a217fc3d087a90df21d7c3b9878701120adc1458b3516ba225447290c31f023dec1c6817c8517186c4ef89ef117a125c861902f0302073c7e98539007a16442a681b988de0e6a044c7a90f0e1e843b9875f0df206e43d886170c3e0a2c18689e513e616447c08f7b2186119c0448401071a10f21ccc28d0d12002c03483850eca1ea482686950cfa27a430d8b4e870b238c068828d07320f1430d8b35070a2d2a1e2c28d13be0e144f343998c2e187c4f289ed070b12cc181855e85af0b5c18243618f1e0bbc0a9819104760e3c227866f023a3b7a186c7b10c2e187c0c089f2860b06842b5835d1efa160a181c415041a08e43c782ef088e0d7c0a592d11f3e0bce99c827a85af1a24177856b08b6160c1b690e5041a4b3a13bc27708521134185866b03524c6a164c2c90c2e187c4dd42c9936e186c56742b796ce186c4fa428d851a0ada160c56b08b617f423091b4856f26ac30d8ab8851b185c30f89b085171ec40e781b884ff3b849b74251963a188450141eb8fe2187c30e90c3139d05663f890c301eb09fc58740c3889e1ad2057cb9d19da0fac061408d897a04f2026c025270d011e1f683c909d214aa01cc0390df6135c0268039008e01d439240838902110c9c881c6808f013401c808d0516020c348834106920d1c02386ab0eee0d8480480f5075607ac05781590b0902be18283ba81070a2c1a08349068e013401c8047011a1aac1b08523047a020c03a872509ad020e1d5877701ea0fb42798083090e0b5c057423d8a46156c24085a301ef076c392408d89ae0d041a3804d008e03dc16486ab0eee023401c83610c460bc40ac82190606033c1e984850e49056618586730cda19c417982f504da0b04015840f00e61cc412d862904a103de01c86fb09ae011c1a08777051600e407b816b1bc20d1c0268309047a04a4182836105e2033c0ac888907ee187c12541598cb60f6a07bc309051603dc3e682b681ef0a2c1a08347009a011c184823d007204a408e830506c21ddc26b82f1019e03dc0ac8526847b135c7c186aa811b0d1c04682c9230e02340268039047a0aac185828b00ea0d041a382c9008e1ddc35583ab06c20a3411e803902ca011c2938341068e013414582f106c2023416487770d560eac339866d0a0e1f041e9423d868e0d041b0804d008e023416483ab0eee08f4355918705e203d2046c047007201341a08361068e0c2409492d707561ddc046816b00ea08f43559187051b0bc41ed8627091502360468347008e01341a0836107561ddc355828d01ee461c178c3b51e8a00a44b1428d86820d1c02386ab0eee0eac01c8129023a0c141b08527230e056622784e901eb0a34378408d809a0d1c31192bf230d011e01c812d05e205641a08349008e191418583470d6e0b243bb8753084612bc1b086ad0d9a130407a816d0d560c3404642f1807204b4023804d02b219141858dc30cba18bc2f34159809a00e409682c9008e1d4c81683470692056434886ad0c8a0c2c33a820d0b7a1814279819b85ae0b7c2f381c682b300e40968047009a1ab4322862d0d5e1cc41314047809a00e409682c9205a0d1c1a4834103363c3c99986ad0ef213048c386230d221d3c338894105820bc4023815885e31e0480a818d21a6418a0cdc12d03350aae6e1895a811b31a4614808d19d500e601c82c9068e0aac43342c984361734338830a851b0a345da83e51a9d0a361f883d7176d01e6438839910ed00e61a4828d009a0a2c1848051059204f403c81c5009a0a2c184828d00a20b2403c8305068e0d241a084bd0eee01441b086ab05e200a478784810b46223c8cf938d021e10fc4a383c1025e1ac42a4880724de182411a80391706303c1fa8d2680731f3c4238039107d0bc609180510dd20bc43488eaf00550bc677b87b70cd249e426b42c98f9a4b3203cc28d069201e409ec8c1119501e61468051060a0a2c02683490682048c25e84bb059201e405f813d1dee36e4937869f0a0a3b9c2be86e90c1208d449c42c9851a12f43bb805106120a2c026834706922aac15b8265013e00a4787938d0bd61e22155c61f10650a36184804d051a010c5558078851b0d24146840505160c2415b428d861201342e8828b02620a342b387770d222aac39c8079056e00a471683cd097202ea146c4d7026201341848aab02460a2c2e8873900f2365c13284510bd60ed4468428b809a08f631184d683d7086c10c83ab07620dec0e441dd808e36c48d780788373187c30b89fa82af1c6c2278980821f07742d14081919e210442240718432194a031c1310d510136031804d068e1ddc10d81eb06e1018e02683470eee086c1198370809b01c4321810f00c60c0c10c821b061201c40268341068e0d241c280cf010103de146823d07b102061b086ab000a020463440cf9e4a21ac1d540819aba0f4c6aa86f1001a03ac1ea803704b230a47318d691a3634e404080cf02da05942c982ab19d6327c6b580f709a606e485e410f80e2190c02680630612342c0388341068e083410c8393248a0c0c10d834911b2194c2608f870d220a2c22782c90d6e055c6d8810f0baa10fa164c00506c2055c08781911f3e164c43183de85170b044988433081e1054145428d9a9e2ed41f18d5280c7018c0f584d68483) (q (ReplayFast.packedGroup 6 0xfcc18d410fa4de470c0e340ff825a001c01c8fad041a1e3c17786890735020e0188183000e00e407f850915b23e940b481d703b61e3c04f808281ff00c40c18007007207ac29580ff0902098c9378349021d098e1a485e301c107ae0188183000e00e417783490f1e03fc0f5825324de020a129d26f013d07ae24086890c6618c4792843b018e416c0ed87b3084103fe00380390016149c21780ff03d61e843d3879f0ebe1dfc6cf825104a6177c1318615112227d4501845713cd098e5bb8b4916ca115c5664253800e10bc128803904a618544f387e313f9094e1778689057a002c5a487f71b090946308861f224227aa0f5c695209a19f45a68611168d060e003918682d3220c30884ea82b31a242c48e0b0f25033e1b18fb680f315bc2918d3680c702ec2734007868201e40b480310072001c0c18250800f01e400381690432083401880630ca6071409184c10a5a070c21b406380c601e40038169006200e41788031001614c410c82ef019e14ac0ac834903be340c39a875902f602ec2428e6282b312046ff88a080f30d040b4820d043201e40f5803080f300e40b4815904a20d0403c425184320834177868f071e0c842dc81510d9901e60188169041a08641368159000e00e4005807904c61974075924280f30964298852b118601e46bd4159868205a40ac8031043208340f5c30907260ebc99981ea82b30d040b48253007208fc0038219041a018c01882ef02b20e3c1a4865d0c4e1814178879d0cde14bc8c192eb031a3b9a0acc03102d2083410c826d006e001c0ac852b017616ea003c00700c600e40b48031068208641068183061207140a5879925c20c6c9a38724830708fc19940078072018c0c18169043208340188007068204b41c983af26661ba44b141839f6e054c11f8182800f05a4184800682b30f349918962800f018c01c834902d208641068031068218a4313815904da0bc4146800700ea0aac12882c51ba61672162c71306350946005850902ca094495a831a800f001c00585bb0156142429382511b4238e42a4834f0b3e058c18d428d869208641b19261078909b677183b303d71c6c4b14159868205a401886290c4e00e41a4919900c6094c01b865d02b205e44af817503b63cea0acc2f10c4e002c27d852702de121c2c98f6901b61514284842504a2410c3d0875f07561fc42dd800104da07ac0ac426d87220e5446e425193b209420e2c44f04da00aa0b4c03115561c920abc1690b3d0216015841908a1018e31280308073135c0188625007100c614682ef010a055c146808500621424162806309361304184849b0982048c09882ef209612fc227837f070a16f2031c08500c6083410c86530062142418484c080c70b1414680851f5a04c41c2828d006214240428349058a3eb41a0813102460ca4186806323be1ce40e2823f04ca0b9491e826e865312747e69387070a1ba2186c0d100620b1414680850a120ca4106821905de0c34329812309810ca6162828d010a0bbc7d6813102460c32162c085006214241944085851a0bbc042868d0486198c18e86350c72060a154c6e50b7a41220c0c8730a1e146c5764085810a0342048c68906ba3a4a042c34106920aa41468031010a060417782c5041a08641c785b90a12064422782bb01210b161468031010a06042848fad0692230415d813511c6014402182c505e708fc13042bb82061ed2154c28d0692021417988e2830320f430d82a8810b021418482ba810b0aec106828d0f1e06040188509010a113c366826d11c50aee146878f03023eb408e844f057624c411d826104ba01d432842bb847e0aec12e43c5841a0d7c49586cc810b052c1e281750cd200dc04289308303060404043998ade09ba0c0c031051a1e3c0c08399041a0c24344850905de08e41e2c14b0f3200dc0ba43998f1e1a241778fad023a0e640a9823b04710e6634482d7889e08e433a80291b9908e6227802b20b6183431e827c83031e3c1a482d700d22b62018c28d05de060401881578d1a090c33185b30cea4dc409686ac80630d04018828d03020e64106821904720344040865306920bbc09683930eb6055a11cc0d1030212741cc8219041a00c4146834905de24fc3d283c5082a3eac11c8f690cd246ea1e2c8d907250e661cc80d0858b0b143c64303860600aa1ccc28d03023eb40918131089e238c7d6812d026209b41cc4031868200c21cdc6ad072619d4705874e806300c406843998f4a0e1611d873886070e7482d801080630a340c088e300620c0c04082ef06160864106834906c10c0e0c0812d010100c6344834905de127401882c1082a4db43a8830306150d863448760861b1a24227867526e208ec329418186920602179c2ef0aca1054185820d047219bc3348fab1f3e3da417992d0830302041a08180851711942b14181851a0bbc145818104864544331927f0ecd0606145828d0f1e002c18680d105920d842ef869503021e82186c28b051a002c26585df0d2a1e843af80d111c60e1420a866b0cd20136026823885170a2c31a866285170a343c7800b07320b240c087a105150606471875f0ee60c340c0861b166a2d7444a839a8303277c4f788bd218606041c68f7b08020042186c7730ebe185c30f830d13ca27cc1cdcf7b218610041c68010856f003421d428ba09a) (ReplayFast.packedGroup 6 0xbbc256807106a20adc22083dc811b0fc4040407d816a003c1ee826f0ae201f431a864126ea1b6412c86650b4501f600783af0bc602d4003807d011a076203ec3af0d12003c1ee826f0ae20bbc90980b50cde0bac2f1800707b6131c04683a509ce01f43c4869b1b5e1834192835d04b10f761a383dd0c560f741f5c63513a90f761a380b50cde0ebc34482ef000e0fc4471863304db09b41ef41179a9631dc6998ccb022e30c2136c03b0f2507661ef81a18fbe1262097c12f0b4102361d786890cde0bac1f785cc801f14b41a3800f07be02d40d0808d0a56001c31f83af0c821a2417784b703b2101c27386d9079102361ef8007034207943ef800f016a0ebc046826d095902361ef9199075e001c0d081e5031a1a2405a800f0c7e0bbc25b81d9080e139c315808d04c700041ee41a1816a0f7c29584a10e59003e296834707e20f7c1d7868905de001c0f2800f03421e5c94f400f801e0f7c1f8800703ca1f7c1d780b507d612b2007c00f075e0f7c1f8800703ca06343ef8689016a0bbc8cc8899095a12dc15e81d909ce023400082630c3e200a007c0b5000e0fc41ef87df03ca19bc1ed83af001e0fac01a84ac801f02d43378625075e1a2417783f30d6a003a1f9c3df07e2001c05a866f07b61f7c09e43f1816a0f7c1d786890cde0bac1f7c2130cde0bbc0038793011609321f5c689096e139c36288e102b3164c36c835d0d4d02d61a383af016a0fac1f782ef237e0f7c003822900a605621f7c3eb016a0ebc344800707be37641a387df0452011402983d682b30bbc8df8007045201140f2858907de05fc0ac43ef85de1a2438e806287d70fac29543ed800e0fb21f5c0b5075e1a2426283eb1f590fb6357926687d7001c6ec805320e50f8e47b861711f902d61d782ef0d1219d405a89f9000e0f7c2e483e3057a02ec40e43e583be200401f8d0287c7001c0ec40b5875e0bbc344867507be172405a43df9f5a0eba02fc05f11750f6e1a383da87bb203430b881087b70d041d7868905de369c6d483db0cde1e4a1edc6890c7a4cfa1ecc3bb01750f5e27380bb1e960fb427342078912081a1eac11d025200aa1e9c09707650f1627383cd0a4e0f141e7ce6f02f50f162738ad90a4e230a1e0cdd91ebd0ece31e863b018d028e02580a2875f135c31282de8737406c9a54385800e24b216fc347000e0b7c496437f9362188455842df800e0b7a041c5ad01063d02199c61b0c2e23da120c5ab04821ad2194c007124d0c367de88a48607189426b42ab924e187448f4277855623f43108956835310a413b81a9056a4c6a172c0df1d7e05e216fc61b11d10b164b689731b2a25da15dc6531f0d0ae620a904085633d0401f42ab8c361864477406b8426088c03542a99a1a1f7a146c73d22a10a06224826d8c6a2262057c0af06de2ec447d83ce84c7203444f82b91115096636c843e84af0c9c190421b80e2173a10cc6710dc60e9c2e7420d8a5a477c681412f825e0f0432342078792139a0f5c8d324f107a649880c51205077611d823f1261060e3188731018e121c07941818c1a18f480241698dba416c3e441598d12300209ec6bf0c19043e02384e681af139c29783cb017502362cc84c6801f14ac2b94007868e001c95f80071b7e001c37d800e8067053c02b80ce8063177c0468ae10c1e0602007c00701ae086c0188fad00a200cc3e98349068204d407e800f0b9a0774968937706c5003e003821b00623eb406b87d300a20d2409a80fd00660d0400792d124fe3d74973400f800e086c0188fad01ae1f4c02882ef069204d4081800f071a044400586751a8219dc298808d8d2a1e843af82068067001c6df8007043600c47d6800b001e035c1a082ef0d120ab4019811d073e014438392cf005500ce1cf821b1f5a014417780910d121f4c1a488cd026a1ce4019808d0c621ca2019c21b0fa6108c2df852b0a62345c69981e90066095c7798d4b213230c2019c21b1a2e16fc1328bd71eb200cc68140d7800e36fc003821b00623eb406b812d00a24b5a06bc007043600c47d6834925de001c10d80311f5a014409180938e0e1732046c66f0d1203f43da852f0f8e067c56392f280671ef401980d6810709048f040719d5e42c201ccf8309ad00c626b800f87ba001e01880070c46198a003c341000e00e4018818300e2003c04681230262020c1a4868f05de024c014810e81271a3c177802b04761cf418e408d8ea60562041c3490d1e0bbc31986310aea109c89f80c70e62179c21f843b0d6e024c1ce802b0d9a0ac2007c0310072001c0c1807101060d2424082ef0ab6003c0b4808d1182101415488a681070d240388183000e00e4041852f001f1a3c177813d1f5a05640b4821920ba3abc007413d9182101409e82a90576458c024813482d31a3c177815920ba0dca0accfad084e1b3207fc2df038d020e038803902a608fc067803905de001c0c1807102a608ec154878f0d1e00c4318913f1e4a08fc2f3843a80e3060c03883490062001c2c286310e6210da038c031030600e4041800701fe14b4038834905de1d340988123088a056411d929f0cd208348ea828082b304c43bd87a480e30d24177868902b208ec0878fad00e21302087c13102460c0a07fc0390106060c003803101fe04b47d6875306921b340a5810f090a07840b7803704b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a410981af047200fc6a5836f1a0501a6007800102520ebc3448799012501161d7800f068e1a241778321000205740af8129025a1e640228213008e267c7a080bb06e101161d7800f0d120bbc0008129025a1e64021c707043500061d782ef001e1a243cc818d063a0c840038fad068e010c03490c50fbe0114000808300a60f12041c3b1078900063ef82e30d120c140ce844d05820f343d6816523324e642738001070622dc1668d3e808b001c00783af068e3eb403487df218a010c1778689063a0d743cc84ad013e011402983cd078a139c1e486d911c501a61d7800f05de3eb434487990426088c034807d8e0e0db2034c3af05de1a2400787991f5a010c02380499f5a088c10980070e0e023a023c5c900e1010e1d783471f5a1a24177800700861ad430385c91f7d010e1d7800f05de001c7d686890f32063402190c5008e01140258053098e165c29282bd09ce0d4c00088af11661f0c458404780860d1c068800f075e3eb4021800720ea07cc3448347013e431417782a905c60c741ae90050f3206341d9813d079a1a94273804700920b9408b85150a3a2592024c3210b2e059425b88e1001a000445b86171169011e2928bfe8087001c1d7800f1f5a0d1c15486890355003e1a080430c560d1c1d7800f0086011c061868905de16ac4048693119a088c2e74047868e003c1d78069008e0f7c024800702463b7402581e51b4e01f40c9800705c607dc43a852f022d011e1ef8049000e048c76e80530096079401b807d075e010c00782ef1e8615bc0c685e10bd205fc28284e7008e3a0c131407d8086003c1ef834700f90126021862b000e20b4007804300920ebc1778223023101f61d7868905de001c404849b013e04c40464049868e010c31583df0106003c1d7804305de40f40a8813500921014003807d0c6a0a0c17181f71191020e1d7800f00860bbc82585b70b6a1e941ef407d801e0ebc1778043101216ac34481d907bd010e003804300fa02060f6926680fb01f4021800707be1014933407d8086003c1d782ef2096126c0fc83ec808701f4184807d0106230405a83af01021a24081814100860144087863101ad043e1d780810c6618c403e8689010602d40818141018e01440218405118216f41778487021d040e041807d075e003c34482ef0642054409a80510ba102ae055843081fb20dc4154083868e020c1d780b50102003c2ba863105de412c8ac8633000e03f41708ea723da461a07ec6330fc2461a05ac62501030d1c03e8309000e02d4040800f01fa040c1f2882509cd040e0408083001e02d407e800710ea0f9207ec56f033e04ba041c3af00fa020c00740b580fa0c241d7807d001e1a24177808101fa02d446084050b7a13b419040b58102003c1d780fd000e4314171807d093640cc05a81df1d1220045d28cd919aa338c66880d5055e3d1a07ec08100fa003c07e87fb0a5d03f600783af01070bbc252904a810301f4040800f075e1a24041810280fb0d1c03e83af001e1a24177800701fa18cc31883df200a051c034819102461f7c0aa8625078244fc19084f1041a20ec30f87ea841b077c39f8cf91966340466b86011cb905561cc800e828f03f41ef800f000e048c3ef83af0d120bbc31284e10781048e00783af00d20f7c0078123075d03f604083df075e03f400741238e86051c26740fd8d120bbc19081510e8501f61a3800f09360ebc177904b000e0f7c0f9807d045202360de923080fb003c24d83af05de412c2e484c4801f0d04007830900fa18cc0078007011a10140aa862b0499023600783af05de023423a80fd048e1e92046c00f075e1a2403e8633000e03f412680291c5a12e425d88db011903f61d782ef0d12003c091929e80fb003c1848347075e1a24007807d01fa095c10682ef01a223042d98565226905561d78155001d095e1a383eb01f908362d581d9919a173a0b4c3272079055634482ef04ad040e2d688cd046503f61d7800f00fa101434482ef000e03f494c8327063d03f60078007075e1a241778155020603f42684155875e1a24177929e80fb0d1c03e40b58d120e6a03ec0b500fa030e31a80d0816b01f405a81df000e4314400820c811b3a241eb407d875e01f4007812305de030c04684750caa003c09183af05de01f4061808d13f212ec84240c3a6ce0a7c0cc408d801e04c409183af0d120bbc04680c302d102360078123075e1a24177808d0cea127c32a800f075e0bbc344808d0cea0bb42e7408d875e023400740b580fa001c1d7800f0262048c34482ef0bc609bc2b88e89016a055420384e701760bb43634155801e0ebc17780b500fa178c4fc82ed0b560c242e740b5800e003c03e8e89075e048c0aa85e303b202d4176849f07ad076600783af0d1201f4177812302aa178c00380b50cde0bb424f81d9064a17443cb879283b3195411940b5875e1a24177800709a1027e0038f0a811b001c21c407d875e0bbc00784b90262048c03e91bf0ccd01f6007800702460ebc0aa84b90d120bbc268400f86820d1c007862b075e02d4337800f0c661a24177800704d9003e046863501a202d41ef82b5011a01f405a83dd0c6a0c341d783df044621d40ef800f03b2043444d82590dbe027c00691dd001647ba12cc80f0c1e20420ecc0b50cde0f740468635061a0ebc1ef82230d12) (ReplayFast.packedGroup 6 0x45a08cc67d0cf629da08bc0312319043e0a7852302e9003e484890b001e2462081c9931bee265207ec3a9074222a2077c59f09ba168a06ecd0b0d46126c28f80dd0f6a04ca076c6cb0b99035e048934c80b3053c291805881a303441bf40cf819e26843108a5c81ab24f428a895881a3186c30c89a8819f186430d8990816b48d428e91ce80b7105402d856308ca160a058c415006a09d4015835f0a8e3e7c0858dc6815709d478e8637083502a64788621129d024e04286e906be130a047d39301ce05ca041c2ff069901de30d898e808b10542b1896908b2071a018c347069242240184043848e063c019cf93157d00c603b80310b9e00cc2d885af012500ce0188233000e205430a882a80630d040188f83071a01dc0008083008602a40558fad037602c428480b5073e00cc56c84811f4a023c0ad804501f500ce0dd80328187015c1b140b5808601dc041838d1f0602a47d680b10862146c58540b18222001c82187a10ebe12d4478861512c102ae021808300ee3e0c01880ab0162142429888750eae102a058c001000e02a482187a10ebe0e9c1cf838d05de02c405a90491ed61c1c1e585850a5e4baa05ad0430f421d7c41090c312e2185447a40b1902a18544b08df712d502ae9778fac8153001c000831080630d040418007077e3e0c1c680770002010c4ea839f01523eb43a28111006102a604180a90b9a19bc03b80430156142429887b5067502ae00390430f3e367c20f832f249a183c49b40a98002001c4c3860f1311023e0008509011e033c56c408f82ae3e9444781db01a610fa041c34100ee1d1c3e98083000e03f2041c0770e8e1f4c04182ef008616b48258007011e195c40e408f8002001c71c88eb0c420d54499408380ee1d1c03dc001000e20ba03bc3410072135c119838d130608643e98001000e010c4978921123a0c2c33c851b02221c8202fc51b218500e601c805e80c7187430f88ee80bf001c15540498fba2b1443d40439f0600fa01dc8f70c42254a007d11f07fd00061a48341000218ac00783af00760004318814f02a601dc31982ef0d12001c3a2904f09a2128c312913f065a010c023c48506e5010e00383af001e000401d81530e8a0d1c312832d230d00ee000862b068e00ec00380430c4a0002021c0430c3e1efa021c8f70c2a25ea01dc3af001e00043198689000e010c01d8799008e0ebc17786890446084c03e404780920ebc17780010086084c1118689001e001c319803b0f3208e44cf83212432018c0418047061206341118007011e1adc6e984410d6e2b6403d86df01d62c2c2188c2b00bd023e0bc8e5b03c2110407780aa8107084c111812d0e91018e1d7868905de003c190815f0a4e0bbc109822306c1012602183090002003c31980a9075e003c1778689000218c40038633008600ec3cc818d0446084c11c8597009215ac8d385e48093003c1d7868905de001c0008633008600ec0318799008e1a243cc804880c7003c0308000808700040078633000e010c196824c80870ebc7d6811d025a06ec34482ef00861894156870703fe0db2021c3af0d120bbc0214001868e003c0008063075e054c0a78069048e0bbc0038083016200dc114812900a606140b787812282023c27340b1875e0bbc000800f00c6054c12385b501270f547d6408f8792137c0584083875e0bbc000806313f21a6484440698ade148c3e24063868e01a4003808f006e024c76e805301060f44031408f816a030c000408380020ebc344800f00d2020c04782810a4d02d61d782ef0002020c30589f881270ebc000806901060bbc15a89f8811f001c096860704823efa041c3470105023646f8834810701a41848069010600041d7800f0d120bbc00386af0bd218d490c808f0342020c00083af05de003c03480370d5e1a242f486352432023c31f8249011a052c0b786fd1cb641444ea408f806e001c250849f0caa4ebc02580530882131c29282068107020c184806881070ebc1778001001e1a243cc808300d2030c046c5ab008e172a044c5ab0ad1020e00383af001e0bbc03482a900021a243cc90f90cde16dc38f84c480d300041d7800f1f5a06ec08e80690106091c3cd4083875e003c1a38fad023a06ec34482ef063a020c177872f063207fc1af40838c6a08ba034c00f00020ebc7d6812d05de06ec08e834700d21a2416b80d080d31a242d5821b0c6a0ab40c785f080030ebc0078007000201dc0a98745249640840fc8fad068e0d9c171832d0f5601a404180890d6e06c498c40898012092a041c2e31a2e352c699828907c501a600083af0d12001c177800f029e134425180770e8a492c3d58153068e07e41b38fad065a0b8c00d90210a1205ac27484e707760f24006800905920224826817d13f900060038001010201a400083af05de003c3448fad025a0d1c041808d011e1b9402283bb07ae1adc076408f868e01a4471408d875e003c0008083068e3eb409680690a4e0c1416088e281073eb40968689000e499c27a8e2c80d300040038195075e003c7d681bb023a024a022c24507a900060078001008a0c2400390c5075e1a24177832102ba057c096834705c601a40d78d171a96347c5eb80d521e501a60ae815f05aa3c5c1ec84e6808b0ebc34482ef001e0c84000815b02be04a40968799000e0d1c17180450352)) (q (ReplayFast.packedGroup 6 0x2862df808c810f002c08c80b9121e242c28986950f3e367c043809b8dda2462043c0b900160464487890b0a260aac48286950f421dcc344816b01360e7492283a50d9e047c1e982a5014200ac0438798814300940a2845501421b6c25b8788824700ac32982b6823f408413a80df8f3200aa04dc3430896037c30b809a81bf047c04b80df05ce0c3c470411f839a110a04dc689013609d41e982a48137048c04d824b023e0e4a0b5c0b900160464487890b0a261a543d0878b040205ac1c685c70b4e185c54f416b81720d0c0058119121e242c28982ab0d2a1e843b9844b0c2e05aa0e6c441081e07320b5c2a30247110420082c481730d2c29b816b05b602e42a0800b0b7e1894091852703ee10541a186e5057a099468b80730b8a0ec46bd42bd8dca082c10a912b06be10ec8f992b91ec107de00585410af608ac6c841238a82448c3d487870c3a29440918a5e82d702e408c81550a82002c34a87a10ebe1ea43c3823881730d2c29b800b057a07dc0b580b9093a3e7c90787248173002c15e81f702d60b6c2bd80b900aa099412e834304760b0432983150fb205b4115925a81730af42bd800b016a448c3cf8d9f0f421e2c0fb816b05b60464100820b042a05fc32986f5098a0e342e385a7154202e46a683690d390af629d816b857a002c0b581f706860afc02a82c30c22019c02d866905810b0e005816b03ee0afc02a8f290ca60d0c160866904ae1bd40c8802a85830944125823f0f310afe005816b03ee0d0c05a81190d2a1e843c582010c220afc3728133071a171c30b85a50b4e016c5bc42bf801605ac0fb86110686019c10a865302fe017437a8191832205220b5c16b057b0be415ac23b0416051429b416b8b7e139c15a83810072015432987d9041a0d0c15b802b0ea60e740b583e711c1083610688650122031a02ac07300a90ade17d814b023e0dd215ac689016a002c08c86950f421e2c100821502aa0adc1a182b4856f1a24005820d10ca1ad404885a5018e171c04b838d270a04ca15ac2b50496098a15ac2fb023e0d82159c6110c462452157c6790cfa25ba156c1ab12110aae30e890685531a3c291814f1b4a14042b782b280bf185c02f87a120862a9a02fc75f00bd0a7e30b885e853318e431b825a852318fc320825b8db2031c38b809701e5058624082db06861cf418d814b0522096c0b281611f490a4602e82a3190210fa141c581234d07b630e81ec82f314940be82430d1a1e643ea805d05060b1c1b182f702f21f5c33a428980e61b3a141c2431d222afc17c84ee835f0d0c05a868d0f32002c136822b1b4206ba137c0070c6a3ca2136c49d0dca161c37a858e84c7001c7944259800e055202ac09b02560e9402a4257873a104c1c5425184960bec0a592e88497194c0158455073a104c80483e882ff05fc1ce841305321102120c5250ca60a5c7c384bf023e4a9422841f78c3a07da11cc5410c22185c53d8a9111aa019c5368df7039e0e342c8931708ce37fc543422f86b643da114c02505f208ec94f420d893a15dc594420784a2278a0ffc92f000e28920fcc49106d606ca0f0c5250b45030606081e1068224020f0c00701820d0c0dd41d9870a288a060c1d90182001c30b892c818303040ecc1d903c20d1c48041e189ae188c0038a1f0b4e07642df84d70c46287c00a877702ae285a0ecc34d000e187c47441bb8c3e262a081c98f13260e5408141b18c2e187c4d0405f950e29b401dc39500bd00e608b8039007606c400389528363045c01c8a57007700ec0d881ff001607e401c8117037619e453a8a8b09fe07820d8c6210072045c0d88343133506c601c8117036206ee0dd81d90c4a2a6a0d8c1f903fe002c01c811710b229d45188355148a145482181b30f4215643af8a8123fe06c453341ff822e00e41948a1c83f300ec01c81170c4200544cd41f38476488a03cc015069900e601c803b868e001c08b803a807307cc30e80790072002c08b80b503da07dc27388c714aa29440e7867d09221a542a4854b0f421ea452986f90f0e12747c587190b22044423784c514ba0dec3188625083907de05a88c714be295452881cf0cf20e1a0f9c015035101e630e884f03ee045c03c8061037501e630e884f03ee149403c80390016045c52f8a3b14a219e428a869503e61e7c13f8a291b3e1ee452941f780f2187401c800b03db293c51d81ab14a101e630e884f0072045c0fb861d00f207b452740798c3a00e44278523029e074c483800b03f215bc361842b08c6369403c41f9949e297c5298a3b0522410a010c0212085065e7db81970586054a0fbc3790da507ce1a181a883db146c51d403983da00e448041ed800e187450941e18aa610d20ecc6e114ad06ee0aa81a08363149449c903a835f185c55341ab872a05020d4c61f0c3a26420d0ca990c32295a0cfc0eb0919065e000819682f316dc0bc419d804e129a0cace170ac1064e0038744831f001c925417f8b7223e20bec49f0805027e04f8f00808316b4020417985fa15e20afc0c50601055e33e832a82ab187415f41478a3a469201dc0630075050628d86ba80cb12747e6858700c904f61ae823f19bd04ce7e68fbf0dea14b206ed01d01b904c62d6887f0c19045e0188f83019600c47c181170226212a097d26719be49fc392412394aa1f9c46341179f06) (q (ReplayFast.packedGroup 6 0x4cc0958214824f19a40934265871a3d02131c6150c4a245212ec7cd25a64b6c01586f5029609aa12dc67f1fb109661f08d8684af16b496c4251843a083c96d86f50ca6052425442419102045a0acc49d02b100be017901c823f047c30d8998847316b41d1888122260874329839304ae1bd211bd089048608743954159a3962c8208fc11f02b108ce007885901c2299a117c5ab0f2a4b7a10ac4110021047e327800f023e186c307899b00ce08544428831045e033a10ac60f00ce1474005846f0c6a046434a87a90f0e1644005851d0d2a1e9c35c846f06de196208fc51d001611bc007861b0c32183c4cd89a31bf6153c4cb811f0aa616ac8448243258e085492f83c70951047e237851d0c36268c82187a90f0e16443cf8d9f0c9e047c1b5900c845f19240818199930600ac25483a70465035e17b835b01ad05f60be81990d2e4d9a103c553040d05c60b892450b9508564e689eb041b1e542d68f8302aa12ac25442078dde42043dd876b0f0a06a200cc019004e0544061c0c30e1d080e17b82018b961734029838e81d3093427a80e883ef0e7c1d386ce83e70a0c20d41eda55e3cac32e41e7868207361248362837f1af43ae41bd9fae0dac505408f869e023a0d8c5910b164c74409418585f64b52072c28b1f1502fe17c8184815f02fc207847b038d01d6072866500ea0eac80480ae835f10dc3168730835b37dc3ae875f1b3e1e0c0d4400d809600320d4c5530b1a3a3a0d1c549208d067e344822e82cf059c0cf85a2832f08340cb80972709065e02a86cf0d12127410683c10701048e1a186890d9e061401581230ca6052c7cf820d063e09ec7e58380830f082c11d82730065061610581a282cb127413381559f3e00d49078732824f12740de87530d9e3f0480e80070a661ad4093823b047e00ac2de916104a1049e18e832102ca049c8ea833506c5049e24e91f2806708ec019906c802f052c0c340139f3e1054145400f8026005c003800f0c3e205205cc48725e1005e009800f0c3e20c2009c013032e003c09380b9001e004c0aa8017047a06c200bc1550b7e003c00980e10172002c00b81b102b718948d14017a356184430f88b91332268c0e78679208612443d4854f0f0e265c251801682ab004c2df800f01c205548d581b10c3e16fc007800b234618944d183451c720d544c641558206053c291817703ae1eac1b2931900e608b4063823f19be481c751825c82070be40f940e181c240741bb82f9048e488a070c49b0a42385c0a7868f0072061404f40d5869214943ba8fa501ee0382031c0d50a1e2272009c013000e003c1a080010016187c47f88ed11e623ac28a8e388027004c031800b001e21e408c86950f421d7c43c861f0205018e43c800f00160554315862322461e843af82070aad017e536861b1325004e0aa801300c6003c02f80d38a4a018424087db1f4a467c0ed81c708ba034c2c0903b069a056c8e9405f80be003c005861f131e06a44cb899d13321f444ca41a98c3e184402f8119001602d434a87a90f0e004c031800f093a005e03389991172005c7cf405f80be05520bac49d04da05d48bc85870de905d624e826d037a0bdc3854013801e004c093c61f11cd004e031800f0016004c29e80b502321a543d0878b024e05d430f8995131e26644ce85a70772171c384838d1f7e265a0bac61f0b8226544c781571339004e09387530d1a090c0df92df0f3216dc009416b922e056630d88e682ab003c0d8411f933a186c54f4063801e02e400380628173003c0d440a18002001c157400f868e003a04dc4db011f08c4913400f802a023c04d800f102e0b6c21b81ac8137003c14f408f801e023c02f829e811f003c42988570016216c82687a10ebe14b4426809b10a24484047409b90ae216c429884d0c3a213c296817d079a36141dc808f869602360ef880b1a05021e047817480bb1a8c3958247003d003e00a805d001e0acc02e890b001e002c043890502aa0ab4346852502fa1f5487c82470fb5021e007800b00ba242c33e890f0a261a543cf8d9f013616fc31a808c80bb003c02e805f8c4614da02ec00f0d1a090c3cc805f0d92017405c405f80be003c12c80f30ece14da02fc34b001e1a3412187990ba60a1c00580b502aa021c293805f1a3e098468b807303ce04ec11b8c770e221acc101405f84861a34005821500ba1cbc9638f5710ca098c30b863500be292a043c155001e090c13781ae801f005408f89131216021c050800b120a402428a83b91b0a14944848611072a2454312800e823f0d2c04380a105b610dc00581ed010e028416d843700720854105865d08fe16fc292834304fe0904030864d252e4ddc11f82bb02ba0c6a050c119010e002c050890b120a145434a87a10ebe055448983b9023e4484484411f8a4a05f436840a182aa002c050887902b2448c3d0875f023e05ac30b912114f505ae30b8a6c82b3021c0aa80f307663ca20a2c68902b103ce241809705b203ca050c0a100ab085402a40a1810e14940be856d0d9e0ad2048c52502fa1a2416a857104b6024405082150d9d047e30b8a4a810f005404340b9a4460a2413040a1847e0b4a043c00b0172243c485851302321a54043879f1b3e1554312809a810f0d2c00581190172243c485851305561a543d487870f421d7c05080870471) (ReplayFast.packedGroup 6 0x384017805f01ca03d64d1861b154d039643c91230f3e1da40728a7b011a2a7c0228a8724ba292a072d1230f421dcc30d860f00ce16b405780450ac6265c20084970a6a15644ca40e18a4a05f206bc00f1532186c4cd408f8cfa14548a4879f0ed21e9c3bf800b0772451426c808f0bb9032e00b80cb102e20c42f780d68197032c0078859024220c406bc61b10bd032e4188133102e005c06587fd10bd032e30d8830816f053c076409b83b6071c22f871301b603dc18d86d70296058c1a6859b217e472204cc059033a007a039c1d7263205cc1b28166803f007c0a7852305a2043c039802b0de60ef204ac103003e148c04a93592632075c168409580e61fe2037c51f00dd01c60eb8089068a1a241d985ad1306025424180991c521b3c0388675021a046a045c38d1c1902263448088805f1a241a682f706b6225c017831f0b5a052c0388f40806711b40d340138b5a105401a80130516057c0c4827d200a00ca044c44d028a1eca022c5ad008901de3b484d8802f01dc00b890480ef01dc00b8a4280ef022403b8625016d022604480770136022c05bc01704ea263a04dc08900ee005c0058121016a065451f8a4d118a177c2a9875480ef005c03b8a4a8113005c0078a44805f1a2406b4017802e243c00b811f152200bc31986250c621cc432e85e713a100be00780171516047c54887cd10ae002c0448237005e46ac045809b05ee481c10082310b4a02dc4fb861516d502de33d904d0f4e1dfc2ec409b801e005c545811f152202dc044408b8f9a16b4101809a8113005c0078a8b001602d40ca817114e602242938d8507722a32044c089001e005c54588570f462742044c01714e602d400591230f421d7c0078a8b032a05c47a0838d0112149c6c283b91bee2cba044c00f002e2a2c08f8a911f063d0405a819502e2046409087cd10ae08e4128825d0dfe12f40a5808922c215ec09882e9063600dc0b78e2104560962044c00b22461e9c3bf873d063608c439b80ad14e5005e08f80170112245c13188e68113005c04486330c4a18c408040898112005c08f885f011608dc04681030c9204f413e85ad110a3c741da86d303323f12045c11f011a002c08f8a7b0112005c31a808b14da09940a0408b90be08e40674089801e047c54c815b002f032c04480170116245430a88e68117003c48888170b5a03848c8808a81c3053c311812f003600a406140cb811205aa045cf831d523d041128fc48113005c04487cd0196268c04582f7040216b413a40cb802e02243e6851d0016410c3d3879f0efe367c04582f7040216b48c687cd05ee08042d685a50cde19e4258868f001602940a883211f6a08c41a78e23042a15242a78507132e0edc30a85db16bd022e00b8089011602de04d8019231a02963e692c50ff1026e3e68f83110a4a4c38d8f408117047c5538017023e217c28e800b01160bdc95a8fa28117002c28e90430f3e367c00b8089023e217c11b808b023e023643780668117040c0a785ad126207740af808b19be0ed43f28fba800716b40014089802e1474005811f001e216454d90430f3e367c54c8285011202348238549171502360078859050a2a54005851d1536410c3d487870f3e367c8d1809b011a0bdc7d1834f022a2a02046c103029e0064046409b94ae03d42a78146811b0714039812502de07543924089802e003c42c811f00162a6c54c82850a3a410c3cf8d9f0112023417b8fa3069e068c711408d802e003c005851d15360224251811f1532410c3d4878723462164070801905e202348c18a570a92051a046c415270d022682187a90f0e13fc7e18a80802f14740058017011206542ef86950f4e1e7c3bf8d9f0ed2246448589131d1e0ee42a9834f01361022044c00f1222005e00b851d001602240ca81210bbe05c434a879f0f52367c04685271b0a02dc06585ad041a02947a08d7f186236242168a5907722942065c51d01ca0ee40658aa081cb019c30a899481971e1c0d440b78a3a15ec53e8d90811b005c0448195001614742ef86950f521e1c3d3877f0f9a048496992db005602dc08b808d01961bd40a591610e7a0c6c118803702de072c9318a59015a2942065c84f08d606c2046c089002e02dc08b87cd25a64b6c0158121032a002c28e85df231a3d04098808d0dea09440a5833d063600dc0b781cb14fa1242046c51d0bbe1a543cf876910aa216c430852d24ba023205bc7a30a5a05f2044c0170112188c8d140898a3a002c00785df0d2a1ea40448a9b14ce1bbc53a4089801614742ef86950f521e1c0078a9b0112295c0a385530c42279a044c00f002e022442c91a3093a059409381548113002c28e85df001e2a6c13481f8802f05ac08f80170d1a090c044826a802f002c28e811f24921a543d48a7b002e29b43778aa6802f02dc08f885f04d604ac08b821d041e032c2d680e508321b3c01586f522c2005c1a640b7823e29ec135800b0a3a492434a87a90f0e1e7c3b480b704da051c137827b14da4204139427b823e217c11c82758c2a019a139cb4f166e1bbc5bd426f963e2c34591925d162109b64f989ed140e4974506426b801e2a620cac68d034a065434681a5211213f4029930c84cf012c8e24225874e07dc3d78224842b3dac94b4195848613f2099c621109d04ae24e817d074614b48898fbf032a)))) (q (q (ReplayFast.packedGroup 6 0x17442e582210fe9000e009834b0026005400280210006242c48780b5004e2424012862b034a24641c681ac804b008400180270a4e001405a89051216243c009828712260ee404686890c660d0c03a801b004a00a42d8821105f2015458a813b079a086c2f38d7d18da063490d8471198a024407c8c2c80eb000c00280211216241405a80271226023431986890d060ee44848527102e004c1268075092a0e3400b8df7006e1d7409f8076811b242448782071231009e0108013062600840099289000a000c00980270c661a240108817049a01d41d083a900c1009e0108013004e00941088306804f0014010890f121624642a989130d0624141dc80b5102e004c0138869120e11ac8d28e730f0a0d3c3b584db027e499c18d4027802600840138005102e4b6c37a8095044200ac0a5834300e301c40464095902e03b40a583068007000c00992890041024617c8211012e0a6c063824523b100de06680868007004c00a80050006241c30c891680070084001868d012216ac04480132112172c27e8795006e01cc0a582548123149c0018089000a245c04880938c32241a048c0210026009c00283970746131437a817f0c1e245203ac5cb0b5e01d2001c013002a004c00280210112000c487890515b2149c0b88091122e11bc0498689012a425404c93931c66039c1fd40958f1202ec00b8488812724140b88093012a02661e785d0812b25a49c94093920a1e2405d848908664ae41a18f610a8a08ac95b4091817a0314247817b27261e22047c7f30b9d01c63a08163049a2d42030c6cf00c1005e1cf81f7074e0182001c02700be4b6c3d1802b0d9e1bd40a4814b09a203b4038868906860a5c0468017000502360b787cb006e49fc18d40038e821e0480a800322023d82044c005102d015e33785af00ad01d62e585d10cd2088406f4073a51200ac110833a80e31fcc07640618056052c3cc9299063d015e34786cf10fa00aa00bd28925b6017c0158151002e015c126405f84420ea42e840558b6208442e740278cde44543294021800a003c48840058026005400240178d1e0612002c013000a044c0098005002e002c16d800f10b229d45228021004e2a6c319863100c2017c31580750ded009e52b8a450a2a216482187a10f3e1d7c6cf91ff14ce149429e834304fe46845404021801e001453a8013002e291428a867d10b2002c0d780f3152a1bdc1dc8a9b20861e9c3bf85dd0462058200bc013000a044c007800514ea002c5458b75153618ac3128a95148a1f8c0334005800a008453d40058042005c009800525da085c013838d0b9e16945258157153d009e0058a6d0282292a010c013000a04dc104401f8b5a445c05840178026005c002821704810016002800f0341001600b8013000a03cc00f802121be0a640094021801e2a6401083b3041100860078a9b15322a5453a8a45001e299c24a808e803f005c0098005003e0a440bc401f8026005c00285250fb6082c11d8055001e29d45228a990122098454d81871f0e057418d834f152a14548a2400580260d2c0078a45151629d454c846f0042149c002801f03822a6a00fc681003d00162888005152a36341dc8c071b0900860078a8b148a29d400b846f00422a6c344802704861e640ba800b00e1009e007802115362914545846f0026005c02a8a75000a009c0cb80718f862a02013c68900aa02fc0918027049500860078a751516003c33c8a45003f154c7174017802e213c30c885e802f004c1a5801f002e004c10b80210a5601c4344834305aa08a42b8871700e64d2c15280971de60bcc06340738d1211341d9804109060412038c531109a4bb442d885f0be6190c97685ad1e82016c1c6912310aa4304428402f821219d2010c013042e0e8c2e8401f80260d2c00f80170026085c08b401f8026005c976852d23be2014426817d10ae046442f914910a211bc3d48787039e223200bc00f10b1004e00780170196004c291801f1222133484480b6803f032c009814f002e074c291800b001e0aa40bb802f0dee067400f81d7024205cc1198a4515022a6c088851b0041007e081814f0a4608f401c801f036d00be00b80130196053c291802f00e600bc00b80cb0026053c2918039020606dc1548098803f016400f402f802e004c06582a90a46067406b80590129004e00992b3002e00bc00780131222032c240808d03ae048429e859f011218cc31880710172031a046c02f001e004c48881950196005c04686890c6601841a6889701d2067a046c013005e003c48881951226242c4828515002e1204065800b1232026c82191a703c21e7c2a49295121100be0b58013802e004c065800b005e17bc0ca81210f9a04643fe8117043a210c43c918d0d2a4aa47a087a1071a37d43af8093054229bc6d089db0ab22982017c00f13362914017862114ad017e3198182805f003c53a85150cfa005c00980cb001606bc2408a9523461a543cf8769005e299c0a09081071a15241be9353234e467c167840f02da099c332823f23a900be29e80d28027033c00b80cb01ae00bc29e801300e20232009c0d7045e00bc02f8013011b019c307808c80bf005c06580d7005e14f443c800b22461e7c3b4822f01ea017c30d8a7b14962a1c92e8a9e80bf263c4cb899524ba2672017c0cf01ae032c0058017045e) (ReplayFast.packedGroup 6 0x1a42010c0031091007e00184d68033000c50f401783de0d0413e86292559004e0f7822d000e4352002cf41073e4bb42d68035082a007c02d8271000a0272007c79f1b3e4d7a005c91b125d002605e8f38800b116432540038012001400182ef2442002c2d589f924be133c7d685d100020144012802a80170014001800900163edc0a9834100020732004c0050d1e000c004819302a6053c1a08e2d000202ca004c003000a002400b800f000e013c009401780060014004800f0682000434785d100320cec07e81388027084c02b84ce801f0bbc003830b0426088c02b838e801300140018007001e002c1a48193031e3edc0a981f506823eb41a388f70002050c9578e3f09260022002c0050d1a004c2d5800305de42240d2821300021c7c32f81e7005d004e0078003000e00144138013023a04a4397868d002e00a48bf401780060014346800f000e209c009812d05de0eec01040138006001c002801300020bbc1a08347002e1a3481e831d24fe07b2010c00f0006001c0028013104e04b40008349022200841ea835126a600e41a387de802f000c003800500260d1c177830b03ca1a343118249275e01b402587ed230d004e0018001000a000c177801313f2005c012c5ab05de084c1a08042802f000c002868d0026005c01282ef07aa3abc18485d0804b000c1778005002e05a400982470b561a344fc92530bee00941a48f9d026900961a488cc802f000c000800305de0d04002828d000a1a34009800305de0c2c2d583410426073401780368017003c0018007104d001600183490016000c184800300620012005c003000a0d1c177830b004a009c00b80330426088c42180070fe604fc00580630142001c34a80a90f421e7c3af87690082188449d89550fd22542019c2ef0616001c3f9814b1071005e00182ef000a000401280270066005c18582130446210c003834706821424050800b0d2a1e843cf875f0ed202a40208621127625544a883b90102409409f80fa80830104477401785de0c2c111821306820d1c0038045002e20e42c2866b05720642022d35306fa094c13382b9015e260c0f94033804a009c002800305de0c2c109822310860d1c1a080330e2a2752019c00500060bbc013800700020c2c1098223068e0d043ca883900c219ac32180450321009e00182ef000a0c2c1118213004e1d24019404191da23c48ff88f28067001c1a08531001601ec821879f1b3e20a4926881a804f14ac00182ef000a0c2c1118213068200041a38007072634342e483a304ee499c013932701f5009e003850906820004005807b2086207c3cf86131b3e188401390d30a9223ac0d9402783d627c402487b913d500960198003000a0004012802705de0c2c1118213068e0d0400382e50fe6052c7b487070caa0104335831723e601542e5800115b2088c1098347000e22b48f1800b1ad230c4699828f11d501562e5879503d2190a020c00305de0c2c00387f30296088c3838213006f1d3c2e540338006001400080250a4e009e177830b0446084c1a080070ca63434260807102961952012c003000a00945928529000e077c400800b1a050096177806b06150086007896712ea25fc0de895c800b003c0018007000a00041a0896712fe24d44ae800b06aa143c71c40058026000c0008005000e0d043a3812d068e008406a922f0e750086007896712ea22d44bf893512f2154c0e7851306aa096a009c003068e000c007800711ee186c4be4005800e003c413400380260d2c044800300420094291814f000a15bc03490eb2445001601280210026003c0018089000a2444013814f0a4616ac02e80370b95009e0a785230b561a340379117211208443f980d90e0a030a012c00f000602240028911004216ac4828013121600943159089034a24641088221014e210c4838df5075a24246bf8fb123fe45e4311875d270e24543b882051219009600280030112242c01089050026245c01289090a1a12540138641050218fc48680c703b6024c36c80970b3e10fc221854908020e3427b4027800a242c4828021122e0094484850d1232024c0078089000a24442d580130b960e34844822125121a04346879503ee01cc1b6814b121a0c7c2ac90c3069e06fa012c00f0006022400289110b56004c2928065222a21a44218907005202ac4114021801e000c044800512220084291814f00b203740ce82d1010e023a010c00b004200140018089004e2424489890b0d0624141dc8013004a18c43128633018e24540ed85a90aa2241c2eb877d23fd00960108003000a241448580271212143448986830772003c48880130686009401989070722383471d81a6806724141dc8683121214348d3854921021db43bf9125122a0104045837c804b022400181db000a244c3418025120e47fc0198762804b022400181db000a14344898683004a467c2a490810eda00ce3bf91250e4a2452012c0030112001439e81db1232244c34181630b2a0c6c3928915224a1e443b7925d121a036c2c14021800a022401389091226241448583b9001e244400989170be60084944838d004a246434480170066241a012c5f30a1a0092013c00f0006022400289110026017c9448842804b12541dc86831bee38340d387630eba1574239874b0efe367c3b483fd015a403476084d88043)) (q (ReplayFast.packedGroup 6 0x3840134001802200040118011003a005c0058035000a146c02b40058cf21a543d0875f000a00f402d4005800a00547a0838d2186015a009c00b006a004c00fc51d0035004e00b80110026007c08b40138026004400081d9003a002c01a801b004611bc821800f1bf61e7c00a85531b3e3ecc25180388027004412b8017002216b4009801f842e034200ec00b006a17ec02d803f001600d42fa86230031005e017800b8022007c00582de8023005c02c801701820d2c0dd40078022001c01640178082001c0244015803a000c0038922801700c400386230015003600f800d002a000601486250002005c00d804300b6006428c914b04ca1e843af85190c4a000402d90c30c3237dc00e801108ee00e200ac0010006011a006c345000200a400a80410066000c26b85ad0696003420a81811f050036012800300660d2c26b85ad022e060420c8417005612a4929800d0002135c31e83b300421bac8ed40338052005400080410052000c26b80010036010c28c8001003a3d0431a838d0032430c88d8036805300a41a58045007600ca022c0030c3600044c540298002000c021802109ae030402087ab001216b401c805b006e17ec8a38140804b014400080250c4a00a402d4025804a1a24000800900b600bc02a803d8c36262a019c00100b5009602b8033004a1864000801080671a2401940258d120094019c4d70002189402d4025805200043428025008a1e843af868909ae00cc01e838d21860072022d14b003100f6025868909ae00cc21185ff002a009400086870cee0ac434a87a10ebe1dcc01c84b31bee00f402787c31b2a11a40dc40338cd61a847cf40258d0e2b62006c00100664a02005c003004a0024000804511d224a449286210bea147448f8da11c724964006800a804b000401240518d12135a027c0010039005600a8001009e00ee0018302802b014402e8043006e17e402980390006017401b802300a2010c00d85190c2e016c30f861d208600443d0875f0076007471c8015001a21b202ec00300b30d2406040538bf206aa028c00301820d2400180c1004e385c011801b00722dd400181e2809f185c02d404b8002006a023c0c1008100b6001891e804b000c4974023800607fa00ec0031431006e0018a1a802f18d400f40139f4e045a004c0030012135a008c0031425002600b80130386004c31490ab001218a402880c70012120421f8415234e0df4008802b2479004600982dd00120e7c1d385ad09021894008812100ba020a00bc0f7004d002600980170b5a3e0c2e580091afe42ec312813100fe434c0018ebc802f16b430686271f060a4c39880171d51004e14a87248023167c07783f90b4500361a08345005e006c1a08343001a1054027802d002600748e58058801b008c006937500360d0c1a08047003a0744206801100ca027c02580530886121426b8359239100460f78e06801b008c1a1804700360d0400e81c9004a11f400691cb0022018436a857f0dce135a02cc00d225610ea011c01b06860d04023801d0046097c012800da256003422040478686006c1078e07043a0d7c3ca801b043a0bfc052818b0a8e0cfc20682c70595006e00d802d00be17342e892c50cde19c433485b100fa062c2a3840d23ae140a00dc047009e006c02f404f882a11e411a804f0c521c942f384c8804b03fc32e401b80360d0c1a2819b0cba41a42f3401b808e0d042068411004614fc032806300360bf41ab805900490196011866d067e019402c4063881a018c032c62f0595018e8c2834100464dd433a82f709ad018631982ca808f0ce4023405f868200ba023c343008e105470381fd03f6380c206805f26ea371c0308481226210dc36b873301c6110c79092c709ad01861a18047082a104402f8e07081a018432e8ead03fa07ec00d86c10afe038c81a80c9088501861a18047082a381c13c85e680bf0d0401140478672151439983390a8e12743358337008d017617a86550431009e013802080b7000c51140298c2e01041a3861b0c2e266c0038332803b00a400e822c80b31194352929680af000c50a80071241015610b8f83003d01462078700809f062c042404d8b5a1054251802d009901260018926804f001c013404580062472021c003142901060018a1c8073000c50b4035806a00de0018a10806b000c003891c8063087c018402f80062402012c2ff067d0026004802f0cba465c22f90530b961734831837b00a6028c20e82a7053a00e489880370786142c39885a3004a00d40da84bd1f89009631180250e4d00e629f86b10b3d00de14e859f0a86383c107835e806b0d34113833e801300d400484870c521c8a019c1f1020d002600180351e82114c2d68f8320c635fc24e803321a600dc311802f0d2200d47c18009041e084c4804009806a16b47a08f8308a6418c6bf849d0066434c01b868b06f6122c07880eb00120c8c1278818806f19d46ec810b0e3500d68be91d7071100ce2298035091603ac7a08f8300a6114c831837b0b5a00bc01a92b90dce35fc38183c30066139493e84e30e4e00dc01c9369120100e62f68009049e056201bc62324c900ce01980358c521982019c4531e82418c2d68d7f1f820dec7c183310cda00bc090853f25720a9c19f830900f100be31291808057000c0008900804f000c40c40258006) (q (ReplayFast.packedGroup 2 0xd47a084a9071a188c77f88930f4e1ea43a587870032001c6c9814710ba1524290814d0a09001600b80110002044c00e800b006a0034090800500ce3d041c6862311260024006801b142a28944c5800f0282188400a8a17009a284a002c5ff09ad000626b800b0002016c30c80068003004c00b80110002) (ReplayFast.packedGroup 1 0x30016004401a80010012007c26b80110002002400580170226001401d801b004e1e8c12092db003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33536 : (runProg 6 (evenMask 217) (s33536,get4 s33536 0) p33536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h60 h64 h69 h79 h94 h96 h100 h116 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s33536 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4733 u12 12) u20 20),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z5300,Z864,Z864⟩,⟨Z1871,Z6925,Z1871,Z1871⟩,(R u54 Z2729 54)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4862 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u69 69),(R Z5391 u26 26),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2070,Z7185,Z2070,Z2070⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5073 u20 20) u26 26) u27 27),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,(R Z5699 u100 100),Z1282,Z1282⟩,⟨Z2238,Z7483,Z2238,Z2238⟩,Z3469⟩,⟨⟨Z609,(R Z5184 u20 20),Z609,Z609⟩,⟨(R u65 Z1698 65),Z6716,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u79 79),(R Z7825 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4758 u12 12) u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R (R Z5323 u26 26) u27 27),Z909,Z909⟩,⟨(R Z1923 u69 69),Z6988,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R Z295 u69 69),(R Z4890 u12 12),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u94 Z1116 94),(R Z5411 u26 26),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u121 Z2119 121),(R Z7276 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u119 Z3254 119)⟩,⟨⟨Z473,(R (R Z5092 u20 20) u27 27),Z473,Z473⟩,⟨(R Z1391 u92 92),Z5747,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2272,Z7639,Z2272,Z2272⟩,Z3524⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5205 u26 26),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1746,Z6788,Z1746,Z1746⟩,(R Z2505 u128 128),Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4778 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z950,(R (R Z5355 u26 26) u100 100),Z950,Z950⟩,⟨(R (R Z1975 u110 110) u118 118),Z7064,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u119 Z2869 119)⟩,⟨⟨(R u71 Z328 71),(R (R Z4937 u26 26) u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5507 u27 27),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7366,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3352⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5130 u20 20) u100 100),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5796,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7713,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R u7 Z719 7),(R Z5251 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,Z6858,Z1790,Z1790⟩,(R u54 Z2567 54),(R (R Z3990 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4798 u12 12) u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5373 u26 26),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2021 71),Z7124,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z362 71),Z5015,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u96 96),(R Z5668 u100 100),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2219,Z7441,Z2219,Z2219⟩,Z3422⟩,⟨⟨Z577,(R Z5153 u20 20),Z577,Z577⟩,⟨(R (R Z1602 u79 79) u96 96),Z5836,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2425,Z7787,Z2425,Z2425⟩,Z3710⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5272,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1826,Z6887,Z1826,Z1826⟩,(R u119 Z2652 119),(R Z4285 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4739 u12 12) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z890 u20 20) u26 26),Z5306,(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1897,Z6939,Z1897,Z1897⟩,(R u119 Z2761 119)⟩,⟨⟨Z247,(R Z4869 u12 12),Z247,Z247⟩,⟨Z1077,(R Z5396 u26 26),Z1077,Z1077⟩,⟨(R Z2077 u100 100),Z7206,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5078 u20 20) u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u94 Z1331 94),Z5711,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2242,(R Z7510 u116 116),Z2242,Z2242⟩,Z3489⟩,⟨⟨Z635,(R Z5191 u20 20),Z635,Z635⟩,⟨(R u65 Z1704 65),Z6722,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,(R Z7838 u116 116),Z2472,Z2472⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4763 u12 12) u20 20),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,(R Z5329 u26 26),Z913,Z913⟩,⟨Z1928,(R Z7007 u116 116),Z1928,Z1928⟩,(R u119 Z2855 119)⟩,⟨⟨(R u7 Z305 7),(R Z4904 u20 20),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R Z5421 u27 27),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z7294,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317⟩,⟨⟨Z480,(R (R Z5097 u20 20) u27 27),Z480,Z480⟩,⟨Z1458,Z5757,Z1458,Z1458⟩,⟨(R Z2291 u124 124),Z7656,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3551⟩,⟨⟨Z679,(R Z5211 u27 27),Z679,Z679⟩,⟨Z1758,Z6795,Z1758,Z1758⟩,(R u57 Z2518 57),Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4784 u12 12) u26 26) u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,(R (R Z5359 u26 26) u100 100),Z961,Z961⟩,⟨(R u7 Z1984 7),Z7075,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u119 Z2875 119)⟩,⟨⟨Z334,(R Z4942 u26 26),Z334,Z334⟩,⟨Z1182,Z5553,Z1182,Z1182⟩,⟨Z2189,Z7392,Z2189,Z2189⟩,Z3359⟩,⟨⟨(R Z519 u27 27),(R (R Z5134 u20 20) u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5803,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2401,Z7727,Z2401,Z2401⟩,Z3653⟩,⟨⟨(R u7 Z725 7),(R Z5255 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1813 u100 100),Z6865,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2596,(R (R Z4126 u20 20) u26 26)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4809 u12 12) u27 27),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1044,(R Z5377 u26 26),Z1044,Z1044⟩,⟨Z2038,(R Z7143 u116 116),Z2038,Z2038⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z5058 u20 20) u27 27),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1234 u96 96),(R Z5674 u100 100),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2223,Z7458,Z2223,Z2223⟩,Z3428⟩,⟨⟨Z585,(R Z5160 u20 20),Z585,Z585⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5842,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2429,(R Z7792 u116 116),Z2429,Z2429⟩,Z3716⟩,⟨⟨(R u1 Z817 1),Z5280,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z6892,Z1830,Z1830⟩,(R u119 Z2658 119),(R Z4297 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4748 u12 12),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R (R (R Z5315 u26 26) u27 27) u100 100),Z897,Z897⟩,⟨Z1902,Z6955,Z1902,Z1902⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨Z271,(R Z4875 u12 12),Z271,Z271⟩,⟨Z1088,(R Z5400 u26 26),Z1088,Z1088⟩,⟨(R Z2082 u100 100),Z7239,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R Z3069 u124 124)⟩,⟨⟨Z440,(R (R Z5082 u20 20) u26 26),Z440,Z440⟩,⟨Z1381,Z5729,Z1381,Z1381⟩,⟨Z2247,Z7531,Z2247,Z2247⟩,Z3500⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5197 u26 26),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1723,Z6744,Z1723,Z1723⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7849 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3791⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4768 u12 12) u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z5334 u26 26),Z917,Z917⟩,⟨Z1937,(R Z7032 u116 116),Z1937,Z1937⟩,(R u119 Z2859 119)⟩,⟨⟨(R u7 Z312 7),(R Z4913 u20 20),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R Z5461 u27 27),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7300,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3322⟩,⟨⟨Z486,(R (R Z5103 u20 20) u100 100),Z486,Z486⟩,⟨(R (R Z1471 u30 30) u61 61),Z5774,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2295,Z7682,Z2295,Z2295⟩,Z3613⟩,⟨⟨Z689,(R Z5219 u27 27),Z689,Z689⟩,⟨(R Z1762 u100 100),Z6834,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2542 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4789 u12 12) u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z5364 u26 26),Z969,Z969⟩,⟨(R u7 Z1995 7),Z7091,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u54 Z2890 54)⟩,⟨⟨(R u7 Z338 7),(R Z4947 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),(R Z5656 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2206,(R Z7409 u116 116),Z2206,Z2206⟩,Z3382⟩,⟨⟨Z535,(R Z5139 u20 20),Z535,Z535⟩,⟨(R u32 Z1555 32),Z5810,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2405,Z7771,Z2405,Z2405⟩,Z3665⟩,⟨⟨(R u32 Z778 32),Z5261,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1817,Z6875,Z1817,Z1817⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4254 u26 26) u27 27)⟩⟩,⟨⟨⟨Z179,(R (R Z4839 u12 12) u100 100),Z179,Z179⟩,⟨Z1053,(R Z5382 u26 26),Z1053,Z1053⟩,⟨Z2048,Z7159,Z2048,Z2048⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z370 71),(R Z5063 u20 20),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1268 121),(R Z5682 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,Z7464,Z2228,Z2228⟩,Z3446⟩,⟨⟨Z594,(R Z5168 u20 20),Z594,Z594⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5854,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2435,(R Z7801 u116 116),Z2435,Z2435⟩,Z3733⟩,⟨⟨(R u65 Z845 65),Z5288,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z6896,Z1834,Z1834⟩,(R u60 Z2671 60),(R (R Z4322 u27 27) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4753 u12 12) u20 20) u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,(R (R Z5319 u26 26) u27 27),Z904,Z904⟩,⟨Z1914,(R Z6980 u116 116),Z1914,Z1914⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨Z291,(R Z4885 u12 12),Z291,Z291⟩,⟨Z1108,(R Z5405 u26 26),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z7246 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,⟨⟨(R Z462 u12 12),(R (R Z5087 u20 20) u26 26),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1387,Z5739,Z1387,Z1387⟩,⟨(R u60 Z2254 60),Z7597,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3506⟩,⟨⟨Z653,(R Z5201 u26 26),Z653,Z653⟩,⟨Z1729,Z6764,Z1729,Z1729⟩,Z2498,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4773 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5339 u26 26),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1963,Z7059,Z1963,Z1963⟩,(R u119 Z2864 119)⟩,⟨⟨(R u7 Z317 7),(R Z4921 u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5496 u27 27),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z7328,Z2166,Z2166⟩,Z3335⟩,⟨⟨Z490,(R Z5112 u20 20),Z490,Z490⟩,⟨(R u94 Z1481 94),Z5783,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7703 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3633⟩,⟨⟨(R u7 Z710 7),Z5231,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z6851,Z1773,Z1773⟩,(R u121 Z2550 121),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4793 u12 12) u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1008,(R Z5368 u26 26),Z1008,Z1008⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z7116 u116 116),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R (R Z2903 u55 55) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4960 u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1220,(R Z5663 u100 100),Z1220,Z1220⟩,⟨Z2213,(R Z7432 u116 116),Z2213,Z2213⟩,Z3388⟩,⟨⟨(R Z545 u79 79),(R Z5148 u20 20),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1590,Z5820,Z1590,Z1590⟩,⟨Z2413,Z7778,Z2413,Z2413⟩,Z3691⟩,⟨⟨Z799,Z5267,Z799,Z799⟩,⟨Z1822,(R Z6881 u116 116),Z1822,Z1822⟩,(R Z2635 u55 55),(R Z4270 u26 26)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4844 u12 12) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1060,(R Z5386 u26 26),Z1060,Z1060⟩,⟨Z2055,Z7173,Z2055,Z2055⟩,(R u60 (R u57 Z3019 57) 60)⟩,⟨⟨(R u1 Z392 1),(R Z5068 u20 20),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5694 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,Z7475,Z2234,Z2234⟩,Z3452⟩,⟨⟨(R Z598 u92 92),(R Z5178 u20 20),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1689 65),Z5863,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u79 79),Z7812,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3753⟩,⟨⟨(R u65 Z853 65),Z5294,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z6908,Z1838,Z1838⟩,(R u60 Z2680 60),(R Z4494 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4734 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z5302,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1879,Z6928,Z1879,Z1879⟩,Z2738⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4864 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u69 69),(R Z5392 u26 26),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2071,Z7193,Z2071,Z2071⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5074 u20 20) u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1319 94),(R Z5701 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2239,(R Z7484 u116 116),Z2239,Z2239⟩,Z3470⟩,⟨⟨Z615,(R Z5186 u20 20),Z615,Z615⟩,⟨(R u65 Z1700 65),Z6717,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z7827,Z2454,Z2454⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4759 u12 12) u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R (R Z5324 u26 26) u27 27),Z910,Z910⟩,⟨Z1924,(R Z6990 u116 116),Z1924,Z1924⟩,(R u119 Z2852 119)⟩,⟨⟨(R Z296 u69 69),(R Z4891 u12 12),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u94 Z1119 94),(R Z5412 u26 26),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2121 121),Z7279,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u119 Z3255 119)⟩,⟨⟨Z476,(R (R Z5094 u20 20) u27 27),Z476,Z476⟩,⟨(R Z1392 u92 92),Z5751,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2275,(R Z7641 u116 116),Z2275,Z2275⟩,Z3545⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5207 u26 26),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1755,Z6789,Z1755,Z1755⟩,(R (R Z2506 u110 110) u128 128),Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4779 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z952,(R (R Z5356 u26 26) u100 100),Z952,Z952⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7066 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u119 Z2872 119)⟩,⟨⟨(R u71 Z329 71),(R Z4938 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z5526 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),Z7367,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3353⟩,⟨⟨(R Z515 u12 12),(R (R Z5131 u20 20) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5797,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7714,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3647⟩,⟨⟨(R u7 Z720 7),(R Z5252 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,Z6859,Z1791,Z1791⟩,Z2576,(R Z4010 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4799 u12 12) u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5374 u26 26),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z7126 u116 116),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z363 71),Z5042,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1230 u96 96),(R Z5669 u100 100),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2220,(R Z7442 u116 116),Z2220,Z2220⟩,Z3424⟩,⟨⟨Z579,(R Z5154 u20 20),Z579,Z579⟩,⟨(R (R Z1603 u79 79) u96 96),Z5838,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2426,Z7788,Z2426,Z2426⟩,Z3712⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5273,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1827,Z6888,Z1827,Z1827⟩,Z2655,(R Z4286 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4742 u12 12),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z891,Z5307,Z891,Z891⟩,⟨Z1898,Z6942,Z1898,Z1898⟩,Z2764⟩,⟨⟨Z268,(R Z4870 u12 12),Z268,Z268⟩,⟨Z1079,(R Z5397 u26 26),Z1079,Z1079⟩,⟨(R Z2078 u100 100),Z7211,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5079 u20 20) u26 26),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5713,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2243,Z7513,Z2243,Z2243⟩,Z3491⟩,⟨⟨Z644,(R (R Z5193 u26 26) u27 27),Z644,Z644⟩,⟨Z1706,Z6732,Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),Z7843,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3776⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4764 u12 12) u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z914,(R Z5330 u26 26),Z914,Z914⟩,⟨Z1931,Z7012,Z1931,Z1931⟩,(R u119 Z2856 119)⟩,⟨⟨(R u7 Z306 7),(R (R Z4905 u20 20) u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5425 u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z7296,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩,⟨⟨Z481,(R (R Z5098 u20 20) u27 27),Z481,Z481⟩,⟨Z1461,Z5758,Z1461,Z1461⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7658 u116 116),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3589⟩,⟨⟨Z680,(R Z5216 u27 27),Z680,Z680⟩,⟨(R Z1759 u100 100),Z6818,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2535 121),Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4785 u12 12) u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z964,(R (R Z5360 u26 26) u100 100),Z964,Z964⟩,⟨(R u7 Z1986 7),Z7077,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u119 Z2876 119)⟩,⟨⟨(R u7 Z335 7),(R Z4944 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 Z1191 32),Z5572,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2194,(R Z7393 u116 116),Z2194,Z2194⟩,Z3372⟩,⟨⟨Z522,(R (R Z5135 u20 20) u100 100),Z522,Z522⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5804,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2402,(R Z7728 u116 116),Z2402,Z2402⟩,Z3656⟩,⟨⟨Z758,Z5258,Z758,Z758⟩,⟨(R Z1814 u100 100),Z6866,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4130 u20 20) u27 27)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4810 u12 12) u27 27),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1046,(R Z5378 u26 26),Z1046,Z1046⟩,⟨Z2041,Z7148,Z2041,Z2041⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z367 71),(R Z5059 u20 20),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5676 u100 100),Z1235,Z1235⟩,⟨Z2224,(R Z7459 u116 116),Z2224,Z2224⟩,Z3430⟩,⟨⟨Z587,(R Z5161 u20 20),Z587,Z587⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5843,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2430,(R Z7794 u116 116),Z2430,Z2430⟩,Z3719⟩,⟨⟨(R u1 Z823 1),Z5281,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z6893,Z1831,Z1831⟩,Z2659,(R Z4298 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4750 u12 12),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R (R Z5316 u26 26) u27 27),Z899,Z899⟩,⟨Z1903,(R Z6957 u116 116),Z1903,Z1903⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨Z286,(R Z4876 u12 12),Z286,Z286⟩,⟨Z1103,(R Z5402 u26 26),Z1103,Z1103⟩,⟨Z2083,Z7241,Z2083,Z2083⟩,(R u60 (R u28 Z3091 28) 60)⟩,⟨⟨Z447,(R (R Z5083 u20 20) u26 26),Z447,Z447⟩,⟨Z1384,Z5733,Z1384,Z1384⟩,⟨(R u60 Z2248 60),Z7553,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3501⟩,⟨⟨(R Z650 u69 69),(R Z5198 u26 26),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1724,Z6755,Z1724,Z1724⟩,Z2485,Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4769 u12 12) u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5335 u26 26),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1951,Z7044,Z1951,Z1951⟩,(R u119 Z2860 119)⟩,⟨⟨(R u7 Z314 7),(R Z4914 u20 20),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5472 u27 27),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7303,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3323⟩,⟨⟨Z487,(R Z5104 u20 20),Z487,Z487⟩,⟨(R u94 Z1475 94),Z5775,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2310,(R Z7683 u116 116),Z2310,Z2310⟩,Z3618⟩,⟨⟨(R u94 Z692 94),(R Z5221 u27 27),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1763,Z6835,Z1763,Z1763⟩,(R u121 Z2544 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4790 u12 12) u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,(R Z5365 u26 26),Z997,Z997⟩,⟨(R u71 Z2007 71),(R Z7105 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u54 Z2891 54)⟩,⟨⟨(R u7 Z339 7),(R Z4948 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1209,(R Z5657 u100 100),Z1209,Z1209⟩,⟨Z2207,Z7419,Z2207,Z2207⟩,Z3384⟩,⟨⟨(R Z540 u79 79),(R Z5142 u20 20),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1556 32),Z5815,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2407,Z7772,Z2407,Z2407⟩,Z3670⟩,⟨⟨(R Z780 u12 12),Z5262,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1819,(R Z6876 u116 116),Z1819,Z1819⟩,Z2613,(R (R Z4255 u26 26) u27 27)⟩⟩,⟨⟨⟨Z181,(R (R Z4840 u12 12) u100 100),Z181,Z181⟩,⟨Z1054,(R Z5383 u26 26),Z1054,Z1054⟩,⟨Z2049,Z7163,Z2049,Z2049⟩,(R u121 Z2963 121)⟩,⟨⟨Z386,(R Z5064 u20 20),Z386,Z386⟩,⟨(R u121 Z1270 121),(R Z5686 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z7469,Z2230,Z2230⟩,Z3447⟩,⟨⟨(R Z595 u92 92),(R Z5169 u20 20),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u1 Z1663 1),Z5856,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,Z7804,Z2438,Z2438⟩,Z3735⟩,⟨⟨(R u65 Z847 65),Z5289,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,Z6897,Z1835,Z1835⟩,Z2672,(R Z4330 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4754 u12 12) u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,(R (R Z5320 u26 26) u27 27),Z905,Z905⟩,⟨(R Z1919 u69 69),Z6983,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨Z292,(R Z4886 u12 12),Z292,Z292⟩,⟨(R u94 Z1110 94),(R Z5407 u26 26),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u121 Z2112 121),Z7261,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,⟨⟨Z467,(R (R Z5088 u20 20) u27 27),Z467,Z467⟩,⟨(R Z1388 u92 92),Z5740,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u60 Z2256 60),(R Z7603 u116 116),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3517⟩,⟨⟨Z654,(R Z5202 u26 26),Z654,Z654⟩,⟨Z1735,Z6768,Z1735,Z1735⟩,(R (R Z2501 u110 110) u128 128),Z3839⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4774 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z945,(R (R Z5352 u26 26) u100 100),Z945,Z945⟩,⟨(R (R Z1971 u110 110) u118 118),Z7060,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u119 Z2865 119)⟩,⟨⟨(R u71 Z319 71),Z4926,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5498 u27 27),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2171,Z7339,Z2171,Z2171⟩,Z3337⟩,⟨⟨Z491,(R (R Z5127 u20 20) u100 100),Z491,Z491⟩,⟨Z1485,Z5790,Z1485,Z1485⟩,⟨Z2332,Z7705,Z2332,Z2332⟩,Z3635⟩,⟨⟨(R u7 Z713 7),Z5232,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,Z6852,Z1787,Z1787⟩,(R u121 Z2551 121),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4794 u12 12) u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5369 u26 26),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2016 71),Z7119,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u119 Z2914 119)⟩,⟨⟨(R u7 Z343 7),(R Z4996 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1221,(R Z5665 u100 100),Z1221,Z1221⟩,⟨Z2214,Z7437,Z2214,Z2214⟩,Z3390⟩,⟨⟨Z573,(R Z5150 u20 20),Z573,Z573⟩,⟨Z1592,Z5823,Z1592,Z1592⟩,⟨Z2415,Z7779,Z2415,Z2415⟩,Z3696⟩,⟨⟨Z802,Z5269,Z802,Z802⟩,⟨Z1823,Z6884,Z1823,Z1823⟩,Z2637,(R Z4274 u26 26)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4846 u12 12) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1067,(R Z5387 u26 26),Z1067,Z1067⟩,⟨Z2058,Z7177,Z2058,Z2058⟩,(R u60 (R u57 Z3020 57) 60)⟩,⟨⟨(R u1 Z398 1),(R Z5069 u20 20),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5695 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,(R Z7477 u116 116),Z2235,Z2235⟩,Z3454⟩,⟨⟨Z599,(R Z5179 u20 20),Z599,Z599⟩,⟨(R u65 Z1692 65),Z5867,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u79 79),(R Z7813 u116 116),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3754⟩,⟨⟨(R u65 Z854 65),Z5295,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1839,Z6913,Z1839,Z1839⟩,(R u60 Z2683 60),Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4735 u12 12) u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z5303,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,Z6937,Z1893,Z1893⟩,(R u119 Z2757 119)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4865 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u69 69),(R Z5393 u26 26),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2072,Z7198,Z2072,Z2072⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5076 u20 20) u26 26) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1320 94),(R Z5702 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2240,(R Z7486 u116 116),Z2240,Z2240⟩,Z3471⟩,⟨⟨Z625,(R Z5187 u20 20),Z625,Z625⟩,⟨(R u65 Z1701 65),Z6719,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,(R Z7828 u116 116),Z2459,Z2459⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4761 u12 12) u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,(R (R Z5326 u26 26) u27 27),Z911,Z911⟩,⟨Z1925,Z7001,Z1925,Z1925⟩,(R u119 Z2853 119)⟩,⟨⟨(R Z298 u69 69),(R Z4895 u12 12),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1125 u118 118),(R Z5414 u26 26),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2123 121),(R Z7285 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u119 Z3257 119)⟩,⟨⟨Z477,(R (R Z5095 u20 20) u27 27),Z477,Z477⟩,⟨Z1393,Z5754,Z1393,Z1393⟩,⟨Z2281,Z7652,Z2281,Z2281⟩,Z3546⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5208 u27 27),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1756,(R Z6791 u116 116),Z1756,Z1756⟩,Z2507,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4781 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,(R (R Z5357 u26 26) u100 100),Z954,Z954⟩,⟨Z1977,Z7073,Z1977,Z1977⟩,(R u119 Z2873 119)⟩,⟨⟨(R u71 Z332 71),(R (R Z4940 u26 26) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5538,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7379,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3355⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z5132 u20 20) u100 100),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5799,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7719,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3649⟩,⟨⟨(R u7 Z722 7),(R Z5253 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1802,(R Z6861 u116 116),Z1802,Z1802⟩,(R u54 Z2579 54),(R Z4014 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4801 u12 12) u27 27) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5375 u26 26),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z7141,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z364 71),Z5044,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u96 96),(R Z5672 u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2221,Z7453,Z2221,Z2221⟩,Z3425⟩,⟨⟨Z581,(R Z5158 u20 20),Z581,Z581⟩,⟨(R (R Z1604 u79 79) u96 96),Z5839,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2427,(R Z7789 u116 116),Z2427,Z2427⟩,Z3713⟩,⟨⟨Z811,Z5274,Z811,Z811⟩,⟨Z1828,Z6889,Z1828,Z1828⟩,(R u119 Z2656 119),(R Z4287 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4745 u12 12),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z892,Z5311,Z892,Z892⟩,⟨Z1899,(R Z6944 u116 116),Z1899,Z1899⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z269,(R Z4872 u12 12),Z269,Z269⟩,⟨Z1082,(R Z5398 u26 26),Z1082,Z1082⟩,⟨(R Z2079 u100 100),Z7229,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5080 u20 20) u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,Z5722,Z1378,Z1378⟩,⟨Z2244,Z7518,Z2244,Z2244⟩,Z3495⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5194 u26 26),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1712,Z6733,Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7844 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3784⟩⟩,⟨⟨⟨Z35,(R (R Z4765 u12 12) u20 20),Z35,Z35⟩,⟨Z915,(R Z5332 u26 26),Z915,Z915⟩,⟨(R u54 Z1934 54),Z7018,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u119 Z2857 119)⟩,⟨⟨(R u7 Z308 7),(R (R Z4909 u20 20) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R (R Z5448 u27 27) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,Z7298,Z2131,Z2131⟩,Z3319⟩,⟨⟨Z482,(R (R Z5099 u20 20) u27 27),Z482,Z482⟩,⟨(R (R Z1469 u30 30) u61 61),Z5768,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7671 u116 116),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3591⟩,⟨⟨(R u94 Z681 94),(R Z5217 u27 27),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1760 u100 100),Z6831,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2538 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4787 u12 12) u26 26) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z966,(R (R Z5362 u26 26) u100 100),Z966,Z966⟩,⟨(R u7 Z1990 7),Z7078,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u119 Z2877 119)⟩,⟨⟨(R u7 Z336 7),(R Z4945 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1197 32),Z5573,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2198,Z7402,Z2198,Z2198⟩,Z3373⟩,⟨⟨Z523,(R (R Z5137 u20 20) u100 100),Z523,Z523⟩,⟨(R (R u94 Z1547 94) u96 96),Z5807,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2403,(R Z7730 u116 116),Z2403,Z2403⟩,Z3661⟩,⟨⟨(R u32 Z761 32),Z5259,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1815 u100 100),(R Z6867 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4189 u26 26)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4812 u12 12) u27 27),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1049,(R Z5379 u26 26),Z1049,Z1049⟩,⟨Z2042,Z7154,Z2042,Z2042⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z5061 u20 20) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1253 57),(R Z5677 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2225,Z7461,Z2225,Z2225⟩,Z3443⟩,⟨⟨Z590,(R Z5162 u20 20),Z590,Z590⟩,⟨(R u32 Z1614 32),Z5851,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2432,Z7798,Z2432,Z2432⟩,Z3721⟩,⟨⟨(R u65 Z840 65),Z5282,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,Z6894,Z1832,Z1832⟩,(R Z2663 u116 116),(R Z4299 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4751 u12 12) u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z902,(R (R Z5317 u26 26) u27 27),Z902,Z902⟩,⟨Z1905,Z6967,Z1905,Z1905⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨Z288,(R Z4882 u12 12),Z288,Z288⟩,⟨(R u94 Z1104 94),(R Z5403 u26 26),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u57 Z2086 57),Z7243,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u60 (R Z3092 u58 58) 60) u64 64)⟩,⟨⟨Z458,(R (R Z5084 u20 20) u26 26),Z458,Z458⟩,⟨Z1385,Z5734,Z1385,Z1385⟩,⟨(R u60 Z2250 60),Z7561,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3503⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5199 u26 26),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1726,Z6760,Z1726,Z1726⟩,Z2487,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4770 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z5336 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1954,(R Z7051 u116 116),Z1954,Z1954⟩,(R u119 Z2862 119)⟩,⟨⟨(R u7 Z315 7),(R Z4915 u20 20),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5494 u27 27),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7305 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3325⟩,⟨⟨Z488,(R Z5109 u20 20),Z488,Z488⟩,⟨(R u94 Z1476 94),Z5776,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7701,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3619⟩,⟨⟨(R Z700 u110 110),Z5224,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1764 u100 100),Z6848,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2547 121),Z3881⟩⟩,⟨⟨⟨Z87,(R (R Z4791 u12 12) u26 26),Z87,Z87⟩,⟨Z999,(R Z5366 u26 26),Z999,Z999⟩,⟨(R u71 Z2010 71),Z7109,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u54 Z2894 54)⟩,⟨⟨(R u7 Z340 7),(R Z4949 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,(R Z5658 u100 100),Z1212,Z1212⟩,⟨Z2210,(R Z7421 u116 116),Z2210,Z2210⟩,Z3385⟩,⟨⟨(R Z541 u79 79),(R Z5143 u20 20),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1557 32),Z5817,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2409,(R Z7774 u116 116),Z2409,Z2409⟩,Z3689⟩,⟨⟨Z795,Z5264,Z795,Z795⟩,⟨Z1820,Z6878,Z1820,Z1820⟩,Z2623,(R Z4258 u26 26)⟩⟩,⟨⟨⟨Z184,(R (R Z4842 u12 12) u100 100),Z184,Z184⟩,⟨Z1056,(R Z5384 u26 26),Z1056,Z1056⟩,⟨Z2052,Z7167,Z2052,Z2052⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z387,(R Z5065 u20 20),Z387,Z387⟩,⟨(R u121 Z1271 121),(R Z5687 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,Z7470,Z2232,Z2232⟩,Z3449⟩,⟨⟨(R Z596 u92 92),(R Z5172 u20 20),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1666 1),Z5857,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2439,Z7808,Z2439,Z2439⟩,Z3737⟩,⟨⟨(R u65 Z849 65),Z5292,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z6898,Z1836,Z1836⟩,(R u60 Z2674 60),(R Z4342 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4756 u12 12) u20 20) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,(R (R Z5321 u26 26) u27 27),Z906,Z906⟩,⟨(R Z1920 u69 69),Z6985,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨Z293,(R Z4888 u12 12),Z293,Z293⟩,⟨(R u94 Z1113 94),(R Z5408 u26 26),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u121 Z2115 121),Z7262,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z469,(R (R (R Z5090 u20 20) u27 27) u100 100),Z469,Z469⟩,⟨(R Z1389 u92 92),Z5742,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u60 Z2259 60),(R Z7616 u116 116),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3519⟩,⟨⟨Z657,(R Z5203 u26 26),Z657,Z657⟩,⟨Z1743,Z6785,Z1743,Z1743⟩,(R (R Z2503 u110 110) u128 128),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4775 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z947,(R (R Z5353 u26 26) u100 100),Z947,Z947⟩,⟨(R Z1973 u118 118),Z7061,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u119 Z2866 119)⟩,⟨⟨(R u71 Z321 71),Z4931,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5499 u27 27),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z7348,Z2177,Z2177⟩,Z3341⟩,⟨⟨Z492,(R (R Z5128 u20 20) u100 100),Z492,Z492⟩,⟨Z1487,Z5791,Z1487,Z1487⟩,⟨Z2334,Z7707,Z2334,Z2334⟩,Z3642⟩,⟨⟨(R u7 Z714 7),(R Z5247 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z6854 u116 116),Z1788,Z1788⟩,Z2556,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4795 u12 12) u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5370 u26 26),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2018 71),Z7121,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z344 7),Z5006,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R Z5666 u100 100),Z1224,Z1224⟩,⟨Z2216,Z7439,Z2216,Z2216⟩,Z3413⟩,⟨⟨Z574,(R Z5151 u20 20),Z574,Z574⟩,⟨Z1597,Z5825,Z1597,Z1597⟩,⟨Z2420,(R Z7780 u116 116),Z2420,Z2420⟩,Z3707⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5270,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1824,Z6885,Z1824,Z1824⟩,(R Z2638 u55 55),(R Z4278 u26 26)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4859 u12 12),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1070 u69 69),(R Z5389 u26 26),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2059,Z7179,Z2059,Z2059⟩,(R u60 (R u57 Z3021 57) 60)⟩,⟨⟨(R u65 Z415 65),(R Z5070 u20 20),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5697 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z7479,Z2236,Z2236⟩,Z3456⟩,⟨⟨Z602,(R Z5180 u20 20),Z602,Z602⟩,⟨(R u65 Z1694 65),Z6713,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u79 79),Z7823,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3756⟩,⟨⟨(R u65 Z856 65),Z5298,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1842,Z6923,Z1842,Z1842⟩,(R Z2689 u20 20),Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4736 u12 12) u27 27),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5304,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1894,Z6938,Z1894,Z1894⟩,(R u119 Z2758 119)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4868 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5394 u26 26),Z1076,Z1076⟩,⟨Z2076,(R Z7200 u116 116),Z2076,Z2076⟩,(R u121 Z3056 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5077 u20 20) u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,Z5709,Z1322,Z1322⟩,⟨Z2241,Z7508,Z2241,Z2241⟩,Z3488⟩,⟨⟨Z632,(R Z5189 u20 20),Z632,Z632⟩,⟨(R u65 Z1703 65),Z6720,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,(R Z7830 u116 116),Z2463,Z2463⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4762 u12 12) u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z912,(R (R Z5328 u26 26) u100 100),Z912,Z912⟩,⟨(R u54 Z1927 54),Z7005,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u119 Z2854 119)⟩,⟨⟨(R u7 Z304 7),(R Z4898 u12 12),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5416 u26 26),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z7287,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z479,(R (R Z5096 u20 20) u27 27),Z479,Z479⟩,⟨Z1447,Z5755,Z1447,Z1447⟩,⟨(R (R Z2289 u100 100) u124 124),Z7655,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3550⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5210 u27 27) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1757,Z6794,Z1757,Z1757⟩,(R u57 Z2509 57),Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4783 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,(R (R Z5358 u26 26) u100 100),Z958,Z958⟩,⟨(R u7 Z1981 7),Z7074,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u119 Z2874 119)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4941 u26 26),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5545,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7384,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3357⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5133 u20 20) u100 100),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5802,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7723,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3651⟩,⟨⟨(R u7 Z723 7),(R Z5254 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,Z6864,Z1805,Z1805⟩,(R Z2584 u58 58),(R Z4058 u26 26)⟩⟩,⟨⟨⟨Z141,(R (R Z4807 u12 12) u27 27),Z141,Z141⟩,⟨Z1023,(R Z5376 u26 26),Z1023,Z1023⟩,⟨Z2030,Z7142,Z2030,Z2030⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z365 71),(R (R Z5057 u20 20) u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1233 u96 96),(R Z5673 u100 100),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2222,Z7457,Z2222,Z2222⟩,Z3427⟩,⟨⟨Z583,(R Z5159 u20 20),Z583,Z583⟩,⟨(R Z1605 u79 79),Z5840,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2428,Z7791,Z2428,Z2428⟩,Z3715⟩,⟨⟨(R u1 Z814 1),Z5279,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z6890,Z1829,Z1829⟩,(R u119 Z2657 119),(R Z4294 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4747 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,(R (R Z5313 u26 26) u27 27),Z894,Z894⟩,⟨Z1900,Z6950,Z1900,Z1900⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨Z270,(R Z4873 u12 12),Z270,Z270⟩,⟨(R u54 Z1086 54),(R Z5399 u26 26),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z2081 u100 100),Z7234,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3060 121)⟩,⟨⟨Z436,(R (R Z5081 u20 20) u26 26),Z436,Z436⟩,⟨Z1379,Z5726,Z1379,Z1379⟩,⟨(R u60 Z2245 60),(R Z7520 u116 116),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3498⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5196 u26 26) u100 100),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1714,Z6739,Z1714,Z1714⟩,⟨(R Z2479 u64 64),(R Z7846 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4767 u12 12) u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z916,(R Z5333 u26 26),Z916,Z916⟩,⟨(R u54 Z1936 54),(R Z7029 u116 116),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u119 Z2858 119)⟩,⟨⟨(R u7 Z309 7),(R Z4912 u20 20),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5458 u27 27),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z7299,Z2136,Z2136⟩,Z3321⟩,⟨⟨Z484,(R (R Z5101 u20 20) u27 27),Z484,Z484⟩,⟨(R (R Z1470 u30 30) u61 61),Z5769,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7674,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3593⟩,⟨⟨(R u94 Z684 94),(R Z5218 u27 27),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1761 u100 100),Z6832,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2541 121),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4788 u12 12) u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z968,(R Z5363 u26 26),Z968,Z968⟩,⟨(R u7 Z1992 7),(R Z7080 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2878⟩,⟨⟨(R u7 Z337 7),(R Z4946 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1202 32),Z5574,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2200,Z7407,Z2200,Z2200⟩,Z3375⟩,⟨⟨Z529,(R Z5138 u20 20),Z529,Z529⟩,⟨Z1553,Z5808,Z1553,Z1553⟩,⟨Z2404,Z7769,Z2404,Z2404⟩,Z3663⟩,⟨⟨(R u32 Z774 32),Z5260,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1816 u100 100),Z6874,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2611 u118 118) u122 122),(R Z4194 u27 27)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4838 u12 12) u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1050,(R Z5381 u26 26),Z1050,Z1050⟩,⟨Z2047,Z7158,Z2047,Z2047⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z369 71),(R Z5062 u20 20),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),(R Z5680 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2226,Z7463,Z2226,Z2226⟩,Z3445⟩,⟨⟨(R Z593 u92 92),(R Z5164 u20 20),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5853,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2433,Z7799,Z2433,Z2433⟩,Z3722⟩,⟨⟨(R u65 Z843 65),Z5286,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z6895,Z1833,Z1833⟩,(R u60 Z2668 60),(R Z4310 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4752 u12 12) u20 20) u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,(R (R Z5318 u26 26) u27 27),Z903,Z903⟩,⟨Z1911,Z6978,Z1911,Z1911⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨Z289,(R Z4883 u12 12),Z289,Z289⟩,⟨(R u94 Z1107 94),(R Z5404 u26 26),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u57 Z2089 57),Z7244,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3211⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5085 u20 20) u26 26),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1386,Z5738,Z1386,Z1386⟩,⟨Z2253,(R Z7562 u116 116),Z2253,Z2253⟩,Z3505⟩,⟨⟨Z652,(R Z5200 u26 26),Z652,Z652⟩,⟨Z1727,(R Z6762 u116 116),Z1727,Z1727⟩,Z2489,Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4772 u12 12) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5337 u26 26),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1957,Z7053,Z1957,Z1957⟩,(R u119 Z2863 119)⟩,⟨⟨(R u7 Z316 7),(R Z4918 u20 20),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5495 u27 27),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z7316,Z2164,Z2164⟩,Z3326⟩,⟨⟨Z489,(R Z5111 u20 20),Z489,Z489⟩,⟨(R u94 Z1478 94),Z5780,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7702,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3620⟩,⟨⟨(R u7 Z707 7),Z5229,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z6849,Z1765,Z1765⟩,(R u121 Z2548 121),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4792 u12 12) u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,(R Z5367 u26 26),Z1002,Z1002⟩,⟨(R u71 Z2012 71),Z7114,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2897⟩,⟨⟨(R u7 Z341 7),(R Z4951 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1215,(R Z5659 u100 100),Z1215,Z1215⟩,⟨Z2212,Z7430,Z2212,Z2212⟩,Z3386⟩,⟨⟨(R Z544 u79 79),(R Z5145 u20 20),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1562 32),Z5818,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2411,Z7777,Z2411,Z2411⟩,Z3690⟩,⟨⟨Z797,Z5265,Z797,Z797⟩,⟨Z1821,(R Z6879 u116 116),Z1821,Z1821⟩,(R Z2634 u55 55),(R (R Z4266 u26 26) u100 100)⟩⟩,⟨⟨⟨Z188,(R (R Z4843 u12 12) u100 100),Z188,Z188⟩,⟨Z1058,(R Z5385 u26 26),Z1058,Z1058⟩,⟨Z2053,(R Z7168 u116 116),Z2053,Z2053⟩,Z3018⟩,⟨⟨(R u1 Z389 1),(R Z5067 u20 20),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5693 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,(R Z7472 u116 116),Z2233,Z2233⟩,Z3451⟩,⟨⟨(R Z597 u92 92),(R Z5175 u20 20),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u1 Z1672 1),Z5859,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2441,(R Z7810 u116 116),Z2441,Z2441⟩,Z3750⟩,⟨⟨(R u65 Z851 65),Z5293,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z6899 u116 116),Z1837,Z1837⟩,(R u60 Z2677 60),(R Z4346 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4757 u12 12) u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R (R Z5322 u26 26) u27 27),Z908,Z908⟩,⟨(R Z1921 u69 69),Z6987,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R Z294 u69 69),(R Z4889 u12 12),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1114,(R Z5409 u26 26),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R Z7263 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨⟨Z470,(R (R Z5091 u20 20) u27 27),Z470,Z470⟩,⟨(R Z1390 u92 92),Z5744,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2269,(R Z7628 u116 116),Z2269,Z2269⟩,Z3521⟩,⟨⟨Z663,(R Z5204 u26 26),Z663,Z663⟩,⟨Z1744,Z6786,Z1744,Z1744⟩,(R (R Z2504 u110 110) u128 128),Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4776 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z948,(R (R Z5354 u26 26) u100 100),Z948,Z948⟩,⟨(R (R Z1974 u110 110) u118 118),Z7063,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u119 Z2868 119)⟩,⟨⟨(R u71 Z322 71),Z4934,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5502 u27 27),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7349,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3351⟩,⟨⟨Z493,(R (R Z5129 u20 20) u100 100),Z493,Z493⟩,⟨(R Z1499 u125 125),Z5793,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,(R Z7710 u116 116),Z2336,Z2336⟩,Z3644⟩,⟨⟨(R u7 Z716 7),(R Z5248 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1789,Z6856,Z1789,Z1789⟩,Z2560,(R (R Z3986 u12 12) u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4796 u12 12) u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1019 u116 116),(R Z5372 u26 26),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7123,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z361 71),Z5008,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1227,(R Z5667 u100 100),Z1227,Z1227⟩,⟨Z2217,Z7440,Z2217,Z2217⟩,Z3415⟩,⟨⟨Z576,(R Z5152 u20 20),Z576,Z576⟩,⟨(R (R Z1600 u79 79) u96 96),Z5828,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2423,Z7783,Z2423,Z2423⟩,Z3708⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5271,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1825,Z6886,Z1825,Z1825⟩,(R u119 Z2651 119),(R Z4282 u26 26)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4861 u12 12),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1072 u69 69),(R Z5390 u26 26),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2064,Z7184,Z2064,Z2064⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z418 65),(R Z5072 u20 20),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5698 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,(R Z7481 u116 116),Z2237,Z2237⟩,Z3458⟩,⟨⟨Z605,(R Z5182 u20 20),Z605,Z605⟩,⟨(R u65 Z1695 65),Z6715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u79 79),Z7824,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3757⟩,⟨⟨Z859,Z5299,Z859,Z859⟩,⟨Z1843,Z6924,Z1843,Z1843⟩,Z2719,Z4594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33536 ok33536)
