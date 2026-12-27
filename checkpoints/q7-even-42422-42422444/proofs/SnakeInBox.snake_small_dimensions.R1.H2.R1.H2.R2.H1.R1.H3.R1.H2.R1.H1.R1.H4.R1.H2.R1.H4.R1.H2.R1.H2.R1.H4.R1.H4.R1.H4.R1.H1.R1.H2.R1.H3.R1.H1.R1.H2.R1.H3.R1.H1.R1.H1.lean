import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 6494001601647080685604) (lf 90117)) (node (lf 2885984291) (lf 810733702887145500) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 1035926878395613236) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 1103466581033435156) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155085) (lf 3473749) (lf 7969885257028256448574) (lf 1155085)) (node (lf 102816082665643) (lf 963864884028997672) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 7896161328929044070458) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 96765278486576) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 123153356161064) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579089) (lf 15704457322) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023669) (lf 6125012663782550487052) (lf 2023669) (lf 2023669))) (node (node (lf 10671579283) (lf 15704580202) (lf 10671579283) (lf 10671579283)) (node (lf 3691421737) (lf 1035922479141126188) (lf 3691421737) (lf 3691421737)) (node (lf 15101272277) (lf 8855473100950141190230) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529118) (lf 7674611229068567592982) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1204359) (lf 3309873) (lf 6494019617145101828134) (lf 1204359)) (node (lf 55528357437477) (lf 116558702215196) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295867589) (lf 12214632502) (lf 14295867589) (lf 14295867589)) (node (lf 15504007331) (lf 1103466581167652886) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828891648401540) (lf 3375461) (lf 936857581124190278) (lf 918828891648401540)) (node (lf 33538393350187) (lf 1008906378532012072) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886871693) (lf 102262635266106) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194605) (lf 134703731294282) (lf 7584194605) (lf 7584194605))) (node (node (lf 117108525670547) (lf 98965106622504) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1008918474770874444) (lf 14430134467) (lf 14430134467)) (node (lf 2007253) (lf 7453232280287582666764) (lf 2007253) (lf 2007253))) (node (node (lf 88521223397517) (lf 116557293060180) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 819754094939258932) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 1080990361923141732) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 891795196571336726) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 7674701312056231444522) (lf 9463472261)) (node (lf 100617059360931) (lf 9371864809538799108124) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 8634031089679745056822) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 1103490771094913056) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 3506539) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 14227767336) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 139651667968076) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324271) (lf 6493992579054663139336) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10256777044238822162438) (lf 1144008871808172039) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074917) (lf 837764096744439852) (lf 4094074917) (lf 4094074917)) (node (lf 9002984002601856041108) (lf 8634040113371674230868) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 8191327223218675843084) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112411) (lf 8053882891) (lf 4228112411) (lf 4228112411)) (node (lf 12685107357) (lf 128654940913716) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 134701181263908) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 7453250302382673575962) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122439) (lf 3293515) (lf 7674737344151785357360) (lf 1122439)) (node (lf 7046766631) (lf 1008892086491807772) (lf 7046766631) (lf 7046766631)) (node (lf 118760544960648) (lf 1035927977907241014) (lf 118760544960648) (lf 118760544960648)) (node (lf 66527500755045) (lf 1103503965503078436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 3375481) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1008922871206674472) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 15033204832) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506990543024) (lf 7969786148149640167432) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14563942549) (lf 12214255627) (lf 14563942549) (lf 14563942549)) (node (lf 4228309015) (lf 918828890037256236) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571222) (lf 1035944470581657684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 892989) (lf 693636812966674454) (lf 892989) (lf 892989))) (node (node (lf 1318945) (lf 94568469331996) (lf 1318945) (lf 1318945)) (node (lf 140200551833775) (lf 9371900851529957670964) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967038111) (lf 1103472078054785036) (lf 14967038111) (lf 14967038111)) (node (lf 3293463) (lf 792721502327144480) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286727) (lf 3195179) (lf 7010528450110397169700) (lf 286727)) (node (lf 11476967587) (lf 7822239228152575868956) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1080962874669400116) (lf 15235375299) (lf 15235375299)) (node (lf 8302034753247350751392) (lf 1103473178103300116) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 81000834017446539126980612) (lf 3408215) (lf 936853183077679166) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 94566053412904) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132727140421) (lf 8855392020763685584954) (lf 51132727140421) (lf 51132727140421)) (node (lf 129758144512202) (lf 134702925938750) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688745) (lf 131948912345128) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353681) (lf 17046683768) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 693631315408535564) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 983047) (lf 1286173) (lf 1286173)) (node (lf 171527438237736) (lf 1144008871808630828) (lf 171527438237736) (lf 171527438237736)) (node (lf 14967087259) (lf 1080981566367072342) (lf 14967087259) (lf 14967087259)) (node (lf 141304358953151) (lf 792716004769005590) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597587) (lf 3473717) (lf 792724800862027814) (lf 1597587)) (node (lf 99517413499043) (lf 126454307012636) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 12214796342) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 59930430972003) (lf 1103489670912180246) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 385041) (lf 3506533) (lf 108859033976902) (lf 385041)) (node (lf 33538124898317) (lf 100063611633704) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793800333) (lf 1053944575440011322) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177963) (lf 134704133947472) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295474325) (lf 126452897726504) (lf 14295474325) (lf 14295474325)) (node (lf 12282405043) (lf 8633886968994110799916) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 112158239916108) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 7674611223571009454092) (lf 8121147495) (lf 8121147495))) (node (node (lf 6936696433977169445004) (lf 116557293224020) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844221082) (lf 7822257255745224917044) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241820701) (lf 128650914381924) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 936831193247776790) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 891806191687614506) (lf 10000375941)) (node (lf 819750800901554310) (lf 8634031075386093895708) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564253893) (lf 8265105215404137693238) (lf 14564253893) (lf 14564253893)) (node (lf 61029808136231) (lf 1103503965234642976) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 927837191354318982) (lf 3375473) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390243469) (lf 15435874344) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 126458065109076) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 6272640657369000624136) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 12080701492) (lf 14429642899) (lf 14429642899)) (node (lf 103915996995749) (lf 123156845821996) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721043) (lf 8486511196778003169364) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147481) (lf 8191075026037589147668) (lf 8121147481) (lf 8121147481))) (node (node (lf 6375858207) (lf 1080992562489983082) (lf 6375858207) (lf 6375858207)) (node (lf 851282596235411612) (lf 7822338320538517733428) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 12913153249393488019486) (lf 1103472077786349576) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162383) (lf 855768598575562778) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3457357) (lf 7674755358550294872112) (lf 1122313)) (node (lf 57727649128485) (lf 1144000075715608604) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175202411205714526218) (lf 112162668904506) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500754985) (lf 1103475378334548006) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456905) (lf 3473785) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 1080980466318344232) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473473078771728) (lf 15033368672) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974965) (lf 7969849198544423469064) (lf 974965) (lf 974965))) (node (node (lf 118757994446996) (lf 1080966172666970123) (lf 118757994446996) (lf 118757994446996)) (node (lf 65425170161687) (lf 954857685714108460) (lf 65425170161687) (lf 65425170161687)) (node (lf 1777753) (lf 1080980466855444564) (lf 1777753) (lf 1777753)) (node (lf 2105581) (lf 7010483406417541988374) (lf 2105581) (lf 2105581))) (node (node (lf 10625756950164884652048) (lf 8486276978811053899804) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1144019321196298398) (lf 1008905279289163828) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202699579551) (lf 1103486371706159116) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244315) (lf 855771897110446112) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 7010555471708161441828) (lf 286739)) (node (lf 12013854883) (lf 102265050841116) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 7822257256844736544822) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746396616225063072) (lf 1103490770289606676) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 112710479126669) (lf 3244383) (lf 104460987465790) (lf 112710479126669)) (node (lf 129205167022243) (lf 1035926877187244072) (lf 129205167022243) (lf 129205167022243)) (node (lf 100344827939109294114947140) (lf 963872582892437562) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 129207784521898) (lf 1103503967650562116) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46731190509587) (lf 963856091224653852) (lf 46731190509587) (lf 46731190509587)) (node (lf 11216124826914795094032) (lf 126451891093544) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933443) (lf 8634031101774372962380) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 720652913172807692) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 17046683659) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576115755) (lf 1053936878858616876) (lf 34638576115755) (lf 34638576115755)) (node (lf 14966939803) (lf 123153356193888) (lf 14966939803) (lf 14966939803)) (node (lf 140754603131070) (lf 7674701301061115166742) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 1409359877) (lf 3227961) (lf 7969849215037097885734) (lf 1409359877)) (node (lf 94569074278532) (lf 139648446742556) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736550504854511622) (lf 8265060179407863906358) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 59930430971973) (lf 1103489671180615706) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 647199) (lf 3424615) (lf 972891876104011856) (lf 647199)) (node (lf 90673421238059478307651620) (lf 1008908577555300392) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 116561923440716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177901) (lf 16442572904) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339626117) (lf 918828887084204043) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550856883) (lf 7527091331768779194412) (lf 12550856883) (lf 12550856883)) (node (lf 51132995510293) (lf 1035940072535146572) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800663) (lf 7453277316283856453644) (lf 8523800663) (lf 8523800663))) (node (node (lf 8117414155484147122316) (lf 123152013983755) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094124085) (lf 8855274923874838855732) (lf 4094124085) (lf 4094124085)) (node (lf 1810637) (lf 139646433427556) (lf 1810637) (lf 1810637)) (node (lf 3514795) (lf 7010483408616565243930) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 909820590197129258) (lf 13221666949)) (node (lf 26940786663461) (lf 8265105201110486532124) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564253833) (lf 9371909859828724056118) (lf 14564253833) (lf 14564253833)) (node (lf 135805189808295) (lf 1103475378200330276) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957261) (lf 3482023) (lf 5435957261) (lf 5435957261)) (node (lf 103915460010125) (lf 17046683688) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 139652204838996) (lf 14966989007) (lf 14966989007)) (node (lf 62129454063665) (lf 7969741112153366380552) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551422750854) (lf 1008905281637974068) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1098981675319574676) (lf 131952938975276) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232641372183) (lf 9371954912317672259668) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007723) (lf 7453250299084138692628) (lf 1007723) (lf 1007723))) (node (node (lf 14966595743) (lf 819740897712603164) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705567) (lf 918833288083767348) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321375) (lf 1103496267042521096) (lf 15101321375) (lf 15101321375)) (node (lf 3293455) (lf 84669778165786) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188972292462395396) (lf 3211601) (lf 936845486898937904) (lf 1188972292462395396)) (node (lf 3288670217) (lf 1053928082765594652) (lf 3288670217) (lf 3288670217)) (node (lf 129206509478091) (lf 12483067962) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642281) (lf 1103500667102363686) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14027202705) (lf 3375485) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 117654455762984) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 16107044964) (lf 15101206735) (lf 15101206735)) (node (lf 974899) (lf 74774173515784) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 9371900847131911159852) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769429) (lf 8855446079352376918102) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007261) (lf 720658410730946582) (lf 2007261) (lf 2007261))) (node (node (lf 15100813471) (lf 6715425576528734748700) (lf 15100813471) (lf 15100813471)) (node (lf 4765294659) (lf 1008905280631341108) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 909804098797781004) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 7969885240535582031904) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 7453340379872779288612) (lf 1106053)) (node (lf 8338730055520019054755) (lf 8486340029205837201436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512599404548) (lf 112162400469046) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181492323) (lf 1103500665894404116) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552835717) (lf 3408225) (lf 107759522349124) (lf 112711552835717)) (node (lf 1053944578930204834) (lf 12214255656) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323595) (lf 1008908579166224442) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742797) (lf 134703462858822) (lf 7315742797) (lf 7315742797))) (node (node (lf 10537312403) (lf 1053928083772227612) (lf 10537312403) (lf 10537312403)) (node (lf 131953275027628) (lf 1144042956669141032) (lf 131953275027628) (lf 131953275027628)) (node (lf 1745107) (lf 8486466156383682871372) (lf 1745107) (lf 1745107)) (node (lf 991349) (lf 7010501415318493364236) (lf 991349) (lf 991349))) (node (node (lf 85837127663781805736280076) (lf 112158239719435) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 100067638165556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122060556288154) (lf 1053965466160939104) (lf 122060556288154) (lf 122060556288154)) (node (lf 17249067249) (lf 7969876227838769135638) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 999890383721447462) (lf 2483134469)) (node (lf 56627600613411) (lf 8486421093999130017820) (lf 56627600613411) (lf 56627600613411)) (node (lf 15503777987) (lf 7896161326730020814902) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280612) (lf 1103472079396962336) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1433745) (lf 3359083) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 1080966172666970152) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 126457528238156) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574827) (lf 7969687068957837836296) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822230220957683957892) (lf 1035922479140667399) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 102266124582956) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726246480931749908) (lf 1080976068808933452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 909804097522712588) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846487) (lf 128649974808587) (lf 2214846487) (lf 2214846487)) (node (lf 4094074909) (lf 117659824472116) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 1080992561483350122) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 7453232287984164061210) (lf 3227913) (lf 3227913)))) (node (node (node (lf 73735) (lf 3342663) (lf 7305766433879904206896) (lf 73735)) (node (lf 3288670247) (lf 9371909845535072895004) (lf 3288670247) (lf 3288670247)) (node (lf 14564335753) (lf 1053942375477182518) (lf 14564335753) (lf 14564335753)) (node (lf 1108012517094375590) (lf 1103492970386636836) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288604689) (lf 3473779) (lf 3288604689) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 1035940071326973992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 999913480378728646) (lf 128657222615126) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 132507057660081) (lf 7453250292487068925960) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805764233) (lf 98965107179572) (lf 10805764233) (lf 10805764233)) (node (lf 1499191) (lf 918828888695078956) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 116556286427220) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007677) (lf 8191291198819703324692) (lf 1007677) (lf 1007677))) (node (node (lf 12819095703) (lf 1008892084880736284) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 8486457135990288580660) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202833862863) (lf 134699302109192) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277077) (lf 7453250305681208459296) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106507) (lf 3342673) (lf 96764406071344) (lf 106507)) (node (lf 1400875) (lf 819749693805658152) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 12483231802) (lf 13893198019) (lf 13893198019)) (node (lf 61030211084387) (lf 1103489672254357546) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 1144031961552699432) (lf 11879702695) (lf 11879702695)) (node (lf 16174948557) (lf 131956831289446) (lf 16174948557) (lf 16174948557)) (node (lf 811091) (lf 6051207673089068548108) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 1106020) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220161174) (lf 963864886311043116) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272279) (lf 1080981565830103126) (lf 15101272279) (lf 15101272279)) (node (lf 1810621) (lf 7969741119849947774998) (lf 1810621) (lf 1810621))) (node (node (lf 15100813457) (lf 8264952078723155656732) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 1080962874132430900) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738600517712) (lf 134699570495500) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 936836690805915680) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 7453232293481722200100) (lf 155653)) (node (lf 2886000675) (lf 6863008536317934354460) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 8855491096656953032756) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490593) (lf 1103469879568367636) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 42333143932933) (lf 3490133) (lf 891817186803892286) (lf 42333143932933)) (node (lf 129204361732267) (lf 1008900880973791272) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 8265096210403906191418) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288167125515646877738) (lf 1103489673596534846) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (node (lf 855780697969082534) (lf 1144037459110920232) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16175079633) (lf 139653681234026) (lf 16175079633) (lf 16175079633)) (node (lf 2007267) (lf 6272586616372495335436) (lf 2007267) (lf 2007267))) (node (node (lf 12550660251) (lf 15704342539) (lf 12550660251) (lf 12550660251)) (node (lf 8120623157) (lf 1053936877919043628) (lf 8120623157) (lf 8120623157)) (node (lf 1777877) (lf 1035945570093285462) (lf 1777877) (lf 1777877)) (node (lf 14093884496544902529086) (lf 765694407004733462) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335431) (lf 3375413) (lf 7969759143044550311974) (lf 1335431)) (node (lf 55528894308389) (lf 117658213859356) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758931077) (lf 126456051843126) (lf 13758931077) (lf 13758931077)) (node (lf 15772442819) (lf 1103469879702585366) (lf 15772442819) (lf 15772442819))) (node (node (lf 918828892453732493) (lf 3391845) (lf 936857581526843462) (lf 918828892453732493)) (node (lf 26941055131661) (lf 100062269456424) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1144016568390025274) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 1103500669920936016) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136283283) (lf 1105960) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 7822230229749414133804) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1035940071327170636) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 7969741114352389636108) (lf 2007221) (lf 2007221))) (node (node (lf 86322065875085) (lf 1053958870097805396) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 8633895980591412068404) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 126451891093604) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 7969903249436533407766) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3277119) (lf 7969849217236121141290) (lf 10000343173)) (node (lf 127005338427555) (lf 8265096193911231774748) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 8855392018564662329398) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616135) (lf 1103492970118201376) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433759) (lf 3539307) (lf 1433759) (lf 1433759)) (node (lf 130303739125925) (lf 14362001448) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 117661971955796) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 7453223270889304653832) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10256777044239291965446) (lf 1144008871808172043) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074901) (lf 112161729380396) (lf 4094074901) (lf 4094074901)) (node (lf 9003002017000365523092) (lf 8855401042256591503444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 972854492306014220) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 139647037456484) (lf 6375596059) (lf 6375596059)) (node (lf 12685058221) (lf 131953475846196) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001999) (lf 1103463281693196296) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195149) (lf 7674638252865355120666) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3342667) (lf 7969885249331675054128) (lf 1237127)) (node (lf 57727112241161) (lf 1053928081826021404) (lf 57727112241161) (lf 57727112241161)) (node (lf 118761216065672) (lf 8855491097756464660534) (lf 118761216065672) (lf 118761216065672)) (node (lf 57731273498665) (lf 134701181108260) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456909) (lf 3408249) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 116554944118824) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418129) (lf 126458870415456) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011597390000) (lf 792708308187611144) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14563844233) (lf 12483354682) (lf 14563844233) (lf 14563844233)) (node (lf 3691307031) (lf 9371864818334892130348) (lf 3691307031) (lf 3691307031)) (node (lf 9076770979996205891734) (lf 8855491114249139077204) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 761917) (lf 693636813369327638) (lf 761917) (lf 761917))) (node (node (lf 53328528793629) (lf 7527046286976412385308) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551833759) (lf 8265105214304626065460) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587343) (lf 1103473177566429196) (lf 17114587343) (lf 17114587343)) (node (lf 3326231) (lf 792721502729797664) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 7453250307880231714852) (lf 155659)) (node (lf 12013838499) (lf 8264961085922410414108) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1144013269855305780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191840) (lf 1103475377126588436) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 86321394720901) (lf 3424599) (lf 936853183480332350) (lf 86321394720901)) (node (lf 102816082649251) (lf 12080021544) (lf 102816082649251) (lf 102816082649251)) (node (lf 59928820162629) (lf 954865383637680186) (lf 59928820162629) (lf 59928820162629)) (node (lf 129758144512170) (lf 1103490773510832196) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 14161240211) (lf 774704900767711243) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 8053882920) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609906966672) (lf 8265096220299510841420) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023635) (lf 693631315811188748) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 1106040) (lf 18143888236565) (lf 18143888236565)) (node (lf 171531867439156) (lf 8855473077860397006892) (lf 171531867439156) (lf 171531867439156)) (node (lf 14832722075) (lf 1035951066443448416) (lf 14832722075) (lf 14832722075)) (node (lf 141304358756543) (lf 792716005171658774) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597603) (lf 3506485) (lf 792724801264680998) (lf 1597603)) (node (lf 99517413499013) (lf 128653330300956) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 139650191573046) (lf 1630279) (lf 1630279)) (node (lf 57731139264581) (lf 134700241584150) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 647185) (lf 3539301) (lf 8191327257303536304202) (lf 647185)) (node (lf 33538393350181) (lf 12482723880) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 9371999934020294885434) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 1103503968992739416) (lf 15906726093) (lf 15906726093))) (node (node (lf 12147925125) (lf 819749693805658123) (lf 12147925125) (lf 12147925125)) (node (lf 12550840499) (lf 810742498980167724) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369477) (lf 1144026463994675276) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 8191120057635816423436) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117288054694580748428) (lf 1008923973335646294) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855787295844155546) (lf 8264979113515059462196) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241755165) (lf 1144042956669141092) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 972859989864153110) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 7674755355251759988778) (lf 11074117765)) (node (lf 1035923583015338118) (lf 8855392004271011168284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13356277897) (lf 963870382527004726) (lf 13356277897) (lf 13356277897)) (node (lf 108203214782563847118798918) (lf 134700912672800) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140957193) (lf 3408241) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577765) (lf 15704342568) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 128657088397396) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913489) (lf 6494001586253917896712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282224791) (lf 12080021515) (lf 12282224791) (lf 12282224791)) (node (lf 99517816152213) (lf 11543543852) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 8634085149367948017748) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032793) (lf 7453223277486374420500) (lf 8121032793) (lf 8121032793))) (node (node (lf 10805829787) (lf 1080992560946429963) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 8265060178308352278580) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1103473177297993736) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 891797395594592282) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740061023700435124228) (lf 3490125) (lf 7969930285327948841008) (lf 9740061023700435124228)) (node (lf 2751766537) (lf 8634112140179386712092) (lf 2751766537) (lf 2751766537)) (node (lf 99740291179273090748661770) (lf 116560715481146) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 1103489671985922086) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14026940553) (lf 3506553) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 116556286296104) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 139653010145376) (lf 14027448525) (lf 14027448525)) (node (lf 1007735) (lf 855758702970912776) (lf 1007735) (lf 1007735))) (node (node (lf 118757323341960) (lf 13690830859) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015642841255) (lf 8486457131592242069548) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 1144030862041350228) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105565) (lf 7231844335302459260950) (lf 2105565) (lf 2105565))) (node (node (lf 1297089471455674384) (lf 8633850931400998748188) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1144019321196232862) (lf 8486511179185817124916) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9371954918370892693662) (lf 1103489670241091596) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3375389) (lf 7674728328156437577760) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548883) (lf 3375405) (lf 7453277329477995986980) (lf 548883)) (node (lf 15235080355) (lf 7822257242551085383708) (lf 15235080355) (lf 15235080355)) (node (lf 46734412128261) (lf 8264979114614571089974) (lf 46734412128261) (lf 46734412128261)) (node (lf 1859683) (lf 1103492969312894996) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 3277151) (lf 8191291225207982391364) (lf 112711552868493)) (node (lf 837765199746654370) (lf 1080962874132037672) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 100344827939109294114947084) (lf 9371909862027747311674) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 134703328591940) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 1008892087498440732) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 1144040757645852712) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 8855392030659290234956) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 6125057699778824273932) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477269) (lf 112156897542155) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576050203) (lf 9371999926323713490988) (lf 34638576050203) (lf 34638576050203)) (node (lf 14161633435) (lf 1144037459110953056) (lf 14161633435) (lf 14161633435)) (node (lf 1153061708849987774) (lf 7969849206241004863510) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 855775195645329446) (lf 2483101701)) (node (lf 98967120789636) (lf 7822338307344378200092) (lf 98967120789636) (lf 98967120789636)) (node (lf 98531217821735768159698950) (lf 918834386253217846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139018789) (lf 1103496268250480666) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370723245044590002182) (lf 3457383) (lf 118754638626904) (lf 81605370723245044590002182)) (node (lf 90673421238059478307651596) (lf 102261292744744) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 117661435084876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 6051162634893771505672) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670533) (lf 954857684640038923) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 7822239236948668891180) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 8855491109851092566092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 792710507210866700) (lf 8523800631) (lf 8523800631))) (node (node (lf 8117414157133615890572) (lf 1053965467167572064) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094124077) (lf 837768494790950964) (lf 4094124077) (lf 4094124077)) (node (lf 1810589) (lf 1053968764695822438) (lf 1810589) (lf 1810589)) (node (lf 3383707) (lf 720660609754202138) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 972870984980430890) (lf 13221798021)) (node (lf 2751782949) (lf 8486466129995403804700) (lf 2751782949) (lf 2751782949)) (node (lf 14564335813) (lf 1008906378800791606) (lf 14564335813) (lf 14564335813)) (node (lf 135255434215622) (lf 1103486373316771876) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 2214731785) (lf 3359091) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 954875276826345512) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 123159664394326) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510992464) (lf 747672311913824264) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805764245) (lf 98965107015732) (lf 10805764245) (lf 10805764245)) (node (lf 1098977826827436180) (lf 11543707692) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 1035944469373681748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007675) (lf 7010555462912068419604) (lf 1007675) (lf 1007675))) (node (node (lf 10671579287) (lf 10469310492) (lf 10671579287) (lf 10671579287)) (node (lf 69823216672799) (lf 7896161325630509187124) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025162959) (lf 1103500665089097736) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326223) (lf 7453223284083444187168) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188972292932182022) (lf 3244369) (lf 972874283515314224) (lf 1188972292932182022)) (node (lf 7046832169) (lf 9371999917527620468764) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 126456320278586) (lf 13758980291) (lf 13758980291)) (node (lf 13282196226605860044900) (lf 134701315325990) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 1035945568885194792) (lf 7449468967) (lf 7449468967)) (node (lf 16174948559) (lf 983140) (lf 16174948559) (lf 16174948559)) (node (lf 1007715) (lf 6124985642184786214924) (lf 1007715) (lf 1007715))) (node (node (lf 10404098780955983101962) (lf 14362001419) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135801968320663) (lf 8265105209906579554348) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1008923972329013334) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007229) (lf 720658411133599766) (lf 2007229) (lf 2007229))) (node (node (lf 10805813393) (lf 98966515908636) (lf 10805813393) (lf 10805813393)) (node (lf 5033730115) (lf 9371954894725486215220) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1103496267310956556) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178785) (lf 891800694129475616) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 7969849213937586257956) (lf 1204357)) (node (lf 1351717) (lf 8633913981795782049820) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 116560447045686) (lf 13758931139) (lf 13758931139)) (node (lf 6913024035) (lf 1103503964429336596) (lf 6913024035) (lf 6913024035))) (node (node (lf 112711552966797) (lf 3440993) (lf 7969903275824812474438) (lf 112711552966797)) (node (lf 1053944579064422562) (lf 918834384642424872) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912724082829) (lf 1035930175722520634) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742765) (lf 1103496271471706186) (lf 7315742765) (lf 7315742765))) (node (node (lf 12147925139) (lf 1053928081825431563) (lf 12147925139) (lf 12147925139)) (node (lf 1080961229026328720) (lf 131949449314344) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 963882478497087564) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 7453223273088327909388) (lf 958565) (lf 958565))) (node (node (lf 85837127663780156267462668) (lf 963886877550231636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178115550791936065562) (lf 7527091336166825705524) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 120960373571738) (lf 9371999954911015813216) (lf 120960373571738) (lf 120960373571738)) (node (lf 17249067233) (lf 882787997316579350) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 91266847932454) (lf 4630618117)) (node (lf 56628540153895) (lf 8633995046589074866204) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430101703) (lf 8265096208204882935862) (lf 14430101703) (lf 14430101703)) (node (lf 107598678058756990325784612) (lf 1103473178908606496) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1695889) (lf 3391851) (lf 1695889) (lf 1695889)) (node (lf 103915728511147) (lf 102262634922024) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465223) (lf 128656551526476) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574823) (lf 7969714090555602108424) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237015) (lf 1053936877918584843) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 837764095402262572) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 1144026463994839116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783975) (lf 909804097925365772) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128799) (lf 131950455947364) (lf 4228128799) (lf 4228128799)) (node (lf 4094009373) (lf 123157382692916) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 9372026982006338224234) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 7969741122048971030554) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3162443) (lf 7674701315354766327856) (lf 188423)) (node (lf 26940786663433) (lf 1008892085149630492) (lf 26940786663433) (lf 26940786663433)) (node (lf 118761216065732) (lf 1080963973644058678) (lf 118761216065732) (lf 118761216065732)) (node (lf 135255433986214) (lf 909817292937314340) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 5436088337) (lf 3506547) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486540) (lf 1080976068271767592) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 131955757547606) (lf 1712209) (lf 1712209)) (node (lf 141303419117745) (lf 7969759126551875895304) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14563942551) (lf 1144013270459334708) (lf 14563942551) (lf 14563942551)) (node (lf 4228309043) (lf 8486421102795223040044) (lf 4228309043) (lf 4228309043)) (node (lf 122609976533143) (lf 1144030862041186388) (lf 122609976533143) (lf 122609976533143)) (node (lf 958557) (lf 936830093736149012) (lf 958557) (lf 958557))) (node (node (lf 14966579351) (lf 85768618180636) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866551) (lf 8634031088580233429044) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862815) (lf 1103463281961631756) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162391) (lf 7305703374689027883040) (lf 3162391) (lf 3162391)))) (node (node (node (lf 221195) (lf 3375445) (lf 7969876249829001691198) (lf 221195)) (node (lf 58827831877675) (lf 11543085096) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772278987) (lf 139650460008506) (lf 15772278987) (lf 15772278987)) (node (lf 61030076604459) (lf 1103492970789290026) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 123152013983784) (lf 12819243183) (lf 12819243183)) (node (lf 14027432081) (lf 15436021862) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 6272568601973985820684) (lf 811059) (lf 811059))) (node (node (lf 10537361555) (lf 819211) (lf 10537361555) (lf 10537361555)) (node (lf 1107986125593821334) (lf 8634085127377715462188) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272279) (lf 117655798054998) (lf 15101272279) (lf 15101272279)) (node (lf 1153055660864929980) (lf 747680008495218710) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1008894837821505680) (lf 810733701544968220) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624713411) (lf 98964100382772) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517664) (lf 76974069186572) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227941) (lf 972865487422292000) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 7969741127546529169444) (lf 286725)) (node (lf 3422904355) (lf 100066027552796) (lf 3422904355) (lf 3422904355)) (node (lf 15235342531) (lf 1053941276905127988) (lf 15235342531) (lf 15235342531)) (node (lf 141302345375905) (lf 720657312494387220) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 42334217805837) (lf 3539285) (lf 7969903271426765963326) (lf 42334217805837)) (node (lf 102815948431523) (lf 94564711235624) (lf 102815948431523) (lf 102815948431523)) (node (lf 51132727140427) (lf 954865382295502906) (lf 51132727140427) (lf 51132727140427)) (node (lf 130307900137643) (lf 1103496270666399806) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 126450683117608) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 16107110512) (lf 15101206673) (lf 15101206673)) (node (lf 2007251) (lf 7305604284502109274124) (lf 2007251) (lf 2007251))) (node (node (lf 12550627475) (lf 16107233392) (lf 12550627475) (lf 12550627475)) (node (lf 8120623145) (lf 1080958476085919788) (lf 8120623145) (lf 8120623145)) (node (lf 1843417) (lf 9371981935014948159574) (lf 1843417) (lf 1843417)) (node (lf 14093884496544902398014) (lf 7305703369191469744150) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597575) (lf 3391797) (lf 7453277330577507614758) (lf 1597575)) (node (lf 55528894341157) (lf 123155772080156) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295801989) (lf 128655075131446) (lf 14295801989) (lf 14295801989)) (node (lf 15772442787) (lf 1103472078725873686) (lf 15772442787) (lf 15772442787))) (node (node (lf 918828892453707908) (lf 3424613) (lf 972886378143219782) (lf 918828892453707908)) (node (lf 33538124898341) (lf 1035927976698888232) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301325) (lf 1035930176930496570) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 1103503968455868496) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537312389) (lf 327691) (lf 10537312389) (lf 10537312389)) (node (lf 3959857203) (lf 7896017206044386557996) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 1053954470105088076) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 7231889365801174908940) (lf 2023543) (lf 2023543))) (node (node (lf 88521223348365) (lf 1053958868151468043) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 819754096281436212) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 1144040757645852772) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 909809595080851478) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3309887) (lf 855777395071238186) (lf 11074084997)) (node (lf 127005875298467) (lf 954848889621086236) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 954863184614424630) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616103) (lf 1103496268653133856) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (node (lf 103915460059277) (lf 15033172008) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 123159530176596) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 7969732104954111623176) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546515) (lf 819754097288069172) (lf 10671546515) (lf 10671546515)) (node (lf 3557072917) (lf 116559775957036) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834291348) (lf 963886876543598676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577650871) (lf 76973196771340) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112407) (lf 139646433263627) (lf 4228112407) (lf 4228112407)) (node (lf 12685058205) (lf 12080578612) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701911) (lf 1103464381204840456) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 792718203792261146) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3375437) (lf 891809490222497840) (lf 1368199)) (node (lf 3288670245) (lf 1080949679992897564) (lf 3288670245) (lf 3288670245)) (node (lf 118761216049288) (lf 1080963974181027894) (lf 118761216049288) (lf 118761216049288)) (node (lf 66528037642343) (lf 90168208719908) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940557) (lf 3424633) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 1035944469373550632) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 128657893703776) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140753663295664) (lf 792708308590264328) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 87970997764232) (lf 12482723851) (lf 87970997764232) (lf 87970997764232)) (node (lf 7986405415) (lf 7896161321232462676012) (lf 7986405415) (lf 7986405415)) (node (lf 9076798002144061472918) (lf 1053958869091172436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020074998952721350716) (lf 6272613643467817746454) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 53328528777233) (lf 7822194192156302082076) (lf 53328528777233) (lf 53328528777233)) (node (lf 860289795624386718) (lf 8634040095779488186420) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 17114587295) (lf 1103475376589717516) (lf 17114587295) (lf 17114587295)) (node (lf 3162395) (lf 7305766425083811184672) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3260715) (lf 8191120070829955956772) (lf 286731)) (node (lf 15235063971) (lf 819740900799725596) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 102266795671606) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 1103486372243030036) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 112709673787525) (lf 3490135) (lf 972881980096708670) (lf 112709673787525)) (node (lf 129204361715875) (lf 954862082686615592) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388872717) (lf 9371900854828492554298) (lf 44535388872717) (lf 44535388872717)) (node (lf 129758144315562) (lf 1103496271069052996) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 7748434236364146507923) (lf 10470088732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494582086001678942224) (lf 139646433263656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 954875277900152908) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 6272613637970259607564) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 983051) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 1035922480349102124) (lf 1531963) (lf 1531963)) (node (lf 14967005387) (lf 1053965465221365856) (lf 14967005387) (lf 14967005387)) (node (lf 140204310257855) (lf 7305766419586253045782) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 873787397950718084) (lf 3522869) (lf 7231979452087373643814) (lf 873787397950718084)) (node (lf 810742502000967812) (lf 131951865233436) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027664488512300269574) (lf 7822338321638029361206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 59930162520133) (lf 1103469879971020826) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 253963) (lf 3359079) (lf 972888577569128522) (lf 253963)) (node (lf 26941055082509) (lf 918836583665713192) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1080966173204283450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 134704670769240) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408773) (lf 837764092583575563) (lf 14295408773) (lf 14295408773)) (node (lf 12148170915) (lf 9371756731943835041836) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 8634112166567665778764) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 765688909446594572) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414157133615939732) (lf 117656804851798) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846779546229620890) (lf 837768493448773684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843421) (lf 131949449314404) (lf 1843421) (lf 1843421)) (node (lf 3449251) (lf 972859990266806294) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 7969903260431649685546) (lf 13221601413)) (node (lf 1035927981061849222) (lf 954848890963263516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335815) (lf 8486466144289054965814) (lf 14564335815) (lf 14564335815)) (node (lf 108203214782563847118798886) (lf 134700912721952) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 3441009) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511117) (lf 16107044904) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 131955623329876) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 7010510420318724866056) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429708439) (lf 954862086109429812) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 126455380754476) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 8855446078252865290324) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164312) (lf 7010510426915794632724) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805829783) (lf 128650914381835) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705591) (lf 918833286741590068) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321423) (lf 1103489669972656136) (lf 15101321423) (lf 15101321423)) (node (lf 3244303) (lf 936833391868379162) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188959098322862084) (lf 3539277) (lf 8191291214212866113584) (lf 1188959098322862084)) (node (lf 7046766629) (lf 1035913684256079900) (lf 7046766629) (lf 7046766629)) (node (lf 12175328513094792527882) (lf 117660227125306) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129454227497) (lf 1103490771497566246) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 1144030862041055272) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 15435874404) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 7969930263337716285448) (lf 974947) (lf 974947))) (node (node (lf 118757994446984) (lf 14228185172) (lf 118757994446984) (lf 118757994446984)) (node (lf 100617327796375) (lf 8634031084182186917932) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 1008923970986836054) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105533) (lf 7305631311597431685142) (lf 2105533) (lf 2105533))) (node (node (lf 10805829789) (lf 774704905868115996) (lf 10805829789) (lf 10805829789)) (node (lf 1144019320927797406) (lf 8634085131775761973300) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843297) (lf 1103490769752735756) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 7969876233336327274528) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3391789) (lf 7969786163542802956324) (lf 548899)) (node (lf 12013887651) (lf 8264979100320919928860) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150469) (lf 837769592960401462) (lf 55530505150469) (lf 55530505150469)) (node (lf 6913040483) (lf 1103496267847827476) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293049477) (lf 3293535) (lf 8191327254005001420868) (lf 95118293049477)) (node (lf 1053937981860438178) (lf 98964099989544) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 100344827939107644646129676) (lf 1008908577824047162) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194667) (lf 134703328641092) (lf 7584194667) (lf 7584194667))) (node (node (lf 10182836931262867980292) (lf 85770967482396) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833297) (lf 1080992560946429992) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151123) (lf 954875279242330188) (lf 5839151123) (lf 5839151123)) (node (lf 1108019663920054450) (lf 6272631652368769122316) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 33537050976269) (lf 1053954470104891403) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 1080958476622889004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122060556353738) (lf 1035951067651424352) (lf 122060556353738) (lf 122060556353738)) (node (lf 140754602934462) (lf 855766399552307222) (lf 140754602934462) (lf 140754602934462)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 7969930279830390702118) (lf 4630585349)) (node (lf 810742502000967812) (lf 8265060165114212745244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893165251) (lf 8486421108292781178934) (lf 13893165251) (lf 13893165251)) (node (lf 59930162274341) (lf 1103500666297057306) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1187975) (lf 3228009) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 1035930175722176552) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 123158993305676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218401956012) (lf 7969624018563054534664) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136348821) (lf 1008900880973791243) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 819749696892747820) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1053954471044661324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798679) (lf 7231979437793722482700) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 1053965465221333003) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 112162266251316) (lf 4094124061) (lf 4094124061)) (node (lf 15101305045) (lf 1080990362460094566) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 6272631660065350516762) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 972870985383084074) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 8634040082585348653084) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027366537) (lf 1008906380142968886) (lf 14027366537) (lf 14027366537)) (node (lf 135255434215590) (lf 1103489671851704356) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 3288473609) (lf 3391859) (lf 3288473609) (lf 3288473609)) (node (lf 6936768500368374268044) (lf 963882476215304232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 14362116182) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510992432) (lf 747672312316477448) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10134659209) (lf 1053941277911760948) (lf 10134659209) (lf 10134659209)) (node (lf 9002857884217955877012) (lf 139649520484396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 1053958868151599188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007725) (lf 7674638249566820237332) (lf 1007725) (lf 1007725))) (node (node (lf 12819095707) (lf 918820090991149084) (lf 12819095707) (lf 12819095707)) (node (lf 11732412989545260630046) (lf 8265096207105371308084) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202833862871) (lf 1103503963624030216) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195157) (lf 7453232291282698944544) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122437) (lf 3260753) (lf 972874283917967408) (lf 1122437)) (node (lf 57727649128457) (lf 1080949680529866780) (lf 57727649128457) (lf 57727649128457)) (node (lf 129206375243971) (lf 128655343566906) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282196226605860044840) (lf 91267720347686) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 1080981565829988392) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353743) (lf 17046683748) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007699) (lf 6272559594774731063308) (lf 1007699) (lf 1007699))) (node (node (lf 102815008792731) (lf 15033491552) (lf 102815008792731) (lf 102815008792731)) (node (lf 855784546461073558) (lf 963864884968865836) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564384981) (lf 1035945568885309526) (lf 14564384981) (lf 14564384981)) (node (lf 1941725) (lf 6272631657866327261206) (lf 1941725) (lf 1941725))) (node (node (lf 15100813469) (lf 7527082315773431414812) (lf 15100813469) (lf 15100813469)) (node (lf 5033746499) (lf 1035926877187637300) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 1103500665357533196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 7969903254934091546656) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 855774096133701668) (lf 1335429)) (node (lf 55528894275619) (lf 837755300651417628) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295802051) (lf 117659958689846) (lf 14295802051) (lf 14295802051)) (node (lf 15772475619) (lf 999880489391865876) (lf 15772475619) (lf 15772475619))) (node (node (lf 774704907479523460) (lf 3490145) (lf 909835983359918150) (lf 774704907479523460)) (node (lf 1417261) (lf 954863182198259752) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1053944574500438074) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194661) (lf 1103503968053215306) (lf 7584194661) (lf 7584194661))) (node (node (lf 14295408787) (lf 1080949679992307723) (lf 14295408787) (lf 14295408787)) (node (lf 131953275027600) (lf 1144046255204073512) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916691) (lf 1008918473428697164) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 738667311682322444) (lf 958549) (lf 958549))) (node (node (lf 85837127663781805736230924) (lf 1008922873824018516) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105016045559963) (lf 7822239241346715402292) (lf 105016045559963) (lf 105016045559963)) (node (lf 122059885199514) (lf 1080987063925211232) (lf 122059885199514) (lf 122059885199514)) (node (lf 17248952545) (lf 7674737329858134196246) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 7010555475006696325162) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 8855355975473992138780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503843527) (lf 954863183272247350) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076771388835266596) (lf 1103475377931894816) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1302663) (lf 3441003) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 1144016568389681192) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 131955086458956) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 6125057697579801018376) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10256632915856606773254) (lf 1080958476085461003) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187621) (lf 8486340038001930223660) (lf 3557187621) (lf 3557187621)) (node (lf 9003002018649834406084) (lf 963886875201421396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783959) (lf 7969930265536739541004) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612447) (lf 131948912345099) (lf 6375612447) (lf 6375612447)) (node (lf 12685107381) (lf 12080414772) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 1144042956669255786) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 6494019610548032061466) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3195211) (lf 7969849220534656024624) (lf 319495)) (node (lf 57727649128487) (lf 8486511165991677591580) (lf 57727649128487) (lf 57727649128487)) (node (lf 972891882010476680) (lf 100063612010550) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1108012517094375590) (lf 1103496268921569316) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5436219409) (lf 3539315) (lf 5436219409) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 112158239719464) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 14362280022) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753663525072) (lf 7010555456314998652936) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 14563860617) (lf 12214255623) (lf 14563860617) (lf 14563860617)) (node (lf 3691405335) (lf 8633995055385167888428) (lf 3691405335) (lf 3691405335)) (node (lf 9076798002144061571270) (lf 8634112170965712289876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958525) (lf 5903651740395191353366) (lf 958525) (lf 958525))) (node (node (lf 14966841503) (lf 1035913683047612444) (lf 14966841503) (lf 14966841503)) (node (lf 140200551866543) (lf 8855392017465150701620) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967038159) (lf 1103466580496564236) (lf 14967038159) (lf 14967038159)) (node (lf 3227927) (lf 7674638256163890004000) (lf 3227927) (lf 3227927)))) (node (node (node (lf 352267) (lf 3391829) (lf 882809987549134910) (lf 352267)) (node (lf 90067113590792198824411146) (lf 918828887084204072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772246211) (lf 8633995063081749282874) (lf 15772246211) (lf 15772246211)) (node (lf 109412288176133265261609034) (lf 1103496269324222506) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 1035951066443415592) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353741) (lf 139653412798566) (lf 132506252353741) (lf 132506252353741)) (node (lf 679987) (lf 6493929530858903093260) (lf 679987) (lf 679987))) (node (node (lf 12550643867) (lf 15436144742) (lf 12550643867) (lf 12550643867)) (node (lf 1107989974220062870) (lf 1008900882584829996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777879) (lf 1144031961552814166) (lf 1777879) (lf 1777879)) (node (lf 2089087) (lf 6494019608349008805910) (lf 2089087) (lf 2089087))) (node (node (lf 1335331) (lf 8633886960198017777692) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1144013269855141940) (lf 14161584323) (lf 14161584323)) (node (lf 12986944727638820388896) (lf 134699570544652) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260709) (lf 972865487824945184) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 747687705076613156) (lf 548869)) (node (lf 11208532131) (lf 7527091322972686172188) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 9371999930721760002100) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397716005191888) (lf 1103472078591655956) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 7969930293024530235454) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 1053936877918584872) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 8634031091878768312378) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 1103500668712976446) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 128649974808616) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 139654083887216) (lf 16174948497) (lf 16174948497)) (node (lf 2007219) (lf 7453178237092054122508) (lf 2007219) (lf 2007219))) (node (node (lf 837756402579759250) (lf 16107044875) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120606761) (lf 94566053871660) (lf 8120606761) (lf 8120606761)) (node (lf 14967087307) (lf 1053959968602800214) (lf 14967087307) (lf 14967087307)) (node (lf 14093884496544365527102) (lf 7674638250666331865110) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335443) (lf 3424565) (lf 7969786164642314584102) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 10469802012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 131953610063926) (lf 117111747289221) (lf 117111747289221)) (node (lf 1053968771877191842) (lf 1103486372377247766) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 139275) (lf 3457381) (lf 972886378545872966) (lf 139275)) (node (lf 24741897609229) (lf 1053942375476805672) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 8855491099955487916090) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 134704133898320) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147990677) (lf 6711214091) (lf 12147990677) (lf 12147990677)) (node (lf 3959873587) (lf 810742497637990444) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 1080976068271964236) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 7453250294686092181516) (lf 8523817079) (lf 8523817079))) (node (node (lf 103914654638221) (lf 1080980466318344203) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844221098) (lf 102266661453876) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241820749) (lf 1080992560946430052) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 936831192845123606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 7969885246033140170794) (lf 13221568645)) (node (lf 127005875364007) (lf 8486457122796149047324) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027382981) (lf 9371900852629469298742) (lf 14027382981) (lf 14027382981)) (node (lf 57731273252903) (lf 1103500666699710496) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 3309935) (lf 1695919) (lf 1695919)) (node (lf 130303739125901) (lf 819240) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 14227898452) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332299202606) (lf 738665112659066888) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12282159251) (lf 12080021511) (lf 12282159251) (lf 12282159251)) (node (lf 93091568025196665124454420) (lf 117659287601196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1008922871475208276) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 7674566191972782178324) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 6375596055) (lf 1053968765702455398) (lf 6375596055) (lf 6375596055)) (node (lf 12684992669) (lf 139650057355316) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701903) (lf 1103469878763061256) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293453) (lf 7969849208440028119066) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3440973) (lf 891809490625151024) (lf 1630343)) (node (lf 26940786647049) (lf 85769960849436) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1144014369366933558) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 134701181157412) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10805715081) (lf 3449251) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 1053958868151468072) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540220432) (lf 131956428636256) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1153054011597390000) (lf 7231979435594699227144) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 972865490509791368) (lf 102261292744715) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 34638307680279) (lf 8265096202707324796972) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798001593970114710) (lf 9371999948313946046548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105589) (lf 6493974572352735019030) (lf 2105589) (lf 2105589))) (node (node (lf 1297054836638056464) (lf 774704904525938716) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1144019321196298414) (lf 963869284357554228) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202699579599) (lf 765688910721662988) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195163) (lf 7969849211738563002400) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548875) (lf 3309867) (lf 765702103586127908) (lf 548875)) (node (lf 11476983971) (lf 819740902141902876) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128323) (lf 7527109351664846848054) (lf 46734412128323) (lf 46734412128323)) (node (lf 9445746397715736690848) (lf 1103489670777962516) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 95118293082253) (lf 3211615) (lf 972881980499361854) (lf 95118293082253)) (node (lf 129205167055019) (lf 98962757812264) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458639373) (lf 8265105217603160948794) (lf 51132458639373) (lf 51132458639373)) (node (lf 1062978719843958954) (lf 1103500669115629636) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1220629) (lf 954848891969896476) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 1080990361923141672) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 8486457149184428113996) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 7969714092754625363980) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 17046757502) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638710399019) (lf 8855491092258906521644) (lf 34638710399019) (lf 34638710399019)) (node (lf 14967005339) (lf 1080987063388242016) (lf 14967005339) (lf 14967005339)) (node (lf 140754603131102) (lf 7453340372176197894166) (lf 140754603131102) (lf 140754603131102)))) (node (node (node (lf 872488965) (lf 3178809) (lf 7453340380972290916390) (lf 872488965)) (node (lf 98967590576290) (lf 10469965852) (lf 98967590576290) (lf 98967590576290)) (node (lf 12027736546106338197510) (lf 7896125297933001785398) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 55531981545509) (lf 1103472078994309146) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 647179) (lf 3408231) (lf 972891875701358672) (lf 647179)) (node (lf 33538124849165) (lf 954865381221548072) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707800064226900869260) (lf 1144016568390189114) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177933) (lf 134705073422430) (lf 16175177933) (lf 16175177933))) (node (node (lf 14295670933) (lf 11543085067) (lf 14295670933) (lf 14295670933)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 8855473095452583051340) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 7010555458514021908492) (lf 8523800679) (lf 8523800679))) (node (node (lf 8117414157133615939724) (lf 123154362826848) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548349) (lf 8633913994989921583156) (lf 1548349) (lf 1548349)) (node (lf 1810645) (lf 1144046255204073572) (lf 1810645) (lf 1810645)) (node (lf 3482023) (lf 82470754910230) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 8191264189316566958122) (lf 11074183301)) (node (lf 1035927981531652230) (lf 9371900838335818137628) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027382921) (lf 963870383869182006) (lf 14027382921) (lf 14027382921)) (node (lf 127008828350631) (lf 1103473179177041956) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 3457393) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 983080) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 14228062292) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 7453232278088559411208) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429905047) (lf 963869285364187188) (lf 14429905047) (lf 14429905047)) (node (lf 1098981675319574692) (lf 128654404042796) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106488855) (lf 1008922872817385556) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 7453232284685629177876) (lf 1040507) (lf 1040507))) (node (node (lf 12819112095) (lf 1144042957273284714) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705583) (lf 8633995059783214399540) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114603743) (lf 1103490769484300296) (lf 17114603743) (lf 17114603743)) (node (lf 3260687) (lf 972862188887408666) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740061023700435124228) (lf 3178833) (lf 936845486496284720) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 8855491083462813499420) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 123157785346106) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738601) (lf 1103492970520854566) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 1008923970718318632) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595533) (lf 15704342628) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 972852293282758664) (lf 974931) (lf 974931))) (node (node (lf 118757994430600) (lf 14227767307) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015642742935) (lf 954857687056285740) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 8634085150467459645526) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007277) (lf 7969714098252183502870) (lf 2007277) (lf 2007277))) (node (node (lf 123705863954589) (lf 9371720694350722990108) (lf 123705863954589) (lf 123705863954589)) (node (lf 1597507) (lf 8855446060660679245876) (lf 1597507) (lf 1597507)) (node (lf 53332690051161) (lf 1103492968776024076) (lf 53332690051161) (lf 53332690051161)) (node (lf 3490077) (lf 8191237162221244547104) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 792723701350400036) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 837755299309240348) (lf 15235113123) (lf 15235113123)) (node (lf 11953868503918561476612) (lf 837769594302578742) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181475939) (lf 936830094608564244) (lf 7181475939) (lf 7181475939))) (node (node (lf 112710479093893) (lf 3318163) (lf 999906876395864132) (lf 112710479093893)) (node (lf 1053944579064430763) (lf 837769590141796392) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 121510062301387) (lf 8634085135074296856634) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742821) (lf 134703462809670) (lf 7315742821) (lf 7315742821))) (node (node (lf 10182981046450943836164) (lf 85768618082315) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97318457409680) (lf 128650914381864) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430150867) (lf 9371900864724097204300) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 6493992581253686394892) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280084) (lf 1080976068271767563) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 1144008871808794668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122060556353690) (lf 8855491120846208843872) (lf 122060556353690) (lf 122060556353690)) (node (lf 140204243140798) (lf 855766399954960406) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 972868785957175334) (lf 1409392645)) (node (lf 98967590576260) (lf 918820092602056732) (lf 98967590576260) (lf 98967590576260)) (node (lf 14430036163) (lf 918834387595395126) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076773038304280644) (lf 134700510019610) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1302673) (lf 3309929) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307602444) (lf 1053944574500093992) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 13691027532) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 6272586614173472079880) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136283269) (lf 94564711235595) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824099) (lf 8633895976193365557292) (lf 12550824099) (lf 12550824099)) (node (lf 102762974708232082422267924) (lf 9371999943915899535436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798647) (lf 7969849200743446724620) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 128651921014884) (lf 2214846491) (lf 2214846491)) (node (lf 4094074925) (lf 116560312827956) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1144040757646000230) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 7453223280784909303834) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3293511) (lf 7231979457584931782704) (lf 1105927)) (node (lf 57727112241189) (lf 963856090218020892) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564237449) (lf 1035927976699265078) (lf 14564237449) (lf 14564237449)) (node (lf 127008761233574) (lf 1103490771363348516) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 5435957257) (lf 3424627) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488486564) (lf 1008918473160097832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 126458199326806) (lf 14966972615) (lf 14966972615)) (node (lf 13577312604388730732592) (lf 6494019600652427411464) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14563860629) (lf 1080962875676033076) (lf 14563860629) (lf 14563860629)) (node (lf 1098981675319459988) (lf 7822338316140471222316) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103367511405016791359471638) (lf 1080980466318475348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007709) (lf 792714905257377812) (lf 1007709) (lf 1007709))) (node (node (lf 14966579355) (lf 954848888546983964) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309487) (lf 954862083760619572) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025162911) (lf 134699302060040) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227925) (lf 7969741125347505913888) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187977) (lf 3293521) (lf 999895881279586352) (lf 1187977)) (node (lf 7046766601) (lf 1144000075715772444) (lf 7046766601) (lf 7046766601)) (node (lf 15772262603) (lf 131953878499386) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 134701315375142) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 117655797940264) (lf 11879702699) (lf 11879702699)) (node (lf 15101206733) (lf 128658296356966) (lf 15101206733) (lf 15101206733)) (node (lf 1007667) (lf 5903633720499123699724) (lf 1007667) (lf 1007667))) (node (node (lf 10671595675) (lf 15033171979) (lf 10671595675) (lf 10671595675)) (node (lf 1107989974220161190) (lf 8634040091381441675308) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384981) (lf 1053959967663226966) (lf 14564384981) (lf 14564384981)) (node (lf 1941693) (lf 6493992586751244533782) (lf 1941693) (lf 1941693))) (node (node (lf 123705863938193) (lf 7822230220953321111580) (lf 123705863938193) (lf 123705863938193)) (node (lf 5570650179) (lf 1053941275965554740) (lf 5570650179) (lf 5570650179)) (node (lf 53332287299617) (lf 1103503963892465676) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 936836690403262496) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 972867686445547556) (lf 1597573)) (node (lf 29140078370853) (lf 112160655638556) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289283) (lf 123157516910646) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 134700107415572) (lf 15504007363) (lf 15504007363))) (node (node (lf 918820095555379332) (lf 3514795) (lf 909835983762571334) (lf 918820095555379332)) (node (lf 26941055131685) (lf 963870381587218472) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1080966172667314234) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 134703731245130) (lf 7584194637) (lf 7584194637))) (node (node (lf 99516339626131) (lf 94560953106443) (lf 99516339626131) (lf 99516339626131)) (node (lf 131953275011216) (lf 139646433427496) (lf 131953275011216) (lf 131953275011216)) (node (lf 1761491) (lf 8634085144969901506636) (lf 1761491) (lf 1761491)) (node (lf 958517) (lf 6494001588452941152268) (lf 958517) (lf 958517))) (node (node (lf 88521223397525) (lf 1008922871206674443) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 7896026217641687826484) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 1144037459111116896) (lf 1810525) (lf 1810525)) (node (lf 141304291786976) (lf 7969885235038023893014) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 792726999885283370) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 918820093944234012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503909063) (lf 8486457137089800208438) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304034852) (lf 1103489671583268896) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1433735) (lf 3457387) (lf 1433735) (lf 1433735)) (node (lf 103915460059301) (lf 13690830888) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 13691191372) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324303) (lf 6272631650169745866760) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10256777031044682629126) (lf 94566053412875) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33538661834789) (lf 8633913990591875072044) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406036) (lf 8486466160781729382484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 936825695286984716) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080595991) (lf 8053882887) (lf 2080595991) (lf 2080595991)) (node (lf 12685107373) (lf 126455917625396) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 1144046255204139120) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 7305676349792728727578) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3244363) (lf 855780693203468336) (lf 581639)) (node (lf 2751782921) (lf 8634085118581622439964) (lf 2751782921) (lf 2751782921)) (node (lf 114362498449544) (lf 1144014369366769718) (lf 114362498449544) (lf 114362498449544)) (node (lf 62129454243941) (lf 1103500666968145956) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731940489) (lf 3252619) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488437388) (lf 963886874261880872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 139652339056726) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663525040) (lf 7453277314084833198088) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10805747849) (lf 12214919222) (lf 10805747849) (lf 10805747849)) (node (lf 4228309031) (lf 8855355984270085161004) (lf 4228309031) (lf 4228309031)) (node (lf 8191327264458147414166) (lf 8855473099850629562452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 893021) (lf 7010456384819777716246) (lf 893021) (lf 893021))) (node (node (lf 8191210140627843104918) (lf 85769960357916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866527) (lf 954862085102796852) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587351) (lf 1103469879031496716) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 7969786161343779700768) (lf 3277079) (lf 3277079)))) (node (node (node (lf 614411) (lf 3424597) (lf 7674737351848366751806) (lf 614411)) (node (lf 90068884478223274941366282) (lf 954857684640038952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576194228418) (lf 918836586618650682) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 109412288176133265261609002) (lf 1103500667370799146) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 1053965465221333032) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 131957099724906) (lf 123709085556881) (lf 123709085556881)) (node (lf 111830139851395718072385586) (lf 675616917301673996) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776339) (lf 15435874315) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653868811560468630) (lf 9371954890327439704108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 8634112172065223917654) (lf 15101272277) (lf 15101272277)) (node (lf 69826438225983) (lf 7010528442413815775254) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2617548835) (lf 8855247889082935050268) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 8634112153373526245428) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 1103464382010146836) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 87968313049120) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p34287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1648b9420380ba080a8a5c0f900b6452a8bdc06522f51e163a78784a2130ef488443538e460d4a1aac72306a909260328248849b0194126424b80ca092a127c065049d14fe390853e82a3018c0a845458e4215122a0c7210a8114f6390853c8a871c842a143518e460d421abc72306ad0d3e391834ea1d31c8c87451e18f361dea8b9d17300d5477e311802c90331e7c3bd41ab91a220620d4c1ab0ef206a23eec3c30d660b5a0f3c7dd03cd477635984aa888b019c22251db8a3e166a8ecc7990f29211644b8844a3af09648eb4003837e0d8c00151d784be3b7a431c84710c51f9647687e4a3ab03d409e51d383ae46e28e8c0fd0059473e0e680c8a39b00ac21451cb828e04328e4c2070461471e0a68562a38b10fc2b151c387ea45923e7c4d70cb902ce3e780b2a3830e1463c51bf8b0a18428dec0f1099e03228ddc50f219946e607891b789a203223e0c7c1011146d62818610a36703a406447d9918a1f628d8c5030dcd46be21e84d8a35b213c3da51ab8b0a181a8d4c0e50145469e072809ca34b1f740f542eb87ea11b2101c2eb04052176477885ca2b30bdc0644853862a03223e6c04d013d1f2607891a080db02cc8ac813e800f02cc3e487cd11da237c3da885300da001c21651a381c6468603282f90191467e27e86e6a33b012c052519b89f603228ccc02f0111458625c805922c121be05987c911da21bc2735197889a15828cac44d02d91f4e3e980b2a327013404e446d8cf611b21b4c5f521a90d9e1b48367219946463e480b280e701640395137a26e08fa46ac8f511aa1bfa8a2c05904aa00cc035484380b201b2402c5f509d1000e02c8003112e201411e8011000a4512001c0590f7a1f8400147f3918a210a3e5c0b30fe607aa3d1c01701661f2c3d1484d91be213242cc84710b11f063e080b2a1ab02cc27490d50f91463e0718316a2e745cc0f3518b80b2032c8c5518d816e0c5a8c5c08700da46263dc87c484fb0e4c13e512f80ca44ba8c3c07d04f9461617c8316906f240c407c8f5106d1f763ee87f48f8f203c44b87c6a30717dc672518181c60b2418b517f8226332a8b3c0e30592459a8bec20f05fa0a6a3d3c80f002e225c3d3517b85f209228bcc76511c623d447947b18f62220a897c2f9225d239647388e48fa31f44059488d911a227c484487d91ea21f23c2c7310b8a1e128a9c327079a0e5a88fc0e122a523fe48088ff223d1eae06f87aaa2ef02dc899480984fe02cc3e58808900f23b4403517583ba03228b9c7f50f73237c3dc4835920220d23e1c8ef0f85433637f8765219a234a8b8d16d0f0945be38c911f22db1d9486688fea2d735c445051698c72450637f91411141459e025809c971723bc40447c18f9223b43e04801809a02823d5c04101391ea635c8b8a8f43216405987ab0fa501be40088050f421ea43da885700dd45563e680b280df45540375165816610bc3e6916391be214a8b0c3f5085d10ce1fa85510865000e03580030279457e0e783eaa2bb1334064515ba2b202ca3eec8df0fb945663ee88df0f99455e3678cda861f02cc36787d1061e20863d48820a2ab001c2175153834a44ca3edc8ed0fb5454621c8652a29f07541f5514d85fe0faa8a1d1431001452e0df813ca29323b440047e791de1f9a85fc0b7217d213e476884e8f9723bc3e5513585f60faa3f9d1350fe5451e18083eaa28b04f403587db228723b43da47d591de1f528a0c90111a544fe100913d868a00f4113513b8f52201289cc903117723d445d5137900a02cc3d487d0846f0bfc14b422f845e007411b4203840608f289ac8ed0f9144ce024809ca2630194180912f840e0922467c0650602081c12547af8f5e233a85fc0b907d5232639387830f6742fc3a647ad91fe24143d987ad119222c436a82590c9944b62b68b4687d303a418d43e787d2030c1f3512b8f321e42894c721084216ec29e51278422084c38a47b18f6223aa892c14f06f5448e04884b4a243103425a511f8e4e4432412c8f5104944761e2812722371c8c1948350a23307741f580c70bd5445e870802ca22b012c11851138e661e12888c1290359443e39085170aee16f4094853ea21b1d3c3c2510b89b61b72884c721065604bc1a848d791ae1bfa883c5010dc544163f6887f91ce21fa881c0ed062d44062a9887b110f240444350ff87520eac19b8294904f239c41350fd8b7e02440fb81aea1f70bfc14950f985fa0a5287bc6ab0b6211dc25550f58bf243ce47288e71135082e1058209075943c61d483ad041243be17f8294857f082415f8292903f0c3440088ed103d43b61df83aca1d721543efc8c50fbd43a61de832b069d0306060802ca1cf1a74872c71b0c7e438e3b288a511ce23da870c20b041a1c5286fc5b70969437605a80bd03f5436e5a983bf18f1436618e90d7818607ea86ac8ed10dd159608d82290059157e2b2870b0abd434e359870521a316fc1e3877aa19f16fc3bd50cd920223c2865c20f0525432647188a391ea228a863c2b1218b1d9440c88d111f1430e38286b3218316dc3bd44f189e2141406450bf91c235c648088fe9a9b1c3c38586529a87350c6a6856d1ae1350e2b785711a8542f651683b518ed42ee1dd8b50a173146c28e802ca16f1a7c2d18490a16b42d41c28c1d0ade307a85acac30ade2b123a6c7190e99) (ReplayFast.packedGroup 6 0x1b296cc05300594b5e10082a7230d4b563cd878ea5a717541f352d18c3e1d0c38a52cf8992190c217410383a6040c0a8515b8372456c0a152cd83aa0e8c17f83e4a59719fc964c3cb063f09e41d342cf859e038c0504319863e02e418c504584f61ae482252c78b7e026c0d94a9395264b1c54a866d17f54b1e338866b151d2a4e6048a930cde2fe2962cd710f013de61b08f78a587185431c52c18a1e15ac29a52bb8c9a21e445051698a1e4aea3aec7610eba1d6430a9168a57f1d8c2b585c50f0a4af62fd8909913a242295dc56b0f0a14d443f8904a573049c1a852b78cde1d3295ac12f06a14ace2da853ca563147c2cb52af81fa061a956c6b90f054aae28c9128a55322e493352a785fe0fb2952c5cd08fd4a8e28c853ca5431aa43bd529f8c6e4a7645288bca53723743d786d6a53303940505297910623da94ac5af0a3214fa949c47724054a4643e88a30c6e1be4299526f881a49ba933c69524cd4a3e28c8542a51b0cac1a8528b8b62026c944c17d03614a1e47888ad0d014a160a792838e8a159a940c32924d549fe3a28378a4fb145c2a0527b90fe14ea8dac79d236949e643f8532a4ef237445c8682a4eb145c29f527386520d4a938c8ad102549be27b90f6a4db15fc29e526b8e8a053c1bc5269851243b2933c6b90d0149962d884770b29498e2d9925ca4c315f42b0525f881a14f292ec17d0b2d496e3bb876d0db9496643f8534a4af22b447852558ae214d4299810f081a06cc25a81e109b617f2929c5190b29214e1898852a4a30efc3bd41f783ee07bc064524f825214fa41dc1ab10754936089819aa497207415a439d873a1dea924c57f0c0d491e223853ca48b0e6c41a87eaa4870a24345523fa47e23c2920c8f1064a48fe41a839aa2f345e43a6523d85120e9a91dc325073548c603f8079246148e603f807d245548de09a8356a46b1a0c3a6923391ca22f2918c4e1092548be3c683a8a45b1424064522b8c2e1a0a914c73d0f2d489e03f84c510b5489607080c8845b006c11652238eee1de425552218b62166a469c64d1166234a300c0ef0c0146b621791ad00d546de0e880ef236d487e3918232a43b1874344521b85ce1f4442283d4a43316e40d95217806a10bc90ad1ad1085484e020809ea4231774907c51f0b2948360e98103030d482e35984b2a4130d8409e460f8b0a1826307876b0c11481e084832b030d48160dd9172a407147c2d685cb0b2948060a8855902dd47fe07e81cb033e061a246c22f078a02261178231065a0d4201dc0d10076123404446758e9619d28fec187021616528fdc6331e71477e31291dea3f3189c38a51f78b7a1dea8a2c73f0f1d101620284030e29450e1e2834e847b07fc8a29143047947d6194834ea3e703dc01e51f189ae11128f7c06303b203228f6c25f00e547ae39e879b0baa1e4a8f4c6ab0d1d479e354868ca3230fac1f683c1232121be25f886ea39f018c8e751e58f72210a36cc6db0db21dea8f1c02f1085180630081faa3ab1abc3bd51bd83ba0f928ccc5bb0ef5464619883aca3170bec0ee91b8822b15d428b9128807b00f41a28114a2e3021c08a87d70f8945be354868e85b30b641015153864a0e52169c5f703d10b4616982d10ef544de8708230903f0b9432286cd103e08fa37fc83f0dfd444e1fc8444a1b3438411a483387ce1cf43c7480387e210ba1c4c4cf08890b66401883307110b5616c877705a942ee27c86e6a16f012c07082d1034f069c04e49018d561dea1ffc3ff07fa1c52406c79b0e7a17543c747fb844e1fec405437d91ee22742fc437586ea1c341be47f3901a1fcc1ea48fd8f7201aa3e0c0790f8123ee02e913691f31d3c8b8406f80be01ba2b2c12b0ac909f603e827c900b12f4402446d80fe11b2175c07f05d510ce261843291eb1d3c8b748f380f2462a477c0ed21b123b60dc91d491cf019c8de48df80f2466246bc75322a523263a788c891a31d3c889406b80b201aa038c05900e11a063a886808d071d44341467f8ea219fa33ec7510cf918ee38d863a8c7b1c6c31e423d80ba08f2044c079011109fe03e827e82e701ec0b9442f80be10ba043c079010d11ae03f846a885b017c216443180be10c211fc05d047d04fe02d813e8283016c0a0414380b6050a09ec05b027911a603f8468918f138485b43478e3e0d1a29bc71d0a6d14ee38e853a8a731c7429c45358e3a14d23c0c74f0f010e563a9839487371d4c1cd43998ea60e621cbc753072d14ce38e85328f071d3c3c147878e9e1e1a462d0bb145918fe38d863e8c6f1c6c31b46398e3618e245fc8e711ad22c647388b09117239c44548a591ce229245ac8f511e5205647a8814913f237c45a483191be20c23fdc8df0ff51f5e46f87d690b723b48c8484991da216a41fc849107d20b6424882c903b212440e47f190921fc244ec89f1139220e44f888290d7227c43547ef913e1fba45cc8d1117d22ce46888b290d3234443448a791a2229a3d2c9010f4922b648088b890f324044564847908e21e244bc897118d22de44b88b68fff225c3ff4893918a224a419c8c510651fde46287f6909723bc42547f991de1fe23b2c8fd0ec923de47d876491e723cc3b248f191e21d9246ec8f90ec9236e47b87648dff237437f48d991b61bfa469c8d90dfd1e9646986fe802f1e9400b517381a6)) (q (ReplayFast.packedGroup 6 0x48c445c89070b82264435c878112ee1cc42e58972927f01fc03e923924ce2712495c73f127e0e0c495540592d61a4c03f807900fa501434188c110d648c424a849309b6501c4b7c97b12de25daa05c17d279925be20887750ed2181c2bf896ea80f173c4bb54058c2e25ea938c71f24ad266646e8869092525ae4bd869300f201f44b5899912621abc35589cb127a265e91c8225076e265692588c292632664349807900fa265c49886a9044a0edc4ca89cd856a49c491c49998d621acc4cb496b9332501c359896a93331c7c349807900fa08941db82b5103a5014349807d00f208941db82b5102622b491c8817114a18e433589cd0d562662a03c71f0d2624c4355893b0ea248e430b88bd1172229449f866b280d50261988376a647088c991540791ba0d0431c54058de61d92a01c57f0a324acaa00c57d0abd4ffe1de83a6a7fb198c11086a525854856013801b0465001e0038001001e4852166c2f901c60b320d3c0e1034d4fee103824ca7f31a7431b53f78e260dea9fac031240901be19583bd07510016002806ea7e71cf428f85df0ab94fc62ef92b0a7df1e6c3c953ed809e04e29f5cc6b076a2882649c3b51445296652c83b519254fa6335866519354f9e20892e8a7cb4f949f3869f0d3a34929f3d3e51b4e1a8c69953e58d2a1a6434b8d26a7c70ee41dd8b2aa7c316d429f53df8e6a1cac3988db6a7bb03c40768608a7b71a7497686390c2e34b29ecc0e906394f5e1d682b921e14f560899168a7a735842088d30a7a317dc27441e781f2063406681e6a427037c90953cf841208c29e6c5190b2d4f2e0eb92aea7931c541ff93c78c4200b23d9c7270f661e029e2c5a10ae24c3287cc20f21f14826069806a83cf06e40f39208a28b0fac8a283e4a7871aac31184750d114f0618b86b106394eae2dc83c70f3a4eaa9dfc06306e60db48938715081200b29ded3bd198a15b467453bd8ad615bc66753bb83b20fb29dcc28905ad4aee30a92ed0d764aea9dbc6a30c6d26ae4d5899d0ade266a4d5c5710ada26aa96fc5bb0a8508fe0ff823e8bfb4b7c2fe4f2180f201fc79042cd859a0c5a9dac0670032008c90f8e568fd31d141bf4117806e063c08b47d78fae1fa29d9c0210032160409c53b185e61f029d7c6bb0c951ec63d8874ca75b1c342b3423d84aa08f29d5c6b10ef508fe128823ea75305f419883a8a74f1e94470400b90aa458c3ef9155001604fa9d2c6170d2e18e29d1c70f0e12158a771cee31da5433e39190cea743489c3da539f8c2a18da32dc65b0e12195a9cec7270f014e6e23b8688a7331acc04d84b4a7231cec9c85095837e42529cbc2250d4a18fa8d6c5a10bf5001600a800523594e4e1e093929097120421444198832212c3db53438d4a4d0a9cac50f0a65485e1f892169dc7094477152c7878e4b1a9c9c5b302fa06b29c8c06700ca196a867c3c5219d4e3e15c8316a71b0194031832906f523ee3b9921f05b908fe17288fa80df01bc11f538b877e0ea247ec5b30365217e0ff82f3047d1396272884d91fa21ca20bc4b9090611a420b884d10bd4e263cc878ea70f187432945ff81da07ec2ff816aa70b03dc0c78172a7071cfc3c84861a24e0922235c46b0d8a225c43053818782433a9bfc4090e294df605a83fb00a200b29bdc2f9057a083c14a46e18dc21da437252e38b6211bc90852478af2181c97184f08bab17543cd85730c0e145c923855ca6f3119c2cc536789fe07dc9b3537791ba22e433e537580ca03229b9c8e3114618da691c6170c32348a882c085077644129b8c73b0f1d4dbe394874ca6db145c9b5c7450e290e26230838908c94da630b8636a6cf16e43065365839e4b729b1c7270e9945a62d09168a6c31ddc3ba81af035a0124050535f88ee12ca9aec86b11514d6e3a2855ca53f1a7435c8617253e19f29acc32f02460d529abc6b70c3219f29aac3c70d66026c16d5105833a441429c53538b024a529a8c04d01494d3e45288cca69b10342a0502b8cf640aa9a5c8870aa94d2639b861921994d1e39d912aa68b168438e8327079a4c0a9a1c2210c7d4d0630a871b21994cfe270837ca67b0c1415b533ba5be17ea99cc41111b3236499bc8830a654cd62df84b0a66707840b453318b8223d2997c5830a7d20a64538828a65b043c0d8532b8b6a15cc93a53298eca1fc40cd4f2f854e0a7c79753279e320a8c80853258c2e18e2991c66d0c7122164168884a64323743d786d2a63f1ac416d531d91ba229c31b531b917219fa8b6d16d0f054c0e3a983b326054c664418534a62f175430551899f8e3f9c0c68f3691bf00bc421918911bd4c563d88534a62722fc4825311a4b2236a987d2970a654c3638c874d11c64c2e45188b50de618e2984c2fd041e092a983c2f9260b081c12553038d3609ec980c8f1106a0e5297fc76725fb085410b8714a5f71c5410b83ac8fa301f417187d0a12b03e40364fef84aa07fc1134fed9fda17c42fb8fee9fdb42542fa8feca5f307541d18186a5ef1cbc3c152f581da073c06452f385ee0ae4978c20905254bbe9778ee304be40a2977c27304b209c476952ed8d3a4b0a47fc8ff11c14b8e03192e2a5d7147c92e52e98c2e18f2973c6d50f5e23a2972c87f1179485690a842ca5c7019c2af52e185f60f9296fc89d11ed4b7617f80c8a5b71aac345406d80b6) (ReplayFast.packedGroup 6 0x204c41a893f12d21fbc240892712ee25cc03d807900fa24740528199009617d480640019076252c4b5848104a20004045800d0d6a01e403e807f1e4e25ac34982c3137a3c6c91c88c110d647ec24a400d815e0004045807900fa01fc79386b121f23c844a5883b04a225ac3bb87750ede1a4c053800d0cae1b9426d86d909263cec79c8f3110ca097441a88ad103e48e44c883b712cd195e000808b00f201fc358894b12d6120434986570dca136c24988692809195e03c800100fa01fc0458f270d62252c05c82950412195a372c07900fe1ac403e8f2712961da44958f1b04120a5417b86e492571ac449742cf88fe14641fd85428117252c41d80af125600044b584810eea1da403c807d0116259449684cd059e067e03c807d1e5201ec7818f2b068a3bd40cf8f0d0c1a17d449a8225136124b6000807d00f21dd44a5896b090202bc41d892b0116259423f802b003e24b24b3c93f12cd259603d807921f2213406384d3052a0a5c10b817d0b2e3c047858f050e162592426c47f0056101c92e82988117252c41d892b136a022c000807900fa252c41d892b045e2132496c235109b24bc78a42cf845e3c52163c01d003e07a614a80c708fd022e4a5883b125643e4128896b090207a4063847f0802022a0f4d0f912d6120414a802b08fe134c045c7510d2601fc03e865b12fe49c404540ad8eea1da43c787950e160e8c2cb408b8c321a0a002c649000900064a5883b015e25ec05680e50eea1da4070860d01be038c05c8251058e25ac240869300fe01e403e8001011607a4827904b1fb217d449a89971361087e91c8225132907a605c825121f20a5414b820928260b3a000c0a7000201fc03e80a5003a012c14a904f20163b648258fd9043e213440240ad84a20b1c4b5848101461dd434980ad132224b2056c4810142012c02080a303121d4438f80a7000202b403d807f00f201f44d2904f1f82402c76c81a1043e3f6403587bb0fee07a42fa8998934b120405080490096010400e80a321f20a5417f82f7125e062403d807f1f6e404c7618f4b200640640d0825b27ea3f4a4c8c17d0b310b1e4b587750ede1da4349807f00f201f435882d1058e26f48059239118221ac24a863320a125ee4a5883b12d612044bd80bb01ca037c23f83fb0802117a4bdc96b090224ac40080a1003e010423f84cd09a6117a4b9c7770eea250e0be89378b2e1c4c1d6421f8446087c49b492b8d62261a128c96b0eea1a4c03f807900fa24ac1db8250927f01ec03e923a9267012494749278eea1da4924491f817202ec14a802b08fd02be41d894b12d61dd4349807f00f201f449f80af125609464dc8225056a206c4358495081a10444b989a4815f252c41d893f12d6120438f869300fe01e403e8751128602bc1288f27123e086c02580a50eca492c499491f80fa01fc80580791e4e1c7c4b589430902249c0528049123d249e03f807d00f63f0403c8f270346247e1a28f5084a302bc4a5883b0e3e24fc4a1807f00f243e412880b9052a0a5c00e8209059e038c79c8f211e36095c4e542cf80fe01e41678657925e3c6a167c96b09021a4c03d807f01be029448f81a307460b3a128c94b0e3e20ec49f894321f202bc4938657045e094232bc07b00f201fc78381d721f23c8417b8f391e760a543228023042e25fc8ac84d70cad094603c807f1e363c847988251139524be4bd892e924f43e44b584810d2601ec03f80a301420074020804b00920a5417f82f7059e247e7dc8fb71322272a167c18900fe01e403e81a1059e2644493891f139a272e4938225123d26464c88ec304b6404a4c8c25104aa3b7a167d003205e3d3c8128fd51d9e099c9fa40af929620ec38f896b127e250c3a884810eee1a4c053800f000202bc03d807f00f201f426a847f0056007c20484010b2208d44c18f031f6a3efc05082cf01be3ef475b826700d61ed4427842f0c3249da4c1c07b00f243e414c829501720bfc05083a91e163c14780870d12cb192432e897e92871d4434986b1137a495c91c493f87720edc4958933123a1ac4485493392d61dd4349807f00f224fc49b9239118221ac24a840d082224ec499493f92d61dd4349807f00f21ac44de9239118221ac24a840d0822269c49dc5190252150a495c9cb0d6224ea41dc94b107624fc495896b0e3e1a4c4c186ad1286206c0d5886b246225dc2e789910e9e2372495d4130d5a260a41dc94b1256505441d83b112c920ee4959415127e1a4c03d807d130625943568325128620ec1cd492b92d61dd43b4869300fe01e449594070926136c8d55407a8221ab449f94070d2621b440e894380f201f4a07892e92575044356893f280e25ac3b4869300f201f44bb923110da21a440e89430f1e503c4955415927e1ddc3ba817d0b2e166438983ad0d0a260aa09c3b7125d504649f8982a81f0ad44bdc22512f5250e38f88dd0e9e250aa06c71f0ea60ec446e492d87620edc49649c58e1a0e9a4a1c07900fa250c4cf89c4a80f0ee41db891b0d5a242aa02c71f00fe01e40518df111ba26d61dc83b71215267e11282b492ef25ac3ba869300fe01e403e89b50d5a24d44d883b7044a0ad440d886b092a1034208899f12e714644b7c5830a7924fe4b5869300fe01e4a02893f118221ac91884950926136c4b7869312d6501449f88c110d6))) (q (q (ReplayFast.packedGroup 6 0x25241dc890c9dbf25e416289809db30e0c6104eb7a32e159a755ccef192a31d272dc44d0cb5392600e801b0536030c0c34e1d817202dc14d8027030d31066b283831881385e07e81389be3115c0b24c958d3a3812601c69519e128565268383141126be27d8951884612d23f6c6950d2e29923f5ce4b1d5e17d47534635a4f222f205ec1710b6211bc239827908ce020424f849b0132024c05e863512261fb438f89af0e3e25443f58a5b142a1a5c4db47eb8ea20ee49268bf90fd61a5c41a923b192926ce34a86971b1d1fb65d58be913f226d43f68bec935f284c6418d471a961a5c702495194be325c1dc8c0292270a040c180c88c6b26bc4d989511226267434b875117f102f605e86351bcf09e423389650e3e284c646cccb03031d440c08cc69913280c6444a1387620ee45094c898ea21c7c4788e05115a32349338c88934b26942f885f71c912ea617f92f903aa00840644a038d2a1a5c6ab49678e3e358c6438d550d3a26da4b2cbd713ee2ea45ed89b50fdb1c6c34b8617076a49da31ac185050a25b401642c58ea2060634b8e16817b1c7416282bd010205c413c846712ce02f40c280fd030207ec76189651be218d43f686950d2e1b8453247ed94c61a743708a6e8c6b3b0c089924d0fda209c43f85350a761bf41a386351d55280650e8383140526de1d88e04817b1c740b8827908ce04e405e89b71bce061c0e58ec3140237c66f88e051436285c3a88e178c2e49da702c753248128065008ec31cb537c60898bf91c3a385c2fa8e049bcf05c41408183019225dc6f88980936f1c740b8827908ce1e644db8eb71d86396c3a88de69d870ec41dc8a109d6f1d8472d86971d5731c46018a269cb728ac63a8c0382260c94922819a936f05c41408183019225e44db8c031be31d445fc890c9807273c48c874f17f126de34b8980817b4be40b8827908ce1dec38387010f261b9c4db8187241a02f4016820f06fe27ec6018bb29bcf23c45fc8835115a1a0c37d86170736285a601c75117f228b45188a1124ce22e4a064bf98e3a0ee40899328976734045d6c383184927ee4fd8a018d2a1a5c67849fb99de1a7467f49cd9b721a746d449b78502060c064806100ce117a4bbc9770d2a1a5c4dd4977936e1a744e449678e3a0af413c846712ee00840c2818125ba26d4370893f12ce2f044b5c9f3178e2e9c5e183b512d525962b489650be217dc7f6852f1e9125964b290930be63faa4b3d2290f2e1cec39f896693731a0c37d861707362eb24bbc2bd25f225dc4dc86e10f3d272e5d683b513f526f65e08697177926e63cc92290f2e1cec39f893f129200b41428966936b1d4c3a88bae936315c42b58be692ef4be43718795127e09e42338949005a0a144bb89a7927e2f145de89690cd62f0a4d2ce470bea3aaa4bbc71d0ae2260c4bb4999839607ea4cbcbc512d226563378a8a93271d449434991975e0ed44fe498394020ed45d9497b8e9e1d44603497798163024602874f12d7495c9334969978a2f045de8bc726c6185c919868292cf1c745e089f3174e2ee45df8b990ea20ed4193850f269125962978f590be63d1a49fc93f17ee1a545fc493f8d3a1a5c601493d92a61a5c4aa49358b524412272c0d709c911ae262846a9267076c900400384be000a498c0d727a124be32f92ba91f71dbc47d492d8e5e4eba20bc3f3082d24ae7979326924f1a74991491f8d2e4f9a48ec6ad2771045e07b8116923716c49af49178e424db2485c0331fdd23ce17d92f491db1e6c98b486587824a2a41dc79d2361207e35790ba84fb0bb413e480581b62012236c4c508d90bae26082ea8867017c219481b805e23ca409c5b524d920062d989908dcb16bca0546d98b7e4e62342c69725d1175639e85d48cef1a549ab4657878a4ae2300c65f25d912262d092c084a316cc975423583a2180210fc05b11d9067e19593fe83331e649b840af85fa432a053c09f009a24ca000c0010ec6252c3ba87690d2601ec03c807d0d621aa435780af0b56066410f80a71e0608d423f84cd045e16440cf8f14846b029c35886a90d5e1a4c4a580010ec602bc2d58199043e168c03c807d0056007c1fd82351e4a3c542448f291e5a18cc28189b0843f1ddc3ba82c7001a259426a847f0b2200ac20484011305066603c807d1236242c10f8916815f1abc36489311325029e35886a90d5e029c05d84cd09a62004050804108bd029e23f801f07f61004050929901be117a045c6b10d521abc006808b017625cc051408b8d621aa4357800d08fe25cc00f80a4801b247c16380a08003252c38f869300fe01e403e883b00021aa4356893d137a0edc11282b5103a00340458df10ec9022e00680010d5220ec4de894b12d601e403f869300fa1ab449e83b7044a0ad44098835127e25a4240807b01163f04805804b02fa0292045c00d00021aa441d89bd129601e403f869300fa1ab449e83b7044a0ad44098835127e25a440e871f0522022c72d8764801b0004354883b137a252c03c869300fa1ab449e83b7044a0ad440e871f0d0a00346f38764801b000434286a9107626f44a5896b00f201fc349807d0d5a24f41db8225056a206c43584950822269c4098835127e25a433b877700f600342c88fb50416022e0258234801b01fc03c869312d601f449e83b7056a206c435849309b6) (ReplayFast.packedGroup 6 0x332a4e7c46713621fb41dc8a27146228bc5168a230cd615b44e4c6b9119126d61628db1121e36b24d8c9c3129b1c7c6818cd919fe33bc680869d0ada19ac4e5418184f225340c089b1077228ac2338a25079628c45168a230f0a44e493349b1929a060438f83cb08ce26c44da89bb858a355c4878d5a936b358c6b38d4b1a82171439888f90d3a35524d8c94d03020f2c23389b10e3e0b144d989b51376044c534890f14c926ee3a89169091236bc441869511ed26d61628d79121e35f24d8cce50796260a4d3c0530969260e5158cd927aa340a0c0c3db030225de1dc8a2f12cb0e0c502418188ce2594665871f030125961ed846717661c7c1628cf3175e289c4adc5710ea21c7c08985351106300c47b494d87961e644a68f05077228945188a23068645a24a6c71f0796119c4a682c5198e33d46708a270226255e8b48cd492ab299c9ea8d7a929b332c49ecd0319ca28ac089916919b11e0e53893d51b0d0bc61bd83ec817b16c42cb8705077e1dec389938b07964ac413c8467017a0bc45e08bc71786499c35c88b9120e1e0c393873117cd24564838784907b301c3c28be4898f04e479c802c85e3119c3cd82f10ec23c145e08bbb13620d6e5de8bc517862ee430b866b0e5648d2178c94508ce3c345e040bd8b62165c38283bf0ef61c4c9c583cb256209e43ce8799178202f47828bc703272eec4f98bb922d2064c95f40bd928a119c786400788de09e42338171017a001c3ce879b05e2483470e8ba906b61c7c76184c7107a1a544878e0518f520f6237920d1c3a2ea48be8d0507060dd461344c7a2fa34041c1837518490d6e4bd846704f224f2178c0070f361e742d8846f08ce0bc41ad83b91dea28c45158a2d145e244c27f8093096a289c2068f0a86b70bc4142818508de001c3cd879d0b6211cc23384c706b51c5e2b4853b0a66044c287857b14a9131e38f8279131e2604487898485e30a140c280070f361e743b685b108de11cc13c846705e23bd4489802d09fe024c25a805305be4f742b489a685e30a140c285b108de11cc13c846705e20d6e489802d09fe024c4a842f192aa25644ad89570e32243a003c35b000e392470b85b108ce09e40b8920d22fa11bc38b8e1d17521e54178877b075e20f4263490f8e9e280a41ec27908ce1fb638f8a12898f16c4233827902e248348be846f0e2e38745d4879505e21dec1d78a2b199605c42d8811318ea48ec41e87ef032e078427b860c85e31c1c380837f05e20ec41dc8a0085e31c7c17882c50fda0d74263811319110d7638f8daf1306328a178c71f14de0bc41ae84c70226355464a8c86898f386c706877f1c3d0d766538c631ac60f340898e0c85e31c7c6d58cab192a36ea003c35b0b6211bc239827908ce0efc1d1877b0e021e4c00382f1050a06141df85b106b90bc600c8ef5121e385c4a640078b620efc3bd8285030a0d6c237847309fa181c0038057816a024c5f7802c800f0e8c38f827908ce244c02b806100c601940338ef52766243c48a81131c3638346ff8e091c22370c70a81c905e2131c2a880d7000d254e45f88bc929b0194381870100ce19744bb871f137624544e489cf138e044c35d8e1e86b716c4237827908ce0d6c70e89b517521e5438b893d927a2f024a2c7190e3a2f7a49ecbb70e3a259238bce1d09fa18340e581870042456437143a5839603221adc5930b6211bc239827908ce0efc0c283a507460a143bd87010f260d6c1aec913005a13fc049860d096a03b45f6435b92f61c0438b806300ca019c4a9895512b224f44a6895b06fe159c30b8727128a253c341850f117a22fc1ae835b1c4d02f605e8be897df140418a84b517db014c16f49b393661d4416288dd1b1e4aa46c94be984f2119c5dd8ce5175f2ebc5d8c3b914492ebe670871f05892e8e38f8d8d192e32546cb49b980b6456a48ccbe917da2fcc5f78a93253d02f605e891893071a54702496b8ea249da4b2cbc30d2a25aa48ccf2f08de38745d489190b26119c0b8827909f225948be920d02e209e44c189b91d861d4438e917d241a05c413c82c50fda044c52c86951c0a236c46e8ca110fe22e42b88f210a6929666d6838306ea316a4dcc9b907620ee450d49b98e3a26e24e5c74f116a238c9b149b982e226467558cfe93071c744da893f132226e44c185711746272c30b866b0d0622f4472874d26c61c943958eb70f2e29625d1c9ff076a2ec24dcc76511ba20fc45c89b8932326d438e8baf13221d9441f839b064e0dd45d14f3980c20592797c183123211bc27d89130032385c7974f31a4664dba797c06300c207ec0b24f2ba53a18e2794c6951b593c9e5178df1870e274a642cd01070e2b2a509c2c50ea233d46788a03a4ce1a5492b49c3877228aa4ddc751058a23744e192a9137525964b2871f1426259c50182c51c0a321248cc9190b6237c425a4f2591c61d32790c6f90d0537c67248e171c3a48344cc8df08fdb1fb47028a1694df286c5318c9514dd3c6e5d38f15876a27ca786c2c517793c2e335929e9e0f32a44e68e049be337c40b449a18ad205a248cc5b1096a11cc13c8185050a268438e8285030a16c425a847304f2119c211802d1dea3b7a48ac915058a2462782cbb707722882780cbd717b6268e38d82c49343119c211802d121f25344d1890f13421c7c1dc82c49deb)) (q (ReplayFast.packedGroup 6 0xeb20e9c3a707561c340e985669e431cc447c4f1b8d2e23e277ac019004608cc16e44c7800e11bc2d883bf126e060c77a8f07098d3c363a886170d2e3c2e87186389e0f0efc27e879d24a21c1c38083a71e0e018c03280bf05e13c1e42986e2898f0efc2d88007126e06142398f070046006403190dd098d3c1e00383bf08de16c449b818310a60b6c24d86e09deb16c476fc79924a21c043c74eb78ea2185c34b93769d57054c2af4e49921217e2713c11d239538762fd90f30e99385e29e853f07f647424e1c9c3178138468ff860a9c0b14646ff49599dbe1c6438f89589bff160c8944de7876231e26e1c38715a136ee00f82329b2f0e0c60d4d638e5a30926abc5210059350634b922a99ff053ca004ca7821e4b1a64fc1ed019131d61ed8c74992f16fc47188eb10fa227492a4c95881a1b62646cec31e3532263a0855c98eb1cfc3cb4c6384a6193231dd1410c75301e44188a898072ea45e24bf38a4600b25f7c11314552fb6332936e91931aec33288c897d31bf429a4be78706309a5d4c3b9145d2e8e66c855f0706053c6124a6592d6299446d4a9389ee181a537c5690ada15745f24a6990fe0d0c29a4a658df2496252cc71f058a289a509cbb31781280630a865f0d3a4c724ddd2970a7126d630c896a93671cbc35d8780936303c418e499187b20de24c2c3b91459260e1dc8a3092cf1c7c16283b91e4d255e291871483ef4e243cc81f6923328bc5188a290d7a2322487d29111c51fae38f83b902260b144ab8cf48dff13e425a46819e0a32320c0c3bf0f3a0aec3bd9365030119e61c28aca86b73c1478042bb8f3a18320fbc7010ef50606383938a800f11cc23785b1000e026c0c082bb0fd605c40bb835b03ee1a021aec2ff26ce4b720fbc67901360f1c37f81f70e3e09e4233821b04120a6c17f835c8dff09e437f468186b611cc23785b101360aec3f5817103020f1c13c84670d020b7c10d820905360bfc38f86ff06bb0d741d889b7058a300a1aec35d0f2e31e439f88399556207e1c28c0c86bb0d743b08c7b18ee2aac40f8c708dff31d438f83b113211a061ad847308de16c404d82bb0fd605dc2c9867922fa060417b9159053603b407480f1258e12d408786810dfd1c9621f93f28d03103438f817104f2119c3928681076226ec4d989b5107248ea340cc6b0d0231ec35c8c7686bb1c7c162835d121e327a392c40d0e3e05c413c846712324bfc39287890e7e1cec39e810302da15a44b383b1136e0b1434a8a5892cf31ac63c853b110623ac3a6894da7d231da48cd1450f291a0638f8c7912321d843408c6f117a21fc3024919858a264c34a8c9e8dff10340b882790dfe31d41d88ba3123248ea41cc57124f620e248cc83910fe259c302c5710a750d6e239846f0b62026c15d87eb02ee05ec0c0835b1232082414d8a0105fe013c02992c70db218143ca894d1781246633c809b078e07de16f82f722b207dc27f860e8fd70f1c0d881af0b2e149c3f582df0412013c50047eb8cf203b40f6915886b7060415d85b108de11cc0bd859302ee1fac1ad82ff259a0a6c39f92ff0f1d1fae04d83c708ce2f043f5894d05bd1fae33c809b078e456407680f1096a10343cf877b15261fac48c494d84f2119c10d893f178e2f0c5458bbd103f499c30b866d1e550d6e04d83c708ce1e545e0835b103e0b7a1adc27908ce0824500804500a61e5c914893f0e760e242b4835a903f19e413c82f722b20a6c07680e925fe1cfc39e810302da15a449f835a8fdb0ec491d46ff8e3e32a41d88f068cf3008c05f829a8577060404d83c70b6211bc239846702fa0a144328251035e165c08781010e161c3c389938b0576019403381f50cba25b44c0897512e219e497284888cf3261433b897c857700b4479804f05bd06062378473057602f404d83c70b6206c40d78597020204941e38a0103da060215dc47308de02f404d83c702f605dc0c0829b14020bdc16f805309f21b620c0c0230412214c16f40bd81360f1c2d8828102fa0a1443281af0b2e04040a9870b0e26434c02b938b0f324d940e7806505e1001e0038181017a379a0c0c007017a16c42cb87050a1a4ac423381810dfe253415d82791d861fb215dcec30e3a09e423382bb0f3a0b1476187510e3a33cc66a8a2719c233d4638872b02261714192848910f6220c6b887a511ee19e43c042bb8b621dec15d881e92b71e1448491ac8dff02f42d885970e161434958827908ce260c37f89b10f363b0c38e82c50ea2300c5d78765107e1e5c1e591531942256c50b49b18b62165c385878e8dff09e43cc81990f260f2c761871d058a1d4466a8c7119da0c948a986190e6a1bfa4c1c0bd129b3c6c23382790e3a3c320c0c007017a16c42cb87130e1614349588bc1030225348be89831361280e44188eb26c5260e3ce8982929b06045e085b10e0a1dec1d782bb103e2532500c29b017e00b24c1cc7519ca28ac66c8d03130615ac2e281130e620f2c1e68535184a21ec1bf8887139f04ec2aa418197821c2c0c0879b21860aec8cf93ef079609e44e741818f1e1e64761871d18ea33fc66c8cef1a024ef43a9869d0e5606024e7cec30e3a31d467f8cef0ea60c9434e9300830322d43358f24817b16c42cb87130e0a1434958827908ce0efc9c5877b079602f438f81810f3a1e6c4e78f051376) (q (ReplayFast.packedGroup 6 0x1c7decdf11ea13d6652685ab1a293d4665885ab14413ce668885ab149137c62d385a9143d284e7ec83ec938b333c6cb8bb6800f001c487cbb7199e1c5e1c38ac0867f088c567419384462b42003c33f0f3218d450983bf000e131c19f87990e2e18d40c98a2f12ca27ca38bc5ad03ed064e19f81930f3218d40cc80070fd6119c80187171f7a1d4438e9003077223dc44181131e723ed46f88bee8e2f2f145dd8bbd176a2efc2b884110cc2243c9b7433f9ea2271400384c7077e064c4e1871d08ce2f046818981197633943a7879d0b5a24dc0c18cef0d46104447b833f1106214c38b8f4b899a181a4e2cf51000e131c0c98fd50fd627145188a2f143e289452c8701144e185c2088f4f1e9615a42b6855d1445074e9ad81d2938b1d441df8007098e064c38e8fd91faa1fac7df879d0b5a296449b870702e2060c1d383ed1eb2044c1dc89c520071a647f7c697196d3d665e28f590ad215b47f6d35b17713fae5dd8ce91deb0e1c56249c58eca2fe43f88081032e0b6c77a81e113892f3634c86971799271630684cd10a5074e0e9855d07da2712642cc8517813f6605c80c7062611fc16d801f013d3f56389859321d93f4e35e8bbe9f7f064c00384c708ce3d446728a251e733efc3a8871d077e2eec6708f3919693f060b88bf89f7f1a6434b8d1c9ea3001c2638f511a02270c515871d178233bc6818cbb02261a8c3a7841111ee220c3024f518326001c26384671ea228bc7decfb70ea21c741df8cf3197e2f1479cc411077223dc46e886b114e3ce27dbc6990d2e34a27a8c0070fd6131c2b88fb71ea13ee6072809e9f6f15c43a8871d1eb2044c1dc8fb50d2e23dc1c388830c0a104455f4fb58ae21d4438e8cb70d3223dc76c88830a6a1224286928519a93d665e38bbd176a185c20889951e953d465138a31143e185c2088f4b1e9f19bc4e94f4ba76e43249b14f498d321a5c51b4df1882218124c9c9370772044c2c985710ea21c7419883a7079637c44c993d519aa32cc34b841112b13d1e441853a9e770e0c61549938772044c3a8871d1982264c66f4f39923e125410d808105b93cbe48f935d092937c63a1856706de196a313c4090c4e11fc00e820d0176027c16e4d878d7a3ada313c4090c4d2ff626d860697eb37c44f94bef87063062537cb99070a2a2a532c387157d29663ce85ad24a1295626686e292ef149c0c2859686b715a42b6835b14a91a06266847e86b7147c644433f8d4623dc435849109b61b9a0c9c279000e131c23381930f32066431a833f12ee066419f835b13461a04680482b905620b444187650dea14e2340c9a317590d6e0cc833f19de1c7c52c8cb6867f0d6c5e2833f0ec2270c5de8bbf1a82198445e88a526d210445da433f8e3a0cfc4d18bc08c6b0f6c39f8792867f2f345fb89b517e9064e13c8007098e119c31a871f0d0218d413c8007098e119c0c989c30772289c50f8d41117a229448f822313a5064e0c9851f0c6a1c7c1408279000e1fac2638467067e268c4dd85690aba157c9ad870d0e024eec9c581710b1649443ce8d030e9e299420886a30eca23dc3f8886b092229bc538857114bd29be0899183032d299669a85711a3d26ee4d18cbb08221a8c5f7871f0a76220c47b874f1a050cfe0c9851f0c6a0a0413c80070fd6131c233833f0ad215742af935b0e1a1c043a093bb2716162c928879d137629946d485711b19299638f8a59936a33b24ddcd290ae234723acc75113750cfe65b8cef0e3e1d4434c896b11ee1be44418535022629620c9c6350e3e09e400384c708ce1a0431a871f04f2001c263846703261d644e183b91306289c5118a1f0e62185c6a0850f117a22fc452833f123d26d634c89b493771a6453241938c6a1c7c13c8007098e119c0c989a314de2ff46de8a711a6a361c3a7811308221a8c28789ba97fb15a44aa879d0b5a140c3034a6f93461c7c66c8a2b1a0632ec28781130e9e1a8c9884959a52e14ea0c9c63504f2001c263846714de1e742d6819317fa15a4305860701de13344ac891297fb33bc3a8871f19aa32dc513850f0d32044c9884a6f94de33ba5f2cd910ad635ea537c71f04f21d4452c811319aa338465b899389121a6494b419383261e0a31ac467000e131c13c835b05021fac5e28f390f3a16b492881930e0a1c0438187830306491c4c989c3176a2ef45dc84111a82143c2b6863493271c744bd899317ee2f945e78a6f0a1e1044351930e93271c7479782c513262ff435e865317e93ce62338007098e09e45e2835b032b1c745da8bbd177627cc5e089bd082235042b882c5117a230443f886b0a76065424a4ba98e82194a49ec33125a124665da8bbd17722f042088d410a1e4ef431a47eb8802134c23f47838b2e1c4c9c5419384f2001c263846707960e8c2cb92b10e0a1c2c387840724a211fc3ce84d303261c7c32986810f0624f45d785710fd62464513866114511e0e5d487831ab2268c6654d6f8ade351a4aac5710ada35bc1628d6c8f0725546de87831b31255638f82c51a1225546c849198e3e1a0449e8baf0fd624620c9c79d04f20f2c0c94f2f8d32268c5e6419383260d6a793c45b008e118a0c9cbbd178e2f040c989a2898f0efc2d9817d0b2e24dc2938407050a11fc0608095024a06c2003c3bf0b62001c4a184c683a7074c0ea81d9275a) (ReplayFast.packedGroup 6 0x2db65a289198ea21c641dc88f710d61d9440e8cb1010a124c26d8cc7044a2462598c383166529c624982b709b60c143704a6b8e3207a43a88b2317922f845eb83bb010a3adc47b86bd10d62f6424a8493081a136c370865b08be26ee17c80e9062d08560ca882b042a26ec515435b882229c43a7871d11ee236c8728883114a198431e8a6b0df20d6c29949bb800e0654415821513e6119c41589bb14671d441db8a1f1286289a4ddc82b13c1250e20886990e3a23dc46d82c510d6229424a82a7123d20ae2d983c112850856003821513761fac2338a330eb2044c1dc8467172234d40428da90def1c741128411105612541a388690dee2372521c40726fd28ce3ac83b90e3a279465d80851a061d3c47b886b092a104467749e58eb2044c1dc871d16ba2e0c5c984110e9e23dc1c18883166e14ec29c85690ada14349ad8b769377119c02bc97b00ad21b646e88b910750eae3b5876d126d085610a8195000e0eaa3f8c11307721254433886d10fe1fc429c924d0a1a25560b88596875707a408983b90ea21c743f584670eca23dc45a87f110d6240c4aa8b5313761dac3bc85ad0b1627941d583ad010a12441e58331092606746d88c5d1b2217d446849bb96a61c743a883b903d223dc441886b0eca1fc4089846713762794042849117f2124c0ce817109b607842cb860d0a1a14d42fb8d9093cb1c743a881e911ba22e43b2882d0fd6119c69d883b1a5208941a383230dba133423f84091a6230dc3a1865293771db449b817117f2021465f44918e3a12424aac71d0ea20ee40f488f7110621ac3b2882d0fe2044c233838312aa1dac3bc85ad0b160eac1d683cb0662264c4ce8c5f1866314c47a8085092617d40ce499383d21c744dd495583d2119c4aa83b902261c743a88765105a23dc441899d10d61fc42338993196e02145fc8493033a05c426d81e10b2e4ac4306850d0a6a26a62b685711ad9267638e82251e1a0d1c37e874b0a69264e38e875107720e0c46e88b908ce1db43ce893702e22fe40428cc1107632e465a8993183125561dc811312aa26744d449bb966a124459849a987721c740f48b43169612462088490933b1c743a883b903d2236c45288f71106044c3ce899d16862d2c5a4891f0c6618124cec71d139615c45a441e98d2e07a24aac7510e3a2e245b18697082223dc24888830f3a18145bf4919a67a1b8241dc6190d7a19f2248c75111ee21ac8858490842b085400393e308ce2ef45e687510e3a23dc4358bd1082212540428b2a8ff703c418b42f18e3a0bc41624215800e0852263c5030db908562338215179a0e345de8bb505e2123e1dd8b2085e3104430b87510e3a23dc46d8eb710d622941778495123e4edc042808304024b5c33787fa842b1c742634195800e119c13c81950b3e0bc441d8919017a123c52440bd817a0b1c00690f90429123e3af876313ca28cc52282251a8222f446188a5103a1a1424782b490771d7c3b181890b56342c79c8b57179234346a0822511862074158830510751e0e2cb87050ef50bc60038195001a0b1c05e859f21f237c410ac84d078205f40d780c7018a11e40608597036243fc10a870b02a60bc20cac007032a1e0c48c8ccb04f2119c66389a312a70edc5a24919800e0b1c00687eb13ee16cc42683c102fa06bc23c84cd036210a40af816108b91e0e0ca800704f2246438f83b90f061c7c87c82790fd6119c4a9491988ce001c13c819512311e0e5b68d671a2235543ac82250f05254e1dc89a31a1a26d432d8d5292332c8c1dd8f009227229448f47598eb21a943518b5c8eb32e0c3538d2483d31a6c34c8b5880af2ca41dd8056832b1c74003800d21f209e43f58467032a07a465f8d01178a1a643ac41e9832a001c38e800d21f209e43f584671232244c5a78d03197628ac67783b70d4e1d3c2d983c102fa06c420888f703d2043c7a349138e3a400c3acc759075e0edc5a18b4b122627823acc2c512d6289c30986190b6605f43ac8cec923327cc2d983c102fa09440d781f51231244e2088d410b6605f40d888bd0b2e043c43f850d0a711d6632e870b0b2d0656003827908ce065465f8d01178a33cc5a986990c2e10446a08225253a18f20cac00704f2119c3f581950e3a131c1dc8759169e340c65d8cef044a1a9c3c1c74f010a1d6e86282b48eb3044c1dc81890e3a119c3a882c520062ebc5a58cb70b5a02143ac8fc103d1131e5908bc1177a0eec16241e98ad21c7423385972562101c4aa847f0f3a3d2a02bc71d00ad06560c485ed0ae206541dc811313763ed467740bd804e00a40f4405796522fdc5e786a70822021447b886b0929001e003859f1dbe131c23780070b3e0efc02b8937030605f478380bd0303060466240bd8b3e16842d48f071449015e263846f08e6001c05e8a4300ae06062d28a2080af290c26380070b3e0efc4bb8473050a015c237875b1352353c48984fd03011d6e52184c7000e167c1df897708e60a1402b846f0eae1d6c3c1879d2186165c4b689128f070a0413c846f08ce35444ce8bd51a961c9c06489130f06165c1ec850d18760c8c6a3861712a63502521c0070b521684263859f077e25dc239828500ae11bc05e8a250f3a430c2cb890d122528d651a8d0b1466168c5214d0b8b4a16ac6854a358b4e16842d48a349f7f012c04f44c7898e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4438e897708ce237447b8bf9035621a43f78171092606742cb8937036e036c203827921f20b1c23f89b505660ad409c84b7047e3bca10ec0070d621abc5ff821d0d5e287a10ec2a90106001c35787770eea1da43498467043a144c65b46758a1e1e92289c225022616a41db87510e3a0b1447b88db04f21fbc4418827126e26741a381710dfa0c8437881970a6a0e9c0f085690796182c47c85f31a41087635786931a56044c2d483b70ea21c7469d88f711b6220c413899c8107001c35886af17fe020c10e45119e8e22a210ec0070d622782041c5130f4e10442d380070d621abc5ff82a90a2219043ba80010d261b241c6846702260ee43f8808310da10442d386170ea21c7475b88dd058a23dc10e86c1114e220c0049187123e4edc29d880b0446227c33a486d8f4e119c00387750b4e144c20882a90d261fc404183b902261ac4000838d1282087620885a70ea21c7475b88dd058a23dc17788a7110608723d3c0070d621abc5a14513800e1ac45a5451180021ac4349846710da185c46084110a2227a44f7883b117a22949db866113d9144620885a70d621dd4349838d08ce044c1dc87f10106278c20885a70ea21c7475b88dd058a23dc36086bd114e220c49c821d923e14e410e92d70a22144c3d349e38d622d52460c71d0d5e1ac45ad8b6313c61af42d483b91d6d21b63a8871d0d5e1ac43498b591712279c5c085a7077221b2154c751000e1a4c2338d0b13e22dfc5cd85a70822250c1578d4105520a9479742af8822169c45e88c1114a21ac48f82af09292e6e3578bb496ff2fec1c28a8e93e3342c3a880070d621abc5ff846716fe361c5cd8ba113e2169c6b34d87922a001a6b3c3bb128535461ec92dc9a17001c605c6b1164130162e2878097ff1dd405e897296ff001c23386af0d262ed45de8bc7177e104430b883b117a22949db866117892c9e2d38942922b1d0c35787eb0d62194c32d8409048e11fc05d84cd062e1b821cecb53032b0e0c5974007800e06542d8879923b21e3c3858701073a165a415c6970d362c9a003c19516fe001a0fbc79d0db9001e233819503ee001c66585b114420f040be82511056165c13c8713198e33146688cc31a820ea445c83cb1229001e0ca8b7f000d230e5b48d8716d5001e003819503ee33445ff83b91186169466248c3968a332c2d8871f0e9e1a6c46e88a70eca207434d84f9198e0894342840d11861b825ffc1f7176d2fa62e288f897a31d0c1bd4bcf891221ec44383610aa9256e2e2895a92d3147c9ad45938b261c520fbc19516fe07da1aec71d261d07de1ae81f7000e3404679871d08ce28bc415827919d22d4c5e285a1076e0b12461c4b5060a020415b435d83ee06542d8800706ba230c4b4879d0f0628aa4b4c5b119de28ac1e0817d04a2165c3898b4f1a06336467283a9076e1a944b448c3832a230c5bfc79d14a313f436e48c386ba07dc0ca85b108de001c2338b7f14a20f040be82511056165c13c850d0e2635041d488bd05fe21fc14a802301224d940d781ad0102043c4618763076e44b429a48c39a82230c40e8697134616844cf8b4894a316c45bf8a5117270edc4f04a51972615a42b6857114a2147c37f838314152ebe2d08a2497271a5c38e8a25146216847a789ca96ff289c1e0817d04a2165c3898cf51696338466a83a9076e1a6c4b4c5a10b8a0f2c47a435d978207dc0ca85b108de001c4b484fd0f3a0aec4f983c106ba1c1c3bd4969977a1a5c2d8846713e62eec0be882b0ae2165c13c90f912d21c2c38786610caa2efa1aec3c102fa20ac0f783a912920d723c1c3c102fa1e0a1d5c0e30dc1024604881f3035d07de0ca800703ee0eac6808cef02260ee42d485b117262dfc27e91aa96ff2d3c11286a50e3a340c672874f0ae22dfa5c9c71d0f3a33945a78d030ae20894352874f16ff236c413887f17d20d1a37fc745029e15821d5c007032a07dc1dc85a90e3a119c5bf8cf3058a09e410a875107721c742d4869711b622942d883ab16a605c41128bf90d0a020420686fe96ff119c003819503ee08543ce875102260ee42d4871d0b622ddc34b82c511b609e4413887f075626740b88bf901022d2427c91210c092dde1c38ac694d713f430349bd98161af460049af8e8210fc2ae41f783ee0852433cfd3178d124687c9408842b13e436e41f792f616a438e879d091e2f1c4de8bbd178a2eec39388db0ae2239495b8a8a811b02344d74195832a07dc10a87990c6a306c1c18cce842b2edc0fbc007032a07dc10a88671456119c0fb879903d2289c4f08a1f076e169c248486793e607de2d983c103ed08560ca8007042a219c5354b29892a4d7431e4a6b8eb2044c1dc85a908ce32ec5a78cef0def021437b4993882202143f84867800e065410a87990c6a119c43381e9077216a43cc8cf3092232fa433c1e90ea2044c1dc85a90e3a1e643b288f7105a220c1c18993133a3b6210ac19908ce0854178c5a9179e2ca43ac8bf717fe10440428615092a219c45293b70cc2301210ac38d08ce08540f4848f0b521e645e88491177908560f485a916420eec5da82f11779065610a819514d620ac7a84a6b905637c210ac1951056085451082151996085400384670fd629ac5ef871f0772119c0f4875116de23dc4358765103a331c1128d15010a29c2535c1e914d6) (ReplayFast.packedGroup 6 0x1c648bc47ef8e220e9a0cdc5ab03350bc61788ce8892b0e1c49140a7800214642d785970dca12540538dff10161bda053c0010a3237fc00086e5092a28bc00085190b5e1fbc30b8697014e12545e28467197e2d4c042822510562ca23f7ccf3092b000428c86e5092a37fc3f7486b8e821c523f7c5190b5e165c40585f2892b000428c8dff0929015e34b8056892b000437280a7092a0e7438c85190b5e1d440f487ef11b6229451389e1044a1a14415c58324bd1fbe053849508ce00043a885190b5e165c0b886e5073a07a43f7871911b622942c1853d081a124c34247ef8e3232dc5a5819b91ee02143f7886b0335125624a80010dca27ca24ac0a700021b9428c85af0b2e37fc415848f0e3205c43a8846711ee1fbc4358bb5092a2c82405c80b08fe00ac012801f0b02385a405c79d099a492224ac085033712540cd840d021e150a178c5a5145d029e05382a99c0a0002053c6b1000216bc39092510f32296428c89770dca1d44233880b0e3e029c7db86f71a1233cc5178617077225ac46d8eb704f2209c45286bd067e33ec34282f1081a30a42a1832305511bde37b8a3f0b46298237bc5ab0b4a3482178c331077e16bc28c87210e8624f438a847f0c4202ec46080c0814f202c00087210d62296437280a70be6000437285af1db214642cb818312ca119c1df86b10e4249443cc8f3b0e3e1fac1dc8eb713461af413c8a13074e1c34388865305e1189e48a85a30b4a28da053c7210d62296437280a70be7064c65a81978b5628920c9c5a30b4a287a053c4670dca0efc35885af0e4249443cc819306621c7c52c89770a32227c053897517623adc4d186bd04f2230c67140a78dca16bc4bb86b108ce0efc39092510f321fac0c9889f066214640cb890d0be61bdc5148743127a1c5423f8621017600b4053886d05ba09e44b345f38ad215bc9ad8a22832f1b942d78977113e1c9c80183310e3e1fac1df85190b2e05c43a884670772236c47b88f11d6e268c47287ef1ae21af413c83a7079623d43c28197256e17cc32d836f25062b0a2f9c627122e335a0cbc5690be64a540878196913f400c198871f0b5e1c841df85190ea2119c4bc8a27077223c4456883b19da1d0c49e871508fe184c31080bb12d600b40538279113d064e38f8cc1130628c467a85ab03263c343378ad0922b34742d58a5a90cf1d0c9e4480b978a000437287210d6216bc9288799178e2f343f583bf0a32165c0c18467122a2ef45cc880b10ce284c1d388bd8e1a1c44329486792920a142c1853d084a385a405c6170e4e2efc433883b101619841af88bd1162193248cc919179616ac4fc49198b4616944fa49158662000437287210d6229642d792510f322f1c5e687eb077e25dc28c846712922ef45dd89150dee2efc3a1893d0e2a11fc31080bb005a029c43682dd04f2265a48ac5690ade3fb2461c743127a1c5423f8621017600b4460c0a7113f0b74436c5af0a32014c027854290171af441d913925ed1fc634c86971a191e9e87a93628def1a5c41d86611e611bc635288b48d830c8c99c462ba6d2144e99b88a8892708941118a7a891f123c4f9439d87722e4a1adc5bf22450bc61c18c22858f18ac86642b38d4a2d3a157c6a308220d72154c10f068d08fe6e18d08843b1af43978780833b1044948408b876e089478640578d362d2a003c5b714d5000623380070d261da435886af0002015c31a80ad033a022c50a89f6833b31045ed408b976e333c65885ab16d9015e0008ccb000e1ac43578bff00022884045805707721d4438f800700021a4c2338d59033a089410e86af196106763588b6e8117015c000800707721d4438f86af0d621a4c233808b033a0894658821d8b56021446e81ab10d229c20cec6b10d5e0ee438f846716e22d5c2d588c3122a2cc2045c4671a1a2da42d5891880af001c35886af17fe00043f5869308ce25ec4fb8be117ae2f7c38d8b23179202142d583bb0e4e22d446e88e310d21254249840d09b6116c2b492b71519000600386af0d621dd43b4869308ce015c0cc8635015a00040458a2b175a34d46d4819d1721022e17889fc8003001c02b80ad0002022c10e83b70d5e119c11f8a67055228fa11fc3b70d5e119c11f8a1f05531d4459340ad815a25ca11fc7690c6a3b6210ec6b116a61da431a86b10329022e35786b108ce2c843a88693177a2ed42d38943055e27cc6a0827912e5020e13c8d40800316a40c48751000e1da402b863503321c74357808b00021ac43bb87750d26119c0418113077223dc46d8883104e087411f8d2312d609e449b817117f232dc153899d068e0c8c61b421d8c6a0e72041c5a90ea21abc60583bb177a250c5da4057800e1abc3f586b10d26119c5ff808300ae29cc53189fd13d628ec11283b70b4e0d6a02bc6af0d621dd43498056833b16a44c940578b521c740ce805702260ee410e8225055234dc3a788dd11ee236c4538883104e0d1c37d86fd0c7214d43a58d3485530ee408985a90ded08762d489e51721015e2d48056833b16a438e8d251b562fdc5c180850e9e044c1dc8bf911ba23dc0b888690fde220c9588493033a35dc26d81e109120aec6c64083800e1ac43578bff056608742d382a90106119c51942b3843a0aa404180070d621abc5ff808b00021ddc3ba8693047f021408985a7076e)) (q (ReplayFast.packedGroup 6 0x1af444f841111f21bbc29c489f9a3634c43a28654814f022c5398d37078205f41d483ad04f2230c684821721f20f2c87885b30e36024405383d9166211bc97192211002170426b8787113e1af44de8d83076e3c82053c3c10b6605f45ff8edf13ca16643c180a70f3d2bf629092d094e71a9434b8b90932b13e4370408b932a022c68f83c1177a0e0c2488c20932b022c67948238cd60a82045cb8301150a963cc81990dbe462c36e42a18d4a1c6c15088b511e23c3446588ad0daa0a7c79c42a18542232c45188bb264a0a9479c46c18f323f02191c6610cde2bf20cac66f1fa5022e69b808b198a250c6748b4919ca334c5dd86a5044a4ef43958fd30cc219ac6718ce7268e0f6c60f81950646208a0cac1950f3229cc10ac6af0429022e045880b1fda07a2045c3c102fa264c7ea8fb50ae2168469b871b01163fb44ca8a73168e2d3c5978b430e56143c3a886170d8129ce11283b717de2eb4489c71b0ea2244a4cacbc117722ed428789951aed022e1e0817d132615c42d0871b14e6022c5a38b4f165e2d44395850f0ea2185c191866b274e1d32045c5a10e3608941db8be70cd64f140458d6294e70f040be89930e362f045e18a7317721d4430b866b0a1e1d346bb88e3176a23541908fd89f6b3f542d08d370e3633746808b53178a4ef428787510d2e185c1db835d11b610447da8cbf18520cc47ec4fed8f323f043838fd89fab34dc7ea4fd982fa16cc6e183c121e20eb41d488c321f20f7c10b809116613f566678cc3176e2d1466593bd0e5608943528fd30cc219ac6648ccd268e0f6c6cb4fd38e9a43249924f2b914621f49928f2b0a693f0635793809f6f1e648ea4893980e247a059c0b311261722411c6170ea21c6c28787a51142208c3428531068d250e4a18bba866f16cc0be83c108e63bcc19b4fb586461ce445f4f4fa57a44327a5c6b90cda1e048b593249e8f185446a4f41a57e265c8b447879e7244e43c34f2b821e34ce10d83548bfb13842fe42ab84360d3a150c6170daa0a841558f2b1e71202e699880a9e7b103431e4a15942a2f1a4cec22513393ce630b867e91570edc5a547a98d7a1ea215ac225056a22ac9924f3182a6158a797d2fb118502f62d9817d017a1662783c5b302fa0f04931859b13ca2d6a5f4cd5b1a7a1cc45f44f018ea2438c9b448ab903a22aa779c125012e06c2596cb2d22d22c9276fc5b302fa0f045ff81ed13ca166425081ae9d6f237430b931a98830f040be8c409c2f186439b86b71bff08ec3264df1884224ea6e1c5e308de1662275c4eb2335369e29c8c0726d1244e48988da9b37331c5db8b450eb31c6c04541e983d21d626c6c4050889361e38d8f0c9aef10443154d67a53246dc0d74d37878205f41958c409a671a5434d8b509a570c2c5604d25879609e40cf4d238a4210dc2054d1f8656195a68ec6b906161b52686c5210e2932ee43f8cba9a17119c20684aa997730fc29a4c41a1e243a261fc10f06a1302e29a899726752ffe1d692a707512fee1858ac49793168c2d08bc897f31ae4399878097ef22d4481878097db0fb487f4be18e9e1d446de4bd789aa11fa5e6c5a319612f2e47488b30c992ece26d8ba38b8217e25d0c4f30db92e6e3a08b9a852b082414a4b9f887e2ea25cdc43f0cb12e4e0d681b101c202823f4c14f0fd12e3e377835c9707177c1284b7f922e2f125bdc72d0e5230fa1c0cc4507022baa5b6cb5d16c730a41c08ace96bb0e1c1c18a9896b713542f546058b4218125abc337074d2cc6011821905160322593c6190d6e19fa539c72d0e562e7a538c13506a129ae21c865a8637038c18d4a638d721eca19cc3a9066f0cdc19c802c89230cc41ed873f09210a5617b829494b31da43c84a378b464cfa519c6b9273928561db8b54902b205434c869b0d2a2d7a509c6190d7a4b2c97b497592ea1a6c34a8b9493fb27f434c869b16c127f65c886a71a6927d62e2856f1c924e7249dc5bd127527c635d86650da527be6748383183d279606181dd21fd00362d981b1035a0034237922493c7134c3f589b5812203224cec71f11b6237441381ab068e0ad4040932c932f043c0f081ac93270cc41ed83a892f70cc41ed83a692eb36e43508b9092e71cec9e4496f844a4392496c6150c0222844538d7110f223a44d9892d0a962fb240ac8151a661a9c5c7496b8e5e1aec2e292c4902b1a7c3508b5c9017202c350869d1705202e6d386a5171d18d640a88e285530edc5a7419b800216bc0cd879d0a32165c40584fd2491066e0538bc1014e066c3cc86351765074e35892508337029c00086e513860aa40cd8d01077e1fac2d7851912ee1b94672896b0ad215bc94a853d00a20fec23f80c701820a140e98cd892d728ac672871f0b4a33bc65d8d030d46272c3378aca8337029c68084670002029c28c85af0dca165c0b882a913861c7c3ac819b0fd625ac2b4856f174525ae2338001014e14642d786e50b2e05c415489c30e3e1d640cd896f07f64d4423f80bb099a26645158cbb169e02142c18f3d1e8217d4787419b9b36347c52f8b7b0e9e066a4b3c5190b5e25ba4b2c3b71699250e1db8b489283209c49cc6fb068d24de1db89ec892312441d34917876e2d4a48ac7430c421c52486c04901c6027244fc70f0e16227a461c3ad21de0ea2460d0c90e99227e122865c9057) (q (ReplayFast.packedGroup 6 0x284c67d46e5801a0f0428c817d118600ac4e441758122180c198800d078205f437283a911860eb487e81750b9a008c96e46038122180c887800d0b722a245918103025205a2591c3c122212a260fa800c942b1cbc6c149c98b721b94952859a933f119c341484d817202dc1f64787844a088c544478383ea1842301c00d0b020242154c4f5245902f630b867c812302445b2860301230244154800d0f3a0f040be8783017a0eb44268bfe8c6b0bec1f642a99882202c3c383c102fa02441d483ad16460f2c13c808117060aa42d38635078205f41d688c305160ea45e18cbd14d20e0c1ec8c268c6b0f043c38c4102fa02441d483cb075a09e4591808110160aa43b1866b13922f046818b4f133e18d49b142a9855228525c9c7430ca9285638d8bc31a0e2d441db899f0e9e4312154c66b0e3627245e082a91396340a4e4c66b139228545e382b516a92e0e4058b830ec62edc6668ccb168a19ac15a4b83999a332c3358d9a96eb1ae497393628f0f1e1c5b28b7496d316148da4b65801a16e438383c10f3a1dec7e0871316d22d925bac7870c071c1c00685b907822dd435a877b001a1e6c19887130b720f040be92630b3617442e6860308fe06bc5f6801f0172028219bc71302fa0cdc2cd4b758e262da41988713001a16e41e0817d24c6166c2e88bed017e0cda5b4cb2d00192d961988713001a0f040be92630ba22fb405c81f526c12cb62e7926284a3172c1284b2584424392591c00d0b720f040fa81ae8f0f024459181e9001a0f040be83ad109a2ffc3c3879d017b0f0400685b902fa230c00e8b9307520eb417f90f90056008c05e81f50b9a359c308847f02ae166c385837a8f0f34041e0817d075a43e413c88c3042e00ac1d483cb001a16e405e85c10b9a11fc2cd870b1a121e1c35e86b90caa36d2426c00d0b7203142e8884d100105d61e0817513c91e0e357800d0f3a0f040be87830046230a591c00d0b720f040be83a9075a0bfc53485d103de20040d7849b0c1d29c63988733189d1e0e2dc83c102fa1e0c1d483ad21fa17342e892dc94d30f04006817d118643f401180c908de1734400499787ba1e42455c60119f51bee0fa84ff89ee46fa248c73923750a8632f86b7054102b627f84ed01910246006879b0b72173c0568782801b0244670800d012233ba045c20922290036534809114e2003404586fa801b022c5348491001a338c2d0809107822c8c6ad8d3d02fa3c1c39385c507520eb4286870b079643e488689051116155409d837a801b338c0488a691646022c1e0817d0b660ea41e5800d0d362da45c48b7522d2265c4ad400d878205f4461802309220ea41ec83d70796022c783850d075a16cc0488a6916461c643a88c41177a22ac47b8be9110614d408781ad001a07846b18800892302445348c4109212c8e4d48b038ade34f2045c08b012229a4538c3310656124676c8bbc81170f04248808b14d2024476c408b81222ef41e08a71011529a60488cf2937b04a49974091812229a488789bc94d3024438983c102fa16cc4de8f0724c6166c2f181290b7a150c0d8849f059d0246671809090331d0438a80a78c3e4f1a048c0a71032024477a49e3922a00b240cc0910cae2eea37dc6fb103126d63378b02933b107c2a1488d911a1552411c10f1a6d1f3e35c8822832b1a5c1108194858b04ec1ba409181220b1437dc3c102fa147c12885b30752230c2cd85e10bba0f5c011802b136a11fa048cbef1dbe02441628ce70efa31041e0817d1e0e0ea446183ad0a1a1c2c38783cb07ae0f64011827921f21bec41e8b450b421f3c34b8b4e907b15bc2b88b648f9f2d145a385c50f0a23d453489048df71bec2d087168df70edc11286a50b6605f4393874f0e360f044ce88db11f21bec45285c10b8a18e42cc86610cd600044f1865d1b0102465f7809089434d2c47040919dbe0b143be8ce718820f040be85b31e0e0ea4385870f07960f5c1ec8091164a2c8c2b7895b132e2cb2048c3c102fa0eb487c82791186008c1d483cb0b661a94250883d0b422f245ed8bd301221714064878708de1af42cc87cf17b120f63be874f0e3622d446e88f5120622e42e0883d26f23502250cbb91e822eda162c2c50efa20645f784a090330f040be8c0b04a11286162877d18820f040be85b31e0e0ea41d68bff0e0a27940e78599017a06bc00084a110310b161628edf07821b940be8b8318153b7e5f782c49ac7170499d4d37881a1512673c0a719c7443c5f7c17d17dd302e2f08bfe97df0f041d487210a321b94783878d1e5d2f9e34b8fd2975b15d493a4b79881a24ea598cf3b178d2c661f683010cb50b1604582c51a05245e3378b18858b029c0458cd10ae216841e0817d075a09e42d987190ea21a5c6208a1511b60b1443f84670b36200428685c11815029e0538cf28ceb19d445040a799d2022c66785a11a6e29cc38d8be1078205f42d989bd07520eb405383cb04f22e5c5958b91122e0b1445a84671206166c3c2851f16f126f62d9817d01160f04389870d06623c1c931859b0bba17845f680bf01720cdc23f87eb003e2e4c05081af02c23cc2053c0a71a01227e3a29124814f05f41e083ad1186085c00e90f904f20ea417f83cb14e61c6c0458be1199e168469b8b7f11b621fc2d98d09014e02f45c985c113ca043c3c38bed22d2) (ReplayFast.packedGroup 6 0x96480352558b761512077c60701de182a928c71d0b5222d26d0c66524a22c2c58d865f162119966d092551612199458252558cc219ac5874da18cd219bc3388da0a4a349446d686671b454946331866d1b6945d60199174a49f07541d191fca34b4bf487d4f5f83763d7a8bac26700d5041e0838150a2430c9c1cb511583ae061a781c07d00f63c0a6c5c1b9234a04f25e5c04504650b4e06d82d296eb083c17e824894ab362c6a985711b4511162698401088928ce26584bf0bf127c623b9220925b16b42e7859691a730641c18bb4912b053c0b64891825e0d5a447c4b909cd211677a802d02360d42420c3bd06a91fce2da85030f3a49223d6c50f0ada280c29a467f8652448480546778cd61a74326c71b261a1bb43758f0a8be304bc2c1854088131c3c2cb859b08122f5a2f7c2790d191726989910c8a931cf4261c5df0f1d1216391911488d3187432a43f78cca24b21eaca550d110e462809174871f1de429f429788fa165211cc58517b508161da88b48393186435c87270ea21c641c287ad16ea4ab451981c9040a1b5446588cd117622c433b867f0c961934176854b04720e3c13d83d5052e21021c7c2ed03920e4445a838f0fe50e462a584c30bde17244488297a2c60a5a102c7270d7218643d692ad146607245ba83850ea21c64185830904b2193445788b11176233433b867f13e2130c2f8820511a615241fb85c9111e2254422885d07aa11a41c78485116908161c882050fe71fcc8c34b758c321ae43938b750e9a09645e54ed980a6412a3c0c899120617e436587809d6f177c76c48638e363ada147c28f05020032408c1cb01de4572004c0dd0cf60bbc25c807b0012218c236400990221f4c004827ea49b449c12647e7840e09220c5c03101ee062c06981730fce210a260c2fd01910a5e26083f50859085e14b8293042e1a22925c5af2799491e30e921aa48b07ec0b652438ad2490c4d5522f8e1a1c2c0be9263078248ba24ac98b092a252228ac0f50a2a15521d4c17d07820ea2921c5bd249d26f62de89bca4830c941d88396a47b160c94a523b8a1e154a91cd0e3276d48d603280630e221c241bd523386421e92918d3150e9948b63cc9382a45721f49ca5229877e48f290dc6ad2485482e119823124030f0c88d498393062f1a497c72f125d434e2d990d29e731aa434549978f32265a591c09b16452fb61e28bec817b1a5c05e41758b6605d26e1c5b11b85123e34b8f38873b0e7424751fb8d2e4da248ec3bf1239246e355891aa21716b4885499f8b66267a8eac3bd251932ae3a78caaa3a316bc95145d58b6a17522ffc1cf0bfd12be0dd921a8017016c00544ad895e1dd4256502f837240ba84ac07b2129472e02291168de31c6c37849098bf2242488651bf887e15f423151bb8e364c2a306c79b0b5a18328d6c73b0f2146ae2bd88eca33f0f0c3bd519b8b024f82306c5cf0c1923fe47f9362a32f1a2c057865ca31b051c1bd5183829e1bfc389927e8887110c5d440df8e161c3408640a181be02824f7c9ef177545e6388870906f11f9e3f387b6a2b70ddc0a583ea942b1c9c50a515383ba0faa8a3d15f02c944e63a18658a25b0cc444f4d0d8e8a34324b7d3df12dd448e16e82df06260a6a532ca6517694486103889ea22b0ca4968511184f60ac2885c5cb25614416094935299571d4c3a88caa92af1d044ab50ff8eda06ca87ed0fd1a9e168c68a50fd8b42169c69050f583ba0ea2879cd9b219543be5a285a116912f362d08bcca1bb02d405f8316a1a70f1408f817b036111ae1fa867b0c9211aa4cfc17b133d432e28f936aa127031c84950c985ee1a2a861c0c3231942ee85f82fb062d424e05d8316a0a3082414c504f876620aa116c0270459412e1fd802ca05f03d409f50198762454a809c71306a1251638f8944942b4f7c50a500d8e22195a805c14f113e49fc7f6c30104953c367868b969fb311cc2554a6f8b66149c0bd8a6f17ae166a537c5b314de165c23f817b01813f560bb85969f831d0c6cd87149f6b19ec23543f987f23bd27a0cd85153124ce49981649e772ee4798c38715853cbe38b8bb69e43417480d829f20853c366de827b195d3c1e08f802c9deb0cb4197802c9dbf07748a34d9b8666366a76cc51f14dd366e19a802c9b0b0f345554d67a0a642341c98fce9ac717ac26886e09aa306840d1816e9a6f1e043978cfa9a0731e41e68c2899cf17045374ce382b64d941ba4c9f82ee07b40d6423f847e2f1a620c14b02cd077e0f681de9817026c99a4bef829e0dd25f6c12706ad2fa63898376936f1c7c4db4bdb83ea182211ec2e504792f2663583cd18352e0e977827704e609847654b6581fe040438a4a718e4e29c25b1c1d10bd52d760f98c9e964716fc9054a899dde206c7a14a6f8b661652534c98b124619a44be49e5870e2b324cfc5270b2d25be3948d848df713b4372cb63178913b65ae8a6e866f0064012806100ce10a423041ef876e25ba048c0910ad207bc19b428b999615b466c41ef866200341e0817d03de43f41d688c3075213b40118d5083df0f040be83ad118607bc1458a68866f024400686e50ad213dc19b46e5801a1e6c2dc86fa866f00342dc83c102fa07bc5ff8bed017e0cda0f7c00d078227940f786088c0709e44cf417582fa166a048c603066202440ba86e49393)))) (q (q (ReplayFast.packedGroup 6 0x19cc226843f1ba626a46b78d3ca5973c040a380210e021c1c27992c591e60de2960c3790df54afe26d92bd8d624aea5f8c56d17e14aee3b386dca573126c3f548fb8056007c47d500786f61bea0c1c18300dd004e036800b002610b275ed2b9200e09dc75e52b984d609b476952a9a1da07541d34ec183e2182213ac1f10c1509a62d085a513ad0976084818684ab0954134827504ba095413482751d813b2e5458493158d09a612a826904de095c765425d84ba3af27e6c6a921921b7a79fcfcd21123e9c7fb81e71e7d343e2d485ab1a1d4a9e2dc81f516d117f62d185fc8c0b104430252438a1e15b429a51b58afe46d2910c5b923c143463cc8214a0031acc868427584c609d41379000a28316b42cd4ed58dc24f0436e4ec99d9219ec76a4551a2c610ba219c8590fa504fe0df80f90aa210cc42a87df027d3cf628686f91e7a4972892c7510d3216ac45a5115805214949108f31a22a1652493c9f3145a249c4e948c1918247ea753c3bf057a0bec1d681d50191365e52685a114c129162d285a114892d5e1df8339050a2d5a19cc02d030a0ce26a9c46f0b9a16526a2c289077e24745cec2dd13a3038c04f46e5a1d2475402792a28703181c3ba86dc83db15bc0f640e781ce1b941c08d528dcb2e746cb8d45070e0e0c1a280e703e6044c37f810f0ee21dcc3728ea713a12e766cb8b9d1a8b039c0878d4519b90e0637283809d4f06cc753857d1cbd3a9e3918ea68dcb043c3724d978e462ee4073810f1a8b1c8c37d86e5829e1b924d6c41123f51b962be816881cf26b466e876701ce1dbc37386e503e615f475649ad9a8a039c0f9872317722ef42be89ad178619ac7564d4581ce2e763b3876f070e2e743738acc973b0e1c56383870e422b040f98343068a19dc33585a11d5a15f42c28cd2951f15e44eec5cb0c0d26b63b3876f0dcd26ae029823281cf039c391891197721bfe7988cdc81cf03b4087857d0e021c8c38386fb224a019493589ab01cd07ce087856903da450448889ad01cf07cc07343818e421c8c37f838117bd1bfe3908d970e421c8c5ce83851519039e4ee87230df607ec0a780e702d507ce38087070e461c140f986fb029e49ac89286ff0ac60c0426b8a8e935b45044cdc7231aa635147f54911a28215a4382899b1222490c4d6514183da07e42b487070e46450437d89ab24d549666ac822315d545060f681f5254d3c0639186fa83db15a408781ed02dd3a9e164822e83db15a4087872302d207b46a9814f0df507b629781ed1d4e11547494ea783da392c2b487710ece1c8c3088ea71c8317dc7f54d3d8e421c8c56f8d3d04462f4a71dc7210e46351c570822317a9363e8a08636893f127c2144d798c2a4c726a9c721198535162b88cdc980307c42eb860a95231a5c78049ab93561c04383870513361bfc89285d3060203224d5c7710ece07c40ee860a8bcf179c9c4446b9c82393471e8e3b08d6390a3f4c5690e4203243f489ab135913463b3876f09a21b72547cb5d0192075c92c49dd8e021c140e881cd0ac11fa64cd87e90191266e380870500c6019c2b147838ece1dbc26341ed8ede07b4191878315ee2bc42b8866b15de07dc57a47838f0633720fbc50303ed1e0e3b3876f0ae219c43378d6d098e35e2191c721133635120f6c5691aa607b460085710646354c391878302262a3c95d866115211e0e4ed866125762772191c7710ece363c3c18afb25760c8a6c7d2bb1b42140c1918afa980307b456747e98ece1dbc5d041ed8ad2363c3b3876f03da1b74372c7030e021b920f6cd530cc619bc381870103da1b9695c8da083db043c38387670e421dbc39184f30a0e13e419b92bb1802044c53681ed01921b7c8d082fb0fd21b920f6c7010e0a05340f692a90ac54aee38187012571363e6c78cf2a5531d9c3b78167089e1b726c7cd530ae219a43388d8f0cd21d9c3b7843f1b424aa436e4d8f8e0a1c042b485630e06363c32992a98e4229542818da09b1f1dc43b3876f08c6056430886dd1b1d354e38187010e424aec95e8d590cd2354c9548652a57b1c0c38087210cc619bc95c8d60a5771c0c380872115c62bac3308ae5257310fc32952a98e4210fc6a9499b8e4234f43378ade8a0b14144a7c1f90c212446390872313362444089894ea54f1c843918cc31772044c511516d8e661d3c1e683b522d945ae956916b27494a96356929ca5470a2414882309bff1cdc6ff529d8c3a1a2a945c08f05bd47de39083c723ed197632e928b06d61c5294bc301226243a41f2528d84424e92945c30110c14a1e5b2802ca50b48849e58594a2230ecc888527ba5223c9287ac04901493b8e196834e900311dc40045e98e7a17a43c9486783ae43d2133c73b0ca9096e6cd886684ab09547718ec684ab099c12d8255202d099e8038267205149e63ba8777035d389e28c8331030a389a93bc51724eb1d140a78562a4e31c842d7877a911b143c39887850b8a15ac44640a18b021512020c041014149b60259298a0ef368483b5101a72a143c8805267879a0c9c1ca45938b260eb292fc61d1e7149762de8542a4b31dcc3b881aca05f11cc2054be98e162fa267eccfd18e60f3461140058992001220cc54f205d01ae01a83f3090e1064065806a8fa706ec06d87d2a4af495c139826d04c2400292bd25704a609948145257a02e) (ReplayFast.packedGroup 6 0x121c74a402f9d1a121c74d4015804a001415c88fb00461c0c35880151be61a2c0178def09f21a02017cdfd05721ac4381868b1bf2379438083130cf600bc4738ded0ca6190c4e3803589e6214a017c7710e0a072c0e88596802b0a7406588df004a001415c88fb00b21c0c18986b1090200546f98de51bd601f401a8df90d1637f434082ef1bde0fcc42187b5109e216c96781b511ce37b200ac481004a001415c88fb0046005c18a829d00d602a405884871cf23a5433d82ef005e210c3da8807109209fc00a846c816300bc03c80591d3639ec75082ef1086206c3da818910b606d428181fa81531dc439087230e0a00040c4881a80d70ae438186b10d15000623f8bd7018a00040c38596800b009401180590ee60c5418986b1053a0b746f08079019600bc42188df10361ed40c492bf1cba001411a8e671caa398424384cb1cb213348e78e25038e216c17a82f31ca6393c0e7806525b900ee26d92ba8063012409c4025a57e009416482bd1ca2008c38183130d620a7472e80050d16399c177803b1cae1324018403b8ee21c1401d402585920af472880230ee21c0c382831506261ac414e80a90156035c72e868b004a00c401dc067257246dc2ca40319caa399c73187030e021d9c3648e570ca60fc49678643088e214442b806504962e2c44b91b703fa461c363878f1cc20e343bf915f1ca50096390804d0946027c21484f3004a2d72011c3130046034c0658e392302377a011c03b00d61c84189829d0046397474691810572014c6f988fb1096237a011c03b002e1c84391829d02e60c8c0118e3f1bd6206c0c4819127da383a011c2b911f61c8414e80530852120401188df1bbd008e39180530466081c0118721057223ec2148481002e0a74364844927da237c6ed803110861efc42384e7066e02c40c58ddc88931c8447d842909021dc43b9829d031206bc40d8de3066e21cc3dc91ec866f1b2440284e71bee12dc0eb885286471c843918e391caa378440d81890322381c131c051027105ce01d872105923954026817307f6127a0b9c03b059239540268e39002e1dc439087230e0a0c4c3648e5902e6210c0188e070272068c2cd417389721ed43df884f108e24c42738e5f090211241918e5722c2398c32086470496393a01dc06b06260a743648035066e00ec1648e5d10861ee43df887302e6098c72c41738592397400b86c9108e201473085911c5e06dc39087231086062c3da87bb1c0e1f943fb80490272062416981731cbe03e40ab8e2480770a74189806b066e00d400b87710ee61c8439186c9007637cc6f088430f7e211c4028df704c637bc2c88ddd035e06dc0c593ed1bb5098e241888e8077005c14e80350076098c72e403b806a1c84391884310361edc0c481910f864fb401d8e14866f00d471c8e452302377c131c03b23ca1f12035c0590e061c0418986b10d9200140358e391c7e39348c082b9006a377c47d8e3d0d160bbc1318e4709f2113434086531c864c1c243846a84c739341778ddf1c7e15a47268721053a13e42798681066e214c72181b5098a121c3e0406b800a1c0c38083130d620a7403586550ca601942678853089a098c72a9181040e487c6f5804f103606447074263836a0164381803504c60af41648e510d16399c17792b91cb24e844214263806a01a41318207225e487c0278c4084c706d40328773053a397c16e8de116ea210c40d83590f6a06343ed8e2f0296474c7128e610a9a050a035c0590e060c4c358806b00ca4c1c1259309005607f4728868b1cce0bbc03e829d09f213cc34088531cb206d433d84c5101101ae002844700d6008c00c921e80d71ac43818005088e0ae43458313230223ec02c829d0d9213e4279847f10a606d40358e931d6237e474f8e73006a121c26293b080d7191474a8e771bfa3a84131806b090e2b243308adc8c8b191456482631cd6378c7348e6f05de0fcc2438fb48c8b01643228de31cd239bc8f182ef2741111e3908e631cce393c72a864504c62c1457284f908222b62002c7030e021c8c18984f9088e194c191824b1356398c7338e571c9e0bcc131800486471c8400e91cc802f0c8c07d87230e021c1c18a86fb02320de4324832301f6005c03486b102da4aec18980270e021c1c19180fb0e461bec1bd824b0e06113432946738fbe1eec0384649839e1e0c0fd4323802e01a438387050646051408681cb02c90c8e010825790a613cc95e41ff8e421c8c0ff82570ad615bc5ef425783fe1c8c5f88e3a83ff07fc71d856d1b22088c58041ff8e4215ac2b79258807f1c043838723200d005e18a86730ece0c4c35886dd0e46485401080270e061c04382844f08aa140c27984f908b2194c064824b036a05142b180171d2638a47458e551d1e39ac42f854f04ae2bca00bc7010e0a158c38186530e4648540798721002e398c7128e5f1cae217c2a78a550646104468c40178e061c04329803f0fc23c047588e2b1d2e39cc1ac805b027a0fc40ff86490fbe25fc00b47e18c661f8442fc85f0c8a191c74c485f9cee190c73647e18e422c1452a82571ce119ce00d8723242a03cc01480270e420c4c3648dc91e020d640a38dc5257e37446eb8dd92596371c0dc813d0fc244ec45b850309f210a46e686330ce6092c6e5864504ae217a339cdd70e061c0439086410ca6)) (q (ReplayFast.packedGroup 6 0x7742f544c58d5a0a2434744b7826e21b41f944b3845604dc1aa44a39b2e16a42d28d4e893f16f404b84270965121e3598c0a88db1c443848376801f0364007446b88d640fc153901688d70ab4151900e88931dac87f444789364a6400f8680885b1d0c1bc43f58d5648721f9c32b10810da610381a4866f15bc2b88cc286474724900823285eb0bdc9c742f396ea44bc16e42ef8ffe1ef2176d1270495004e1fa8550801f0ba48aa400b897606e42a7800b001e004a005c1b90a9e002a085c4bb10050426084810b04ff193c328871484df1e3c3848688839706f40e5400b801610b212bd2fd0535093e06a917484071f8c42c843083ff078409d816483fb07640a841f3908e1f8a0f6c3f5085d072e25e8368838f01848d941c380fa0bb48aa41a587fe4b620d1c1c50f41064606e86d109d105ce0a58378811f0f1c04781b2802300440b98b20831733842b88cc682e700441d98ba681cf30841e68c7081af340c68440cb9a0602c65e48571183e0f3463740ab99a233ac2b88d0881530efc954407180e20a9c14f8efc80e33be41518f7680d7333c5178113178901666cd927e807f027c16a403d8e8a1582017c74524c100962d98fd4802f1e642f44011876e0ec459c40058b7e12aa000c7010e0e00040028f0100220dec03180171b8e073412b4011800a000400b8dc71e021c0438383150626019495e84f3239e4b12002c7230df6009400b8723005e00f40ac80051c060044723403d805e0094380870702d20de403081cf04ad00be3b386b108b21b72012c061002e1dc438087070e461c140af815502c62da472386fb06f60de40178e39004a15842b1843b03ba214a01ac3f1259d005e00b92bc805f011401d4017805e005c00087030e021134329930708b2375c6ec8dcf1b92190c1368ac8805f005c03287710e061c04383870506261ac401792bd006a113c27c86532612092c127868b00560de4340918b0b2900d60328f01029600d2017c1e1005e05b201dc723040e08ca008c0111fd5005e0f080010ee200fc03180171e02052c4298b690e463fac2798dd10bea13446ea402f80c60004780814b10a607843918dd3000a13cc7208dd0802f00fc03181e10e4605540ae8005002e386437d8feb029617dc42984f31c29005e0f0803f02ba0014031813b0e021c1c39186fb1fd6052c1bb88530796005c27980e6802f1c043908723002e00bc79740178e021c8c00b802f911a00f411f4019a7a6368a00bc721199d004639081f303da15ac667400580c61dc43b386110c1613d40ed885280031c8c39080170032004401782bd000a0c54189829d0df609ac000815b239e07340a7803b031206840fa80251cfe386471a8201227a47cc3ec87fc807712dc13580330ee21d9c0fd85ed09ea181c26b80590f9a120403884e50f6e1fe401d405980d21172000c7230df61c8401780690ee21c04383870506f20dec0e791a100b217fc0fd859508f6354c23c800080b3073c38081a1232200f626893888063007404f402f834a00c2008c0110ee22da2008c01900d2005c3b387210e461ac437d801100620594031814b1742214a008c7230df60d64002826b00320af40198069053a0624017801102ca068c01e8e2d1c4619cc8a5403d84d600cc01e8e21036e45ca01ec1b922e50046135803302ae01c43da87b722921f543fc80591c1644f4008803c80b30d6413580330402080c89e8e091c060dbc9028e0c807739f489f8e14805f06243918feb000a09ac37d8019057a00cc03487070ece0c4c6a8816d21da018c0a5814f10a60094723802f240a3a8c74391b9228900be3b88705134a13542cd402583fe266a00cd2bf0d621dcc002821b05ba005c3908723062a0c4c14e8025007601ac09c801900a202ac06588df1036478c3da802f25f201640c68e4b015238fa02cce31015238da017c0cb00f201640588e851c8a00bc0dd818d1c6616447548ea505ea132c42d40b1819601e402c80b1090e02a474f8e4b1d623a24266818d05ea06ec8ac8e3710b6075c2658eae816301e47418e951c7e06ec17a818d10b638c426591d31d2102ae6f58df9015309bc3198ac680d700cc3b88773031206bc40d8df31bbe37e4137806b240a37a2035cdfd1bf21c0c380876703aa0e8c47391450ca637b48e98643125100ee0b0815300d6073c01d818903ea206c6f98df503fe13cc3f4403b8e421c8c09c801900a200ea035c7010e0e1c8c960403b8ee21d9c0e792dd03f613d46f986070196237c26a802e804b1ac43b9800504360b7402c8017062a0c4c14e80251c2a376c03c80cb1036478c70f81890f6a00ec70182351c36132c0358e010386216c17a82f31c1a38240e78065055207ea035c503133100ee0c48079031a380497c8e0d03760bd442d92270996384c2c88e1a804b1ac43b9800504360b7418a829d004a01a438087070e461bec1a2826b09e624848ac814b258a0592012c7210e4637cc40d81890322063c7228e3313320d14073826b152a2a342c2856d1d450016358803b000900560298428800b009400282b911f61c8414e801500a610a424084f91be6008e06588de802b00940118313002a01ac6f98dfd099613246fb93b5236d01ae00a80ab002e008c0028025057223ec14e806b11be206c2408189015200bc11a80b11d42132c74e40b1898a) (q (ReplayFast.packedGroup 6 0x38c451885a519d538c61df8e2918f638ac38c83bf078e2ebc2f0825d241a05c4714802f07860ebc3a988f1106a2f1c92083cb07060de46154e2b9c5234241df83c7175e178412e920d02e200bc1e183af053a436c3a78ce9145e2f142d2871f11e220d446b924118520f2c1bc427f8ee609fa6dfcd031b7d38861e1811513892ebe28f83bf078e483493049f98b4227e24fdcd7125ed06060c08fdd0d9a3fe20c0c6d10d963f8a01ec1810b522eba017c03d1c4200ba01ec9fb007a38aa4fdc773077e0f1c708802f0bc238d4718851f1c6627c44fd40239de2008c7a24e338e8a38ca718ce3113f538d627c925a9c67483412e82ec9c63147c30e89f104ba432a717c04502c938b666486bd199500be28f87791c220f1c1df92b1241a00ba715ccb70d3a32f2714c76d0a9138960a493a29c47172c0034bad8a3e177c9f8873d241a158213fc27f06f522165d684951bc50d1e4428346807b15f401e45598ab2483495840e781ce33d201ec6a30d3e33c401e8e218bba17841e184951c3f214c70d47fd90a61db43bb86e30d16141c3fe4e1b8eda1ddc36f403d8a3e1de41e383bf2562483401e8e1187861bea383d10b0b96384212bc70d0e0e1c4c12b4e198e221c348be86549c2f3cc42cd4c518e5a1c9c6284c6794e21ce46334de3823a04b4016425b828e096a0cec6a30339346668c8de2911f1d04447400b81b6002a602c7311809385623991149c271a6c88843d58d520f52537c02714dd383e2bf92aa854b0a949a34dd58b063752323c6b30c8d26461b789909c1b0be412547b98e821ee2045c2c10115382e02291c889670f0c259499d8b762672704c61d04cd381e2bb9276898301942604a158efa285252ac79b14a9380e2d792528bcf1cf42f34e018d52487203cc0791e0537f603091ca9a6f4e7469b48d98e3a23626fcc6b1224535de34b8d769bef1a5c7a547cf8e9e1f3a15ac6a50569244e35189128c571a5c3154b298d462ca24e5c719139512be06c84ae94df006c53742a18ea20a82152d391054937d62d88fd892df1c9c4b744ff8b6e13fa64fc5b3193d2e862df8ef2922b1e645d047d78666245208bd3850fae045a6f9c04f222d04ce38593f6824304cc09080a6800f1e740034dcd8c2a19842b68dcc9bdf06644d293469bdb168c208857124f537ae0978bac9aab2b9c3378d549bd30c1426d86d6980f18545ad865f180e1f926f2c6b123ed378e00686b327011c962be87249bc317141e688f89bbf1ca433086a5105537762f193889b9b37349ca4ddb90561d3437993729bb311948898462939f14344e786729baf14644de4dd5825a10942a048098d3e20226e9c2450431374638e93109527107429e44a189421d320cec5a70339225e2c28a928d8b225c3624dcf82e2442a6e6cc070c6d372e28c886d226d3726308845502cd20a631c88291a65371e5e18c27070634126e2cdc51b6a1af46dc4dc58d721aec6d94da7966234226cbcdb71b7e1adc6de4d938e82158a159c697056535be422812b223506f60de81bb11fd355e66881131461354e23b87690d1909be2f2826f0b3216540ea870b0f2d31d606485e318ea09be3ba876b04dd31d62cc859523fa1c2c3878c750f2e4b3434840258bc2009215bc3bb010a16ac86282b6855b16ec29e4071855a01c477d4d518cce385a69ec291043134ce19283b1068d230e1e0817d11850bb61bc837b06020bb268cc6ab2701310629590cc98171d4c19388d4936717044d94c018bbe147c932495ba23647d409591c8927315ac4ad48258d4a08944518825127218e25f8c6130d152f7e96d870f13e11e8602f87a0979315bc7e94b8b88da19523f6c27b0fd92d6e2b584d6964f42bc130903490af477c8b7485190ae2142546c51908ee4a142a14a558e7617643c749e393c20ecc50849c787762d224dac3bb076a2d021fcc06707f1256638e8958855b02040388f75055a3df24d5d01104d63b724d2c3012379047e098811f014d028e07080a2840b1d4c102499b8d72123a4c8c1d906020f924bfc1af009206b2498c04f009606c2494c27b0bfd248646d86f30c6d23ee2088da6820304046ab4485865212144f148e780923ee246fc049013d231e1908d32916f1e74950488f8afa4712431cd0318cd217e6138c1f118e306242bc2611d79214675e825f04a63b1a427c6ab27350a6601593c30531212e23b91e6909315c441548438c4a4b6a3d0c03509921e82420c027003608c240dc6ad05120efc16e480989c21b4a403c5ad23c12016357879d2181200e34b88628fff052c19889908ffb0a0c06447e987863bd41aa47e588224eda3f0c42725bd1f6635584f9042a1dac25a47d5865204ac1a947c58dde1bac2d493108f870f1c0d647bf829e15ec3ad8245048e1f043df85210882158a3e0c32924d615ec8fa90e907d61db43bc8c008f7f1e0c3b847b98c3e11043294783809e01140b54771805a046c905475b8652227a382d0e9217d11ae2bc855e853f11ac7998f1d053e3cb2363c4f721bd19ce385871306f1192634e865f0c2a1b4c9a786368c8f16c4321464587761a9c04285ab0eb5190e391919e8bff1a5459344d1866213422fac42124a913461e084d08bd319bc57745518ada135a272c5bd0a7e114c92e44d78a1e10442d3853289a3498c0ba886716b5133e4da8d928997) (ReplayFast.packedGroup 6 0x3e842fb8f890976036c98386410e8645e45b28ed903d63e9400987f485d3011401d820700c20bf47ca837106d60694173c11b046501ee36780f308961154022803b040e018406c82e705fa3e9c7d08f950976017c1b8836b034a03f47b0807b036e47247d7829d05d20c3a17ec0450076018417e42e78d9e011401d806105ce0bf607d836d06e60da2173c44b1f4211547d380f305ce06ec06c86cf08ae011401d820700c2017c25d82fd0f961d0c98247cb879645e45b28d9685fb0bf40aa8f830bee01f43e546cf81e6115c2258455040e2dd4897824922624fec0aa8d4d05c2223c3ef8faf1f4e3e847ca85f71f123e0c25f80db0d9e017c0dd807d21a91f7e37088552152428483287df210521563708431092a05042a790b3215e1f7e1b086cf184d1256837800b20e510c6844800b211903ce0af845708963fcc7fd81551ee2153c079913127f635347f4888f02830d8460e40f388ae057c7fd844b1fe605547b8854f08aa3fdc25d80450076081c03080f31c1a092c7f084951ffe1b848ab40f386b219043a1843110aa1f7c0a080f31b2f06941a582328647081c0228322885b4c1c0aa842c9acf081c022819f0465350e13592088f9b140c22d44a989521f32657cbb50772287a0cbc5a3032d19f63a78753195d07166a18d9d1b1215ac6b441c18d5a1894143868a837f07040df81b9038a3ec20e0c67d036e07047b4467d9ebe3d72245c0af046e0dda078c76d24b61b7c0789184874307541d0825c8907122c241867c976743dc5d992649aaf1ca44604d378e424662681c19b1c0517de7d585f71f4d2f1e1b18f94975f01840219286952304640d44047808e10a22b0c51f0ac129ce8ea911b07cd26de7ac85a90b4e28fa4b1c62308fa1a4207bc0f7031e45c24acc41b1be90b8e03e82e322a925166e28d9689fb1e742db84fd0dce12c407184aa910b1e6436f45118b4e104428887e490d31c343888654895712c48c984aa90bf217c69486a7170d217e35286a316c120ce5398b870d3636a2413c6a50d462d0a263c76d0eee131a1fac47707e917d62c185f48ffb0a1c31282188ff31a749a047818e361a7410246d78e362a422eecc210d463062291c4e10dad03fe2be814f02d21774013852301fe223c80542278ff2089a38fc3750e0f0fac17d86e28bdf10fc70345e185061a3209cc029003e04e224ac745092917760a78169112a010c09c456398560e14568453b9b42359a24ac56304ff19cc1808132815702ac5084193a5a620ca055ca31079a2812017c517256500862d48f508037006c2bc876d0ef20efc00d83c7221648342e587070c0e157c227816a8037006c3a28e1080370efc1e38e29005e0f0c010801b1a12251471483af178e31ec3a98a31007a33440558d5711b625643e28827105634cc3198cf480370f0c3bc801b23b6147c2cb80211c5215dc24a853b1b4d00863bc851f0036165c8ed83bf078e00bc1e1802104fe064a29dce070ab64a5428f87790a7a01441fd8d9b0ee643cc08e80a705d909fe6748577178a1c7c3a783af145e169445a89031316170428f8779252a14f41fd80510a7623e4468872f185233ec7038d9b0ab609fa29dc3cb175e340a0c9c74f0ef2147c2cb85e10bba17048ed8467077e0f1c01783c3075e251425188b511ba240c45c849503260f2c681926b029e1c444478cfb1076340469b86bb0ffa34120c9c74f116a240c47c88d10e5e30a467d814f111d00863a787790a3e006c2cb85e10bba17041e3802f07861db43bb83af0e321c9c0108193007a22d446d8899104e21fc42f89cb0bf217bc3c084db0dba33345e18a2d022614ec699863319e1217e3bc851f0036165c2e0802f0e320ebc1df83c70e9e064c01e88b512064e7447a80210bc217741e18571019612540a7888f19921aec70f8ccc832700843bc851f0036165c2f085dd0b82476c1df83c7005e0f0c3b983af032628445d389630b4a23d41c183cb181a17bc2b492950a7a381c1fd80510ab6366c442912706fd17be38c83af0e9e0f1c1df8a110b4a22d44b1872713961e0470f8c76821b0434053419380421de428f801b23b60f1c01783c30ee60ebc2f78569092a4a5429e83fb00a226dc42f81150325217e94a851f0ef214f402891db07f610341e18597092a14a438c874f0bc217742e08467005e0ebc47a88dd07060f2c4348baf1c42387c42f4baf9c0e156c02c49b78a3e165c2ee85c123b627cc2d28885022a23d423f83cd0c4a43cc5cc45ef80421c9c38c874f0ef2147c00d85970bc217742e083c7005e0f0c1d785ef13e625242d288b513961e0470f8bc28bdf00843bc851f0036165c1e3838713a60e1c39387190e9e1704017876d0eee0ebc2d288b5139622643c085f909b61b74566402187863faa00dc02f1c560ebc1df83c71c622ebc2e093cb1c6623d41e585e104ba48341e1801b174e0f341bc8b98803738c47158baf0b8200bc38c83af077e0f1c3a793cb1c6622d447a83cb0e4e17840c380290036008412e85dd241a38dc2f785690706272c3c080591c3e309a2f7c3af077e00bc1e3920d175e4f2c2f0825d1c5638c40b885c10b2238cc47a8e370e321d3c45a8903273a147c3bb8563252a17bc999933a8bdf15c421f8c6b1c5a17bc4db4e37879631bc1e68379183d38ce1e3803d0aee4a52718c3c71c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c053810c82131cac3938cde820b19b45674021808a472403e820700122f2c093811b025e0c3403b815f00be04ec10d806116ea44bc12491310186031c0cf8109014e00b495792a50872116c3298d4d0e76102c17384f724264f94079807f0e3600840e181050cd619b436689b71a122aec8b68aa8820b06fc082830f0a9e4232010c41905d20082187c1052105070e898830f038619c420c41c3837e070c1b08862861f3f84799818d1f890c360b1807c85d717ac2ce4141877e0e9a03ec07d02810b8e38d871d1ab10b4e3958c5081a3034406d8f0e83db15fc2da8544838741742a79058837f307466e8385158504161b08c1d184a306c614856d0e562f9a010c07f01ea03cc0108d87184a0e14680407d840e0114030807d1795017e103804500c2017c0aa81bf179610c408283290692092442280c30f7205420dfc1550281017e10381c300be38349fd930904963fb402d80c3037e058c5e5911d03464abc39f81ed1f5a3ebc1b48f8a83db36847ca8f831ec20e4c6398c770d7631ea0dfc05f02830c8c9fd405f840e01140308bcb00be057c03ec431117a10e477a405f80c20114103800917960b4c10182490212050417080c701862dd40cf912f03da19040e1807705c6116c6a682eb0236049c95780a7005a06fc32983ef08161cec17384f711ce0c3402f830f1ee5017e03c837300fa017c7c243739ec63bfc0c6807e85d707b40b4407d81b20bac3668f9b1f423e0c1f8807d00bd0bae4c38d0519b633342b682ea861f3dc47b28f6d1ed601f43d0430d861a3d9c0678ef6861b03640668efc80bf017c264916485d73eac7cf87a11f310b9e285879f092e126432191c885c7081c02281ed007619443278439175e05a2169c20717960114030913106d610c41a6800f087221120f6c04508a2058c24a41c3808a070c22c845102c612540e5c2071c1a1b820e1c1c3089e011403081cb03da003c89841ed840e072c5e58203225e07b2101c743034507b60e581c3089e22f402291c90d62081c5e583c309f201840078b7505b6195c90941cb838613e410380451c1a4fec9848bcb223a484c8e483c3263d070e0048207008a018422d86e1260e44bc5e584390ee106e66f1854083470ca41bc419199a615b466241818e562f220a0d0b90be104fe3cd91ac821b1c5407bc52701ed0426447852117e503ee0fa85b90f8503de292802c81eb0ed460691c1155503ce6108cf301bb0e14563407f93a628141c28a2e806f00dc07b407b88720424016406d8e1e0432005c6b30d8d00260048455040e002c70686e11b41016e1038fed2612359a009c56d0ae22bba005c061008a112c005800f8e86081c32991c90466187c1e18d6e8017112c022803b040e01846a688bd001e3b644b9800a801f01148e4820701e5002e2258207049222f40098b75226201148e48d67046603ec22b80611a9a364c89786410012002c02d802d07de003a02dc11b0405003e8979131040e01141198b751ace115412486e1018e030c07d800908ae112c02d8127030e45042f582e90302003c036906d20d23f0c09f906080db05041b9405ba25e44c4103845504921b841708b7501f6002422b844b05d20604007805b1eaa1b347ad405b80f603d40a0806c8017011414e84550dc2112c22b80611a9a364c17080c701861904079802d07de10740054013808a057c218400b80b6002c00981c50bda45040c3818900fe03747b3830f1fb5037606d84e910e621d48b187f7085e0b4c0dc8f8480ff016c06e819110e621c443b887522c6217441087f7085e0c340d18fe500fe06e416941a385ce039a079c04504660f0c0308029108901fe7cb8f8d1efe0bac7c7405b897612fc25c909e8027004c7fe8ff51fce3f7c7f88f6f097e01fc0f680dd00be068a009c4af097e004c7d18f931f3e01fc0f6805f0865004e25f80db00b606e400990632136411c3e8867b0d89004e0dc805b01b603cc82e90852086004c17140f380b6070c079904c838706e402d80db00fa070c0e587d322c6211c0f684e9215617b42f544af81b6423c7d69055214e42b40dd805b00fa12ec8e1400b83021b4436590750da21b2c7c5800b20cd03ee2258207008a055407d4495917a10c610391c904660f0c1a8442d870a309a20ccacf15322b345608acb15862b442b68d850d72423a1b9c369210d0db61398ace86d309cc3a58ace861f153c66d42fd95322aac1e68ad080f73e1c835906120e210642a7807a82830ba43668fa92162428c2a7814085d333c4682866f159901b67c8905b20fe422c820908703720364264807d0a9e01b2173c66d0cde36fa007cf9d1f023e1c7c88fa900be4b3c03e81bb0992458c00742038896081c02280fba39208cc1e1911b06a222f49fd400980120114103920b00124fec07d86fb0786382a07dc44b117a0d4437d40f380fe10cc0f6407b8992080a004c009008a081c173400980c2081c022803b1b2e1b3c0228061040e3b64079807b037204ec02d835902be115c22584550e1a1d0c1b8842d2612092c06182e10dc200b48e4823307de106c14e8d67024e484c9578f3f00f203ec00484310976002c29d84ae801342a4824909d00123f2a07dc49520c901ee36780f308ae112c022803b040e018403d82e901f60dcc6cb42e985d206ec1e58455008a00ec10380611f4e) (ReplayFast.packedGroup 6 0x2d2378c7530de12e4e3a18b930e2211b41bd83cb0276223205ac50f016925a62e589688ba7053c447843f0e1e33fc89c85d70ba6091c06484f100ee46fa6b7c6a7056d048e091802c9acf359c678494f8b0a1e6c4f684f1129d17462d686110c1617442784d678ce22b1a699c41d12e1155e215813b0aad0cd619a918c99c71c8443690d899a7029c0864c9d87722ef263ac74f0ea236aa628c751193930fe10d810f1a650d1e2878113068e14d2613ca450b52296a5f9c3c3065248045e5c565069d21ae080886a9793148440c4bc78d7220220d8c5bf036124ce1978932975f046c1a9402f8ae600ba5b9c5cb0ac11bc61d986f096cf119c9014b6588fa1a22499c5b903ea48649d5880524da010449982ba96bb1abc8674b57825e4d4a577c79f219d134e9c384d324392a46025823294d30f1491b49ed8bb609d24c7c00902c9123e45088ad091d253e4a780c89317145c40c49878e76029c38a451d825e49ca241c3c30a86120c28e851b045608a40164981878622441a8822b04521c4c4ce884492fb02e486b49799bd21b6209fc3e1027d1b2e1e386ca85bb0b5c16e80e306390b9e02980888047008c173410d8046043203dc02300f503de01180f680db008c03641b9804606e24b9c0231be525c60118de284b7008c12d4121804604824b6c0231add215e01188568f7f008c3df47e980461fa2080c0230201029e01180a69033008c40c411f8046047a242c0230909257e011915c834b008c0d2494980463b6202cc02300b1248e0118ea691e7008c5ab48e780463f0219cc023067121160118844910b008c5ae48818046412a43bc0231de921d60118ce2815b008c05642a980460aa2439c0231b3513ae01184ea90e3008c9e4485d804623ca429c02310a5215601192248acb008c2b240c980460322278c02309e100b6011802c9097008c85c48478d620a9241ec3db08310c36391830c90231aa4152480186620f6c93547ef89d2486a257c50f0ada32ea137c0230d5e1e6423b884b095e1f7c137828310a6441c63a47df8d5e11dc425884f042e1c243e9c2ff225512be01180c70176031425747d18f3247643c7870b0e121cfc2cb92cd1e711f2e2088dcc8f8f086c9d247b9a3fa16620d8c02301364b1c36c8b23102206c205ac0b50c5218c446c45138cd61d8c20887030dda1bbc28993f88f43049c96347718b4e104405f86ed0dde144c9db4703833a3c92380c21b0da3043c93943d5864230fa1c8c70d0e220cb489590fb1e710a6e3cc90010e020004163935504120e4414d82ff0f210e460118799200200049aa87030e021abc89583d505061b8c1c8878e8d9f18748cb46cd9102229c9d246cb8d66026c16e46c586520f0c1a7465184360d4a315c50f0c55190e30e86908bef0a243f784c48637432418d43a38bee0e8c4f845f78d5611dc346459da4ca200438785b108ee4b6c9278598852f008c07b82970059153e38484c08a830f04944453b8e2a13a601191de8983173c96a44b98b622402257c47b18e9126e354888488df173c3cd860a883f1ab43bd417982f22a42153c61d0d1609f63b49370810f107c156403980720a9c10080870f8e09f21d2c02302623c1a17bc02301360b1c18983150b7e4b1c0d883a509de11bc24340ed81da0bdc18e4499848a2e4a24bc6eb0dea48c224ac50f1ba1120e1ba8354807f1f7401f44598d5a1a2a22bc43306a911561da925088a3185428788d888671c4c9f044318b5a22da217c5af251d10661e093a886eb1c4c2a143738d2a4332163c3c701361acc16f40bf8d4637b205ac2c706b9019e3518615247101963ce806080c704d41e2901324b9008e011897d00ca019c32d40618d62190a011c64114d20dcc4af923500c601941ba8641131602fc05a806112460e1c4288b831292437417a9181278219fc9c6829d07861a2c4b8873f14e625e44c0898f025e1a5c35e896d004610442d38dcc87e30d841af8f7a87df16d4924437393160e144914369978e40ca1a4c6971e550c8e427870f24c90c3e30a865f0c6d0c361de880485d716d48da42e78e2603dc14883ac85c31c6c500425787660ed44f641e785fe095a0e5c3851565070e1c28aac81f34c24a0440d989061b4a03cc73f00f101f61f1801680f30f6c895405f907a2dcc2b68b6680b715ec760403b8ede4aea010c9cb047d003e40e8e12801301f400793fb00be04ec103824b04fe00247f68bcb0236030c02d8127030e0d2c805830d0042116c22280c703461cfc8a082ea8043081c007824b00c2011403e800927f6017c09d8fed22f22f2c08d802d069a09fc9848e0d089e102c010849909360b6c8e44021889e0084103800f1fda017c03e815f27f62f2c08d824b0186016c09381871c1a0b84063835926120c3403b92130a1601e42f68da1007603647f08ff31f663c447fd80cf0992153c84a40d981f2417c06c8fc881f3070c7848f3301b303e406c8d8a8387079c0668fcf1f9613242a789b8807742447ff8fd103ce3d12010c07d040e003c5e5834d024e4c2470680450396472427c86b10075003e03e8207008a01845e5811b0042030c01687e70872003a010c04523920084358807d040e00245e5834d024e046c03b830d00c200b421c845b09e613e426091a10077484c16d4021840e2f2c010804500fa0d2c08d803b00c2)) (q (ReplayFast.packedGroup 6 0x19a46d241d18cc219bc58940258a3e00920ddc2170d1906e628c85af1c2e03f42cd41b58d2e2a1a0d0c70f0b2905de8bc865282cf16842d38ad682b7188424c407b8d521b7201dc74300761c8403d8329025e160c9009273223621043bc8a910a8a12640d2412187c60f8408540f18e42146438a407b807633fc090807b03ba056c0b3407b99fe00ec09085830e8606840bb80b70296073c0da86e127821b743b58a9100f6126407841b58b061d0c0b68169089e01d408e80a70ca505de2c181a103321d0c1f5810b0dc2059c0bb86530c3a340a0b3c5830342042c37087210e86364c32a885d038e1c3c310861f08ca375412d897102cd06863a1824705f619546cd8a9082b7091c122815b0dc2160c3a181a082b7160c08581d70a3216bc2cd91d1252a375408e8880827327643378a5a824300ec2c1874319fe056c1238245027202dc09086e127821b743b58a9100f603c6329843901e1048667f803b0272052c05b815b048a160c3a181b5117a194c387861d0c3e2a440908dd5037225c43bc8d9b095208cc053806d218605fc6fc41b599fe00ec09c814b02b609142c18439089e25c40b5413982b6160c3a181390dc206860bb86530b5e2a420bbc245048e10e421e864f12e2214c8d181c701e208bc212805482b71d0c32a88690e1e0dfc6ea8147014d04e6085824705790486387812109c903c6390884b11cd01ee21284650086151201dccff1ace01ec01d813903ba03c41f0810b036a087a078c13903ba056c21e80f11b25056e1c085eb048e140c10f413986521d0c0da8376807733fc0ef824700f6056c0ee810b06de0dac6b387430e32496c370803b02ee0a941ed90d10d261dd435486b1278204fc881807701c617a40b2810f03421d9c51a813927962f5c2cd8f2f190a14343a8931083431dd493c85530b1e1c520bbc1dd02161b846b3874322a60e0405d843d09aa1f249e086530dba1c3c268876b03f6166c0c280a700ea117c131816482b733fc6b3934715f2077c122824700f617043a1815b017613cc21e84d50f92362c92d86e1117a194c2f4909327821c3c30f86dd0ed6166c0bb81a11e5e37148bc850f027648342aa888910fa0e9c19c937b00ea12c422f8a35081a4e546aa87510bf10686387859b02f6121c2a98095014d05de387824513320684268817b1bf2029c0048d9682b733fc6b3934715f2077c122824700f61d0c1ac8381016e07440eb87d924b61b8486193c103ee1b742f4876b0f8605dc797823f1b8a3fac0dd815a8f871f0c4bf81190fc7029c8a8802c8fb301ec67f8d67268e077c123838103a2076c3a191791be6194a0efc07b057a07740ef8cff1b261d0c2348d670caa21a492d86e110ba0bec1c080c9054a0f6c86880e30eea10243ec837a8aa7187c0d98a6f0aa51f660a3920d11fa154e09280a6870317ac064879d0b0a07e42e842bd8e862e2a0efccff1b2601ec6b385030a0e37a49a38b9280f733fc03d81b519fe077c10f807a83bf01ec67f85030a0e0af40ef81b5836a03c215ec3290e86068c1bb814b048e042a10fc7430caa496c310861f12d903c612287430ca6187c07841dfa23a0ca43a1837b066a07640fd8e5b0caa196c053844f025605ba0dac245087203c2085c4f30a0e032203dccff1ace38340cc8af90c820d6403d83cb1e5e08fc6e2850f07023fac2e2888d0b4245a43c289091e9e087c48189050fc621f44458859272a042c2a9407b9c1633fc6b38e0d03322be43a18359036a0e047f58f2f047e371403d8177037632140ad8697235e00d40cd876683773cbc2d085c50c3a497c37086530856440420684110c62299401a87d9057a0e720adc74319fe0d64642815b0d2e1d9c01a417796ee35f20adc3310ffe077a03dccff036a382c123874300f602ec21e91af0dc200ec45e865321264f041bc870f0dba051c9df8f27024a02540ad844880f733fc0da8e0b048a091c3a18885133e16cc0bb807a806b1d3c2d085c50e3223c447b88f9267635c44438883037600d460247679d8635f22fcc7190fe23c1445a407b8ece496c37091a300f505de0a5817680f706bc0d98125014e01ec32941dfa4b637b437041b59c16091c67f8d671c1a066457c835909b6140c27c84f30a0e03240da814b02ee28d47f58f2f047e37142e289f50bf2226444d887d111600d20bbc17703bd00d6921850f272a14542a98555027a43ac01a4e0d870217a2705ccff070206645c9c23f1ace3fac7978b931b89356e576866f1ab517a62f48adf0cde2c0e5818d4695bf2b7c2b78ae09be7113c8ca45e9935215b42b885e887031e742818585070125ce42089729bdb0e9c42990f89bd3132c0ee8de387c203226e6c0a7078608ac1aa80491bf10f5e1eb83d901912be63938af89b8b2b0c3378cd49b7f2b443378cf49afb2a2c3378bbc95f31cac6be866f15f113f635784fc824704dc0914dab825608c2213c5bb0a36212c4b884270a892a46310870f0c3e25c429f47c98f3a02ec27a8ed48edf0b5c54882da81e32fcc4b6877701e11d9e01d876f0ece1b7c3e480012185369e387864f0acd1fc63f88d5494a31e743578a509b371dd43b586de9b2f014c22f4d93887a196a671c51919c526564ca87ea93f316a44fc4d8b8d52134a6b3c14f0a3e223a67fcd6714ab19ac174413f94aa04fc4a740b58b52) (q (ReplayFast.packedGroup 6 0x4752036c46308ca10e4214403183be00d4036893907861c8c018803b018a031c358891507da364c4028b750492067c310844304d100c601d803500da077c27980c70d62364c370925b049200c4179406d806a1ac4553806c81bf0ae40cf40a990a60ae4054409f99be15b4668406d806a1ac40fb81df028200d449c803b04d20adc313832b07861ac437084f9013e0b6c16f8b75050a0a0432d80c9087200b42b2814502fe01b406f8654856f0cac42980a905ea43a2134cdbf04d200ec079866f158909a615b85e900760b4c134803b0e3201fc07981bf01ea17143c288f9120618c434b887d272a35520a0c0350d620504553c2a503bd050601a803b127205040ef4627845604ac1f9414986562f2c8ea41418afa10fc45e8d4d0c4e223c58c81491752196c3108b75028237320a6c14d10ce5002551c7990db929e65038a9689b31d4c3a88ab6886b10d426c4a458dde1cb43948b7b148a30d24d4c9a91605005e1ef8016948b0abc62b4269948a19bc1344a4f8e522b7a520c55119ad28f651e8ab30cc22ad251ec66f0cd2326a50ccd0f148d282e51e8a2693d3282c4f483b51679282e1dd83b3143127de4fa89d293ab2bfc2b88ae6932b28a41dd8b4c806b00d40ef498b8656284a2afc51f2562165490687eb0abd02769578350806b027401a8939026a0f14031897386a2047e212841d10ed00d604e92a7007600d404e800d023d00d63a5809d254e00d237ecc1f0b461684616460599d6168466844cf938a16844f740358c0a133c04e800d0ebe1d8c49c89730e4e00ec07981bf0dfa19bc57c8035154125ce21f88bd0cad133e26785a11ab5181604e92a70c09245e20888d882630f148a18357026221da1d2c3c50749181604e800d0076181408fc73b054a37bc3bb88690caa13b408f83508c0b02740068939078a00ec15b8604874b21dc1d283508f2730341d98b2e8c0b181437ec563070a281c5608acb158a4d1453d4605995600ec38c8aa714f2181457c869b26060ecc46d86fd06421d2c65d46278e8210fc8e343ab8f2616942d58c30836b06d452785a7148106d62d485ab1a2d04e650285a9183502760da859f1272245c04e8b570c4e19bc09c85a50b46275209cc6270cde04e42d58ad6813b1abc27c8421096a10bc09b83ab0139245e0da803b00fe03cc2d4866f1581065e0cb8ad70b4a275234dc69b166a1a5c59b469b8d361a9462c44cb825e48f202bc2b300ae33ba15bcb931b7d06d601d807f127200ec15b81b50e760a949a381990eee077494b88690cb619541a884390c42048a0dac2b7127200ec4b98c51036a0cac87491d5108204dc9e7898b2392067c4fb8d930996265470141b584b636fc551891700761c64079866f036a23c441a8c4d153125ce6df803b1272309c50542b7927200ec5eb82b721d24754420804f014e4f3c8e48267077a43a419590f1033e07544fb884d087e07f437085031cb6113c92242b797ae24e4391803b04b60adc39d82a51bde19543bb88690e1e187c1a7897306a10ade15b8c518a061b8215bcaa31b7e245c01d871901e619bc0da88f1106a386c37084f9056e31369338a7b04f62b2a15bc917154e0adc53c4bd7807624e46138bd6836b1a940da4b9380762e4c7a04c27a18643a48ea8841225e013c05393cf033e0bec13383ec97af430c01d8bd725c24d1a5ebca0b1b7d2e4e33780e69417282c551ca070c09282e01d871901e619bc7a08a0b064e2b2c9818a7a941719bc01d8a98940f0e14555491386ae0cb445e84390245181601d8a970cde305215bcaf907761c6447b8883140e00ec3028913056e09cc5514a07807630cc3378a9a8c0b00ec10d826d06ae2a6c5518aa1021e18123c9ca070b46282a3b3c7930b521d9a5c5ccb70b56289a589ca45184e351a4ecc9d904d22b820dac1b5150929e601d8b350cde29e2020d1a90081245e3a78751122e31d257cc03b187a19bc54e4aa7807631643378aa695bf1cac3968c4c8a03140416b4a8783724a52537c6b31a6d0e862e783a094b732f42d58a2c87430e849f7498b8e42262a51ec3bb169528e65a883b318ed27e62d485a714791bd637a853293b316a42d089d893ef0ef40cf90f103aa2c624fac3bb14f50d1e1dc834693c716b470b49338e46195c1e2812712662fb24ccc383177921ae053886a92d3029c32a494f809e475249cc03b09d924163a98751167d05ce1f181728c9f4c2432748fd8096013c0d9489b929e176496a488d93f227dc2d28bd491171c3c38882ec88d7053c235485d87c248b242cc5df241d1fc62b68cda8fb30cc450947c9a4061fac4b447c382c2181a3c9cad30b56275a3b3c5a713a91b9e0aa81328c9f092c17c82d68027004c56f45f98b5a1842284c1f102c913d628484f523dd176e984868a8b1f32042b78c828aa71d0c19bc2470ca9064619b81908a033efc16d44ef8a0213bc06440bb817603140fd44e58e7e0f8c2ed879280834d44020846489a3169c51c44a98012118224ccb4b076631c220cc35d1a7d0e065a683b318e50dae354873f0f3244ac09086dc8673160c94a8d3323a10af61e5841883ff45a44468939021e07fa131c8530dcd00ee01d81df83be33b43348ac684b7278c1da83bb1671007e015801f0461077e330866f159107460e881de843f1d4c6284217a49613540dc41df961a) (ReplayFast.packedGroup 6 0x74c5e18b67253d115e57f845715262cfc55385f302d2115c4e3856900620e0c5bd812f12e737ac93e877912e52dee5bd840d0dae2ef25bdc56923a1271e12d839d138e15c48848ad6952715c45494b3f967e13b455381690036115c3a8872d00621c642f98b7b070a062c34b86170dae361c46d821b069e0c8445f852b15812dee2b48031025e49f420686d701e52cfe2768aa708ae2cfc1c28b5d95822d0e2b88ac4967f01fc88480f4962b0ec478a4aa788ae2a9c2b88aff870a2b12553c169221e2a4a523c38516f5180e5d88bba88ff214c94580c888af1d44396803115fe115c02b847f19c232dc2d1882b148e282a23fc72d006211fc2f98603143e096c4e38be70ee2086c56b812f07e511fe3968aa688af1cb40188b150be6180c58a816915fe00c4079872d0e9a238c5f3821b08ae43a423f44578aee115a58acaff0e5a03cc553c0310e9a238c4518aa695ff00c457f872d13de26644e280bf11a52bfe0b4872d0062443c2f98aff0c071d4438c874d1056238c3018f4895ff05a4887872d00620adc4608967881a259a3d0c1f50f41115e1e18719025e2d0c22b4a11825e1f1e49087e10cad13ce2798bd30ade2f5202ac42300a914fe206842e86930e8438a416981e60e141a484ed02d21cb401887190f8e2a4c29f86170d2e1d4459f82ab0a1e0ebc1de8c0b24a22842549c38515811f1e018871907862b0429f82ab8d2e1d4445182ab274a143c10d8a9321d22b8229fc8e30e9a15b40df42ab8c2e1d4445188d5274a0c84155434989da0d2439680310e3216042da812f0a7e15142868713081a0d441e1805715fe0c9c3e380f295ff44245034a1784521fa23e3c7510c2e363a1a4c16909da1cb41c284cb032200f40df80310e9a238447187510e320d2402b88b5075e2bfc50543498ea21c641e180f306922b02301c751116a44947f744578c2e1d4445188d523f614349a641698c0607d42dc84ed024e0f140d681030b0a05a220ec1ed083a08a422b4603870a2b146eb81910e5a00c43a688e3114621f43018bcb0ea21cb43e388490d2e03ca3e3c9c5198e0f143e383568c071cb46eb819100621d3447188bb11462c5407993a50c06086c5f68a16962b1cb46eb819100621d344718b5d162a33525aecdd7070a2b043b183af0e5a0644018874d11c621f447083830ea21c64079834916b92f2e087812707062edc2448bb8962b32cc0ce8cc280cb16b40324b07960e1a7458a4ba984364e946104b9390ee0d3a5bdcac5158229ec55583b3109103b616380ed0d9511564e98aab08aa2b02534d13116ea067a09ac6d91102121a031ca69026a018c029848c8927124c765822116412d765dc8bb50aa22eda4bcc979058d2d3e3cc8b5c931733e4683898b217901863cc80608c071a5c3014b4386420d3a301cbe70c2e230410d840d0c052cfe57c8a9287df13dc409876d244616341f74b3d8f3237923f0c7130fc1285e50b839c9267447449949ed8f3627b259dc7091b4d1dc62b8877085ef0f1c17b48258e56319a2fbc3b71049072634a81c887431c341d0430f8d3a0c3a2a0c5b30a81175e1df85f680b7175c02d499d8066350a272c5b11c290e7e3cd84e485c71c6417141e7873e079a490c51b13391efe2d08c968e831d043df48fb8e3624822e4c74f0b911f1635188fa8dd31ba43e248498b422122242c72309092cde3908dca90071d444014a8d8b622a3259ac6ad1a8919a6194900a839319a40e44b198b4e35da15ac3b70569286e61785a31891180e36586031645074e3ce81d293d727ac1dd83b3143527ae59f83b513d52c0e5f388a90dde4c6257fc34915ad289650283bb165d271e4e38a2495f32d1c1dd8a228693185c1a44ae7981a0ed45024ae1992631b256fcce51996122466c43498a1e48cc1a44ad7968a0eec5104a1f943e0eec5a14acd94620eec5aa4acb969e0eec515447f88fe1c0c9f5447f98d20ed450f421788361b1a062c1b908fe0314957821687431c4c1d0892c956f01442144ab5883a204a3f8c7f11999206628f88189493352c2d28a48954f1f1c5f64a9f9866168c62947e1865a048c3f0887685b3414c16c90369527330c9288a2294bb0f7c1ee80c8884b16a4511441d884a1074091884b233524163a98751120a37ec50d808518f9292e54583b714f525964b28bbe92a7254c5db4a17801a00424f3c9e7142e0eec59d49e787660ed44f34a3b947631c2523c00d093128ee1da8a268a4b187c21c841b0a4a40ba0b3c16715c2168c5694a1997d616845ec4a0d825e4caa4fcc72d153d10b62168acc806300ec018866b01e500c601882e8927322f421c8876828b24e40a28c3a927315c42b78c38922b1cec2604913922616842d48a5c922735242d28a4689a3286468784d08c6318c452485a7147518c62d485ab1a2100d64fc80348bd3044c92144f38ae215b45f1444398a616945064315987a15b462542f3977e0ee451442b7993a289a01acd130b56292a018c1df006a00c449c83c3056e08a4115884b108a10742f840a9865602a215bc913069d09a6091835082ff1094027854482c3212c2c1853f0b062a4c4b8403183be00d449c803102c224e468f803082c3058411582290cae0e9421c88bc82c300d41e3834f065a22f46fc8439012a21da0a2c56d189100c601a80310a0e0c54370414182c2)))) (q (q (ReplayFast.packedGroup 6 0x1cac2b7882a802f00bc612813509da005c081802f16ae04e418383c50b3e07d409381b30af620343d0808f04a2172c901851f004a0f9c30487eb0d02257c644802b17da093416082c90605040e0178135002e13b45ab8139005e04d400b84ed16ae1c8c2cf803103ea049c1e281b30206312c61e83150e56169c9c9874d1866201447081a718b635c462f80e72559069e30684a72441040e27683c5026a00c422a8102810330642d58a04802f00bc6108135035a13b41868751005e00c434b861701021b5c6c3840d04360aac4068375002e10740d3832108ae1c9c2b144578e32310441541a7869e0d4c3bb876d02561b1c0d384fe883b2ccc62387cf18850dd66c3821b0dae1c6434b875111e2185c1e1834f0642306c2ea852b0e921e92155c03101021c6434b875111ba229c186802f06e9020609a81ad09da1c8c186802f075e020420e880d144a2b9c00b832b0c4e47540a4842d18562a6408d8bc90392308a040c135005e00c40408307144902061d786170d2e15ec3918c1b18320dd420888a11ae222b40408ae70656189c8ea8149023610dc5e48c2314264fcc615408183ea16e40938bed0366086c0408b67165106b607981ad09da11541868751005e00c434b82ab1056306c2b68c1c8557115409a802f00621c641d7841d18363074155856d1e4906b60178c21005e115c2768455061a04d43a880310e3206b446e88a706e906b61d7810315ce306c8ea8c1d1832043c28787c4820707d42dc812717da06b410d810313422f9a20ec7a101221e4a1bacc19135a306a186c135006213b4097919b0e260d441d7837501e504d620e802f099e04d418684dc826b11fc01781350abe110e2d08c1e826b133c23f841d005e00c409a812f08aa2484508844317ce1f8432844cf88fe107401784cf13de16946f88a0488ff00bc3a880310e32138c34d847f11b6229407993a5005e2cbc1108a988abf00bc60d44e3805e307c017841d09da138c018855f18360f0c2b88c210bab1d4434b8d871056086c3778357021e37422afcc1b183e15c43b08c210abe2b9c87491d504362ea40878b028abf2fb432b821b045208ac389871103020e940df841b086e40ba271c4ed061a107223fc47f1449137660f85711835115639581be883b00bc018841d0dfa0eac887812914361cac94a842f0ad210344608a9e883b00bc018841d09b9111e522882a883b00bc0188455083a138c2234375825e361c36b821b081a22441a9877906e9111e2238c2089c713748848ae689bb307c60c8c210ee2306a20ec02f0062107223fc00d0f2511be6088c13182a1dc4607441d9832107461044578d2e1a646194455805e00c460f8c1918422e643b88c1b083a28141dc844792ce1b5a20ecc1f0ee2375c60d43d3949216842d48a5e861b04bc2fa42b791c6239445188fa853704bc4c0419b8b5a11ba0bcc63702d31be429c40b387861604097841c805f00bc33c409d8ada1c0a02dc50f0f7d00be0b4802f09da05e40cd80b30b6e15ec02d876d09ee277202dc4f700b60272059c02f033605a40bc80b309da04d4391803106560c34406838523aa43a4095811b0436206403f80f315820f4c2d48d86833702cc02b8169005e13b409a87510e5a00c452384ed06560ef40bc80b300ae05a401781350e5a00c41c2834f043601fc0798ac1158a27d49e24179816613b40b48127078a05e40fa819a82f313b401780b300ae05a409a87510e5a00c40068a46816700c42768169005e006c0bc80b309ee016c14d809da216481c04e429b8d6625640a44179806205a401784ed016604d4396838500622b045a180f30d2e1d443a68be711c6086c8748454826b16ec6f540b38f42443c396838501e62fb45628ac1043615c45f340178af6388a000c09b0b7e006c357873d05361b042f38997002e000423f888509de4d5447e8179041204d2017c1690a3e115c2e5857b24061fac644802f056e0c1c40684670166266440a87510e320f4c46e88b9070a158c41d8ac887a723145668995039227da183c1f5024e0f140cdd2190af6480c2e5844717b502ce0b48457005e24cc2bd879d0b5a172c2af85ad2406172c3f5860b1d564752017c2b70baa0e740cd881502d2115c2f685470ea21cb40188719005e3ef44068b31116a0e0c4698dc71196240c590894b128e1ae499086d517f24ab426e84e3060e0f4c059402f856e17540b48457006200ba2eac45702d2443c15b803104a200444e389c50b4e234a0cdc16908ae15ec506819a805f0e74017840d0ba92836953845693e7186435e8dfe933328347de419b8b5a480c2e5819b0abd23b61c28abe856f13b447682b708ae05a43a880310e32400c4cc8fbd11b60e1445280f3158226b455f499983ea16e495391ab1331271e80187510e320e0c46d8bb7176a2ef445289ac931701fc87480f491db271c1c280f3157e23b42768031056e0e14560816908ae26b44508d71115a1d8400d857b2406172c28f880d08ce26bc05e898b0d6e2b224e3c4ed00ca115a476c16908ae15ec27692a70b7207d447680311333049c3968563070a10b40798bed23aa361410d916a856f0adc22b8169005e10348878a0d006217561c188d3133227cc2d586d6856f115c0b4802f081a16d42ea910f141a1c840188b151306271c15b4985930a2f0a4e3c383174e) (ReplayFast.packedGroup 6 0x33ec6828d511a0129262b58d1a948f15ac52b4809861608ec0428f1e89bb202465f44cd90821372075c45b08c213340754a458dc6459c97984b500a6133a521c5a500490f7e6a784111a41060e1ef8182832747ac3cd8192947328bc1da8c78943f1ce4287861711b1286e359819f11e6060c14084eb1be927364e686971e51284653a85a51b3928360d284609403168467441738e7e05ca4f5c69d1a0922ae4d682e30af6096c46e88a7115526b63a98c7892e70b8c2bd825b11b621fc66e8ce91203122466748ab9a0a22ac67947d38d2a185467d46458fa61912150c2f105410a5e2d985df052d0aa63cc91d50b5a173c15d879507ba0aa22e8c76d0b0a14142e845758aea25ca322c799135a44aa31ecca5192231fc6508cad1932301c645460b9b0635846988b5b1b2918066bd8d59091236422ffc60b1a7107a64e38d2914ce2e1c480864480330b8c4e381e911e2237445688a70bfe18f400c86011b7234e448f8d688bff36a46d68da3120217fa3d0c7a1197d24064808da88d831b0401649e99a0a33cc67d8cbf19ba33a46038cce93cf360c6b0856b1b2906e60628a430371278e37b82a092670b8c4998d04850b16cc917817d075a1024142810c93bb1c34260463d8c7a1a1430a8db2922f18542878916938f1d4c3a88ca88543341467982a119f527163cc92a086eb2d845c68b6f06ea2e1a499ccf31266333a4dac41b1645012659a8049103526b68de878e883300ec10f88e30e9a4dbc375872b08310e3e28b8577025e0e3a4cbc74d11c621f44518be7258635fc69684d71ab91f0e12d81e9146a14ac376872b0e521a546ba419d95ae067450f46c181ee1b021ecc3d903050aee3e182ba90af00b423e88568e0313a45b2802c871f0e3c88d4651a1c619422a8cd2f1b0215446af45d1819207c42e846f395ae15b457c449989321bb4375872907021a5224cc74d261a238c45184988dd31bb434a44999472126430083808da31d0c669421f80761c6445188b50de61d4c3a8821f0c72321c10d86d1092d0ade12d803b0e320adc9b7874d0dda1bac39588db1aea294c69f88a50c721c0437442b784b600ec38c88e3116a1d4c37582b70da71c6447188b50ea600ec6378c6918e21dc463540bd8da6136c05e492d8e1647fc496494d8e76187432a88158c3a1cec05782a70d16269452c475592ae096c332803d132d197e12d80170eaa1d4c3758757129a30042c782b798e21d3423b930d056e086c20690f71236469c024865f1029163e2c7856d0ae2323a4d0c5df0e7a2eb43b5878e9333172c5278a350e3226643a988b511c60644332874c933331cc63b8c6b18da31a46388c0718dd265e41587290e5a308a4cac5af0aea2eb24c0c6610ee1257e63785a118d5255e4ab86a10d4a33c24abcb510d3a2d2a2cec59d0f1612e24aac3270e661c6c3b288f9268220fc2e0850d12aa44824a5cc7b076a28c24a3c61d173d1f163e28b5281e313a407842a19a020a845a94169882205a43f2493399f632fc2088a009243169c15747b7a0ae14bc7a943ed874e0fb41d381d5075915ee2bd8b950d3a2e1a285c50b16a5197e3888352844f089c3db45058b0a1de43b685048247197c091490b8c261a52480cca104f62e1a060c40501823632473c0f70b2d142e1d98c78883b359420e8c8a81d703ac28547498e9221646d642998c460a6432548d38e9e2fda462c8671d81053621b814c90c3353c6b484e11a29216634e86a31a710b5e5ce82d690971a743518cbc90771aa40fb44338b0204bc21948198cd61dc240ac6ab0d111f3e2cf890114691f262d689768a2723145058a1f0a262b5a3e2c3bb145d1e862088cce8e931a7c34e8d288dfb212c55a46ef823e10ba360c47d08151a6e6db8d950b8a360a33dd085208619ec847443388660d4234ac71b1e1519e601485af08fa385a32fc47d03711966388864b10ed1826272802c8a57182429546519b0e43949ed92c30822357231bc47d13c513c63a6882b11c6228c31b443d819213c421e84628c9711d48f4463793ce18044f444a988720ffc25486588c4f11ec90843159a7236b46da83151ad1182e2088d688c132c4c5f383d28abf2cec2af45ed8ea6328a2e5c5cb0bab1a8434f869d16b1172e2e58b850d4e349a2e5c6a30d4a2d7a2bdc6a10d4a36b222ad03704b241ca1d2c131045208ac1d2425784ae26d450e442588aa1092295c52b105515e639688488acf159c0ab855c87f301441fc40d185f2218201cceb91dd23bb475a8edb1d8a3aec068818d0071157e4ab8bc90059152e34b8695161114ae4f58be713cd14461108d6e89c701441fd826990ee09a226ed3cf099d0bbe177890a899f13a43454457809e44da22ac25904be115a212c42504e21152253c4a704b2097c77044a79da209c4813447f88fe0d8c1af8f9288ff3de4818429585720a5222bd1d71dca19ec76b4455a04240ac81244259d923b3a028c05100a60d5a20ec27b16dd0fbe2d48753076a37421bac65f062b1854288430d8e8a15ec0a78b72860f15e43e4421d8c321af410e854b0c950aae1558cc686074aac3e442ab8ada3352128c73f098106ce2128cc2817b228c45d91fb1a1602f20d6c42107dd069e96880a711cd04d6394872b19ad040e3af883b043a119c673408f90b24fc4239817b005900be374882a804b)) (q (ReplayFast.packedGroup 6 0x33cc6748cbf19ba143c2b582ae83970dcc51c83731a0a0dcc079810501ba0dcc0f181cb01661cec06e8373061203cc2d7851907861c8c6808d870dae086c2069359085e385c09b8467014e268c1a7827910ee10e4272865d14b20b5a1d5c1051a090e8655d8cad0cda32821b9c0dd01660c2400b436787560e140cb43098c3a1ab43458b751c110b3e17189c7162e2aa455d8af715d62c2c134c617064e124212ac72b13f10376059873b01ba06649a387990c8a07744d2925f07ca0bec52f82151b361b8432a865b0fd6113c38782551082385a06ec4cb0166078c13480dd1a0a25d452f89c70946096c5a98d01028a33ca137ca750b3109a64a68016846b1d4c53c41e3922a02ca0a2c6170cda04461108694820f2bec4ed8a4315e103764a680b381ba005c614823501ba02cc083879900c2167c0328a5f0c8e005c51c8111194a32446548ca11932322c63f850f0ad6198c58c410781ba005c4e38a390166041c25181e305c605120f1c2cf138e2c5c5888aa915762bdc5758b1b0c320c9c287871d06e5041e11a83c3074213041a840b3846a02cc2d7806081670374083823501662b3c0798a39138e070c0e5c6f709ca1f8413441c38e3605164e688b5115e294a059c0b30469048e12693fb1dc5041e00b80dd846a0f0c39186ad0246201c083879904de1f3c17180dd147231e43a98111155231746228c61096630da088c753059e0b8c19380f30222333c0a281cb08221a8c4f386150cc6070c6c741cb949234820a2c753059e0c9c0888ccf028a198c53680b51b0505163a98145199d070e28781be828b32fc20886a3055e35e42878d8282232c4457b8aeb14ea245c56e40dd846a041c356812304de1c8c1e188070f321f3c527811101ba051461081c30cde072c3378753149e1c641e192b70e06238c4708c35185e21f430a850f24860f543d241cb985a1a8c24141c3953a2a8454d89811549037633c8327149e03740e183850ea6077c38c87030e9a2b5456c88e30a1e3d1a0e1c3850ea62b944eb8ad30cc20ed43518446822308d4091810704de1c8c1e186ad100e072c0888a3d08de163c52787030385072e11a81230e460f0c3568807020e09bc51e846f070a2aba088ca3d039611ba083c723046a0f0c356880702460b8c6d084e3059e041c088830903c61bbc62241e38e460f0c3568807038a1a7453a875309460c9c0f186471aa61ce451c827902e248fa0f1c327038a1a743a984a306ce078c1da873686cf071434e875309463584526886106cd0c265f28d588223041c3a984e3059e1c8c11a83c30d5a201c09184a31b420b8c0888c5d188a313c6308a0f18ca143c30a83b50d3a0fbc34a90cd021e231a088c7530e460f0c356880709460b8c19381110c8e354c39c8a3904f205c41cd883f0eca27ac6794111864e1d4c2518da105c627b43a4863d02220c240f183b514c2295c5368c07147d0c266da8d890bfe11420f1c8dd11b6229c43f860b0c2a1fe43f2865e82231d243a98d91137e299c6d18d7b138236b469483b50a1e13841ae85fd146e1254866929b081e104c0f181e50b86044430d83090f4518f63a4875309460b8c6b08a4d10c235646b483678c2a0ed494d82650d29041e391823507861ab4403812309c6128c6d082e3194a2aec60b8c911942322c656863d0c2a08ec287869d0c8e16c423b8d530e72041c51c8b75259a3dec73a83672065138e09182350e460f0c35688070d021c8c11a83c30d5a201c091803d1072293c6d0874d11c601fc27180f28e7327c4387884e8e6f291c53046ef912e313a340c1450cf30e1400944e38f0210b2259c66300cf104403344838ea61c0c41583b514110e465748af50f962c3a091c3910e260cbc1968235078616bc0918e1709c6120a08fc11f0be10e4611a85190cf209a625983c3069e08a413442cf859e313c39a8c60859f1cdc39c8d82846b08d41678391002e13943f085e487230b3c11a8711109d0b3e11a870d0722005c3408ddd0bca0cbc38985af1c2e04bc16746818d020e4400b89e287231a0412d82350722266419681230ddd116e222845a8d030e8411a465f8a1e346a11ac681115608d432f85e585c633cc5678c79199e1d4c2f2465f84b6005c3ef8a350322077c32f80f3070a209c2378753088d197e0ef8ac715822b143b88abe846b22ac12d8681046a043c6d087550cbe128c4b987531cca2aec5a082211941197e4558681046a043c32f87b88ceb340433386748f73293c12d8a350f720644332882b0ea6125c63548ab825e08d2340c235098316140cd892d098119d618586b70daa232c46688bb116224a46a88c16846b0d441a983af0eee1db43bc868109960b8c3aa82350ce91f461718675802e271c6678a5f19e6179633a8b52846b21043e884cd0bca01140a8816512fa08d488186e28eab086c4cc865f094622aa32fc65f216a1d524ccc99913d127b65758b1b15ba2c045888b0b180e2bda44bc56b18a91ee62ea842c8d030d441a987790eda1a042e788968d03007c3bc876d0b9e4d4c00a8a9f0b0a27b430386810f712a7e00f87770b0a0e24549c045099919d66148cfb19ba31e419387370c2a19d49fe4a7580262c0457b856b15d516665858af715762b74575850f0ea60aba083d20d0b3616642f281068dbb08d436e4a5f802e2b3a529c0171852) (q (ReplayFast.packedGroup 6 0x1be056801501ba1ac403740dd802a475403a80dd011e09f4056822b045203dc1958723028a046c4c340eb821610d206ec015015a023c115822901ee29a410d8075002e0cac1de87230f36173c40385ad0c8e1f242ca82c3059600b423c83a714ba03bc2b48b5701ba47540b18b82815b01d400b8015077a1c8c3e28833033616c40e18fb7011e086c05684a301e606fc8ea810f01d634043a88d87032619b40e28494815b16c40c1879b0b9e1e541ee80ad0c1a050430341c38336005419583bd21d212dc28c8b37279e0e9c3c4878d24e2380c24e812f25bd066e03a80170f8a005413e89b7033634043a882ae8337060c1de8723100e0aa435a40dd962e2b745858aeb15ee224c26b406f8f32060c1de87230ef61b8c08583dd00de16248ec4075802a0cac1de872300ea0a2493486ad074e06142ce80bf0456095205fc04907e501d600a83bd0e4601d42ce80bf033d01d600a832b077a1c8c13486a904fa01d406e819b13d1037600a832b077a1c8c06e819b8c3a1b940e140dd802a023c53482690d5201d41de832b04fa0c64349884104364754372804f052e13a45c1816301ba1a4203ac2690d520c643b48015011e467453485cf26e201d400a82690ed2173c354937104fa023c53483190d26086c8ea82971706057c0b1819a852f1d9c170807f01e606fc56089f50ada19da13ed109002909a600a808f1082253c12a42678f32042c3714255802a4a8c26741c38e76164c32141a983863412075cb170ea203aa0b3d103035104c623880c881d72bac57b8a750929034608d812b005902fe3728014816719b42ff4095891e4e9203ac075159d023e874801480eb28bc65f8cfb1a0a30a44048b5280a3475400ac0510e4a00540288c01002e02cc2ef899f1d6e11cc28f873d169e16cc391924d02ce43846fe808f0456015618c8b83159d01460598015169e0144093805504d24b1c076822904561494016405581660f140938c9f00a200542d980551082054403a8127078a195c04482e7117a2e8404b844d095a12d42c8827c80eb1e0c0444055816600541e28051069e049c2928877012e01d402a4051816600545a780510136434c09392c701da08a4115802d08e626d2028c0b3024e014400a87c70fa1018e87091f880a300540598723078a12e46a9829902624f3c04580511235005600a80b31d6e018c3f5857d27e5018e05980150bbe267c2a487690a3e1cf41e285b30e46189c0b390e1052e23f4442879705fe40343454015816616cc00a8061017e09a403180eb028a1cec04a822904561f8a04ac0b30b66005403080bf00c603ac0a2873b078a049c391834f0e261c4445e8e1908721fa404a82d501a2099a0b3cbed0165051600b89e881d702cc09385b3078a1c8c3cd81f513ba4864168834e80c700540598bed04d208a41158062817f375c05940638d5a1c0200ac0b3078a049c64f8255002a005c03180bf01d61f449a38199134a0f9417d86e10cb6113c5c140eba1fa271c53a80eb157502fe00b90fd19e6142c4e389fd017e0b3a00ac0b300c605144a6812717da007c00a838900ea12320a2c0630e4602cc2d983c5138a09544a685690632049c1e2816717da4fec0a2808882cf36844f68167072109560598127078a07d44ee860d243249b41a740eb95522b745858af715d62c5c1938411143d037622280eb07f603720b3c5cb02ce09543a9904f05b50e4655c8aaf15662ac440c8aac86e743f46a78d911b3235cc1ef862a86ab2c5c3368db886132bac6ac866d1ad10b5e4058b09160a2acc16b8a8485c32c241c88ada85b72a1453e8a7f013a2a0216bc72900621c641d988dd105622e449489d484d300a41d240bf9a0a142c05f8d0080c7018c0594145808a2e0a05fc14516a502ce059873d017e1e642614193802e333a06ecab7002a0d5205fc0bf0326341205fc0bf0166037428f89a10b62156444740dd816602fc06e8193147228bc5678d0119e632fc33685ab0dae10342088ccf03c7145c2f841c386162d4a0c9c0bf0166005c06ec61d17362dd49528814817f02fc68280bf147202cc06e880d032633cc63c8acf0ea630040e14193932a128a06ec0bf197e28bc2d58cfb18f21d4c51c80b319e624cc1708517081a17c205fc42d002e02cc60081930ce20374059899503c61d4c3758c6918d631bc05f8c7083c717cc0f1838515cd078e11a86710e32236c45283851842306460f8c23258613840f1419381ba064c1e180b30cca2a645648ac51556274c39683270b4a1d4c1da8269157e2b1c34e82e10ff2072c415840d0a1a15a415642698d3e072c95a8891069615d211ac69f0d3a32da0c9c193002e34140c9801712ea2b3c67d867516a5064e0c98d05016630040c980dd159e08d412d86f718f233ec6748b53197e1d4c333830b09c24a6c38d8cf2846b1a845a94193885a037412d80b3032626546008a35046a1d4c40f42358baa1c6446d88a5070a03cc59793fd1845064e06e80b314f62654332825b046a064a0e5c72d16ba20aa0c9c6a115322b042bc8ac481bb064c059c0b301ba0f0c0e58199268e1e6403081dd07ca1ac405c831305fe140416d84a50dc5072e1b98a390395078e132929a83970dcc0f181cb01660b5c4e68c79138e0b8c2518d01199e33cc614826919b90b5e251861d109e31e43a982af999e) (ReplayFast.packedGroup 6 0x1c64051832104b6047c03f80f3037e3ef42b180b30e9e15b405a89ca823f209c07940ef81461c4c08f40a3975e00641a9810f21ea04dc0518257136e19f41f380d705c6217c0778a71116a236c47c890310fe170407981bf069e1e143b68779028a051c667850f0a72131c1ef414790be0b8c18c80552022415c2ff83df0c6616145fe929a828b2adc1fd83fd1c2d03be53b8d3b172e03bc0428f18814704dc1a980a31f7a006408780170ac61d3c0a2807b069d051612d87190b96236c43f81bf248602ca09bc12f06a503be6d88b9704422c7a03dc61d0eda386c7e687fb00f50376337866b1639028e1a980190e8e028c2f2810f003206fc0ef8fbd0ac61eb4059cac1070a306a01ac4d1036a1d9c01a81c90c61028e3918137014502b6576822116e101d60f8827503b6372200cc015223a006202ac1a9159d006600a873f00320ef41ed899321d247544bd9409030a081c09580612611006600c807500aa177c0cc4055802a015403ac015065201d405692010786046c095834f04520182056c01900ea0054056832901ba056c6d58350815b006403a80ef002901d600a801910ba0ca40b9873f1bba01d49828377015a032409080771bb102b600a801900ea1cfc194885d260a0dec1bb87231bba36340ab815d015a048422f40ad86520d44229925a80eb005439f8723065200646ee8d8d10ba05cc03a80b326ea02b403b850708b902b600a873f01661c8c00c885d049600ac6ee832902e64dd49398075025e36340568ab6820f0f2c91640b3802a1cfc1948723003249cc03a8ddd1b1a0dec0aa8461002a49cc39f832906f60554391801900ea04bc6ee83ff156e13e46ec4075802a006439f83291bba49cc0b991f502ae0dec42e93750a0e496a028c72b0941006600a80191ace006400a805100ea023e90082290456023608d806080eb014400c80150e7e041c1228009003e4724095896d0eda01d40b589910f2101d6391801506521cfc00c8107015e01d44058051003e09148e4896d0ef21ddc029804b02e621040c38b3705c6091c12d8251043615a4046850d018228d4047803b04de271c18481e901660d72047c01506521cfc0b98051003e00640838245239225b442081870e4602bc03a8247166e0944046870f0ad2202c3b68053009604ac171800904b6086c329878f270611342e0858d132212b40b2890503c2023c99d8372820f014400a873f066a00647048b370632094410d8107170601144b441079016096c4ec84d914ea2b3c018852b0dd2041a047c21f1132238c2fd874d0dda1bac39586951ad902363bc87770e461c5404785970812178c04680c88283152c58340518032005493987d502360144075c24500c303dc2424051802a47d41e1876d0eee49cc08d87d50e7e0ca4391837700a20ca40538485043203da028c23700c20142060c4eb0969017e3d5911f1129006600a801900ab1cfc3918329029e147c1764019802a1cfc194872300320154467820700124c140d180c7028e4e0c0d28d8d0eda11840ab835080ab006400a832902e61cfc3919273255e050402f84e51b8601546c680ad26e9017e00a801904a247d41e1831924e604bc1718779075e0ca40b992af1b424c2439f87230b9643d451a829f028a1024482871511ba14343d780c100be03aa0a2c01524e600648fa877702361f5498484ce8283005400c91f507860ebc194817324e64abc0978da126121cfc391856902c6055c0d182ed07c23fb428682510182370c42184eb1b1a117c20681410946244c1e98d57162505064058419054103068fa83c306320ebc0878da10b9643d451a829f01820adc369890526de37445b540c186ea0c5202ac24101a1006600a873f06521c8c19a837b003204ac0ab81551b4201540a08229018228320a0c0150e7e0ca41bd815502ae04bc1bb83e106b20cec18c92f11706094453a82d880ab368400a873f06520dec0aa8157025e0ddc1f0835923ea21443bc83c30632226c53a901f20e640dc77780d50479006600a832902e61cfc19a818706ee0f841bd872324e6480410d814104a2051402a80191b86363406480ad80ee02b200ccda104b6086c8ce8905146a00640c887c280ab202c6d083190ad205745c1805513b2136424c82d6828b005439f832906ee05cc19a818724e648040a0825106320f849788bdf0b9628d40ba8045170629d40a24175802a49cc900832906a21ddc2664145856e27b20a0c015240249cc39f8b36821b014c94740ef81ba47d2075cb9517222e345be86b709b903763bb82a4815b13ac23140a98616405203ac61d00ea1c52051c0f10371023e391913680eb0a9c2c6864280df1ddc8d84063814646a43084061a6e2163490e4051815e1cfc8d2871506fe1a1c90693830ed6166a00ac0610e7a005419583bd0e46014428f85df23aa159c202814880a3018439e80150e46147c028845721d1018600a832b077a1c8c030834f075205f42d9922f075a082c498810d01ee239c59681750f161a1c68c82851185018600a832b0e4602b40478229045603dc03085b10c8e018c4c3802912ee1e2c4794063815a018403a8015011e191c359822b045203dc0c1832b0e4601bc1ee878909d62564031406f91e6106c50d4061815a0374030808f00ea00540c1832b077a0524037831327ae02a42c4858b01d5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c3a786a31056439485a840d0822078c05940c5818a05164768c18818b005c062866b107610b2062c0170d4613b400c80150436031411483c3045601fc2b18845086616ac3a780b30822439407a80e38512258a051c0a300fd03162768b570d4613b400c8015043602cc03f85631f7a10443a790e5014728941c289f4805f4b0c4fd88a0802b005465b802f002a028c8748a3a805f005405180c5005e2e2c07980d9803233d401d89cb0a3a0aaa062c0c501461a9c00a86c51695031600a80f2817f1d3c2f640ad90a6099a017c0a3005e005428e80f2805f00545c580a3003233d43a78727005e005c0188cef0d3202b441583af23e902b608e818a805f028c00a802f147602fc505402f802a028c00c8cf50e9e331c5138b8b01e647d4939803b0786043c08e8b4b03161a9c01740a3802a01265bb8bbc802b005405683af009247d46574049815a0ebc00a91f5002a02b46468331073a1d8c3b083af00760314071872b013a3c1402489c30c2e028c301856f11821d3420a88e311d622ec44e80d9130625ec13c868308ce105c5d18e0281b323846b888e3117615bc2e287850f4e105c1e5831f1a81028e01d809d1e0a0364051898281b300ec04e8f050e420e7464685b503a626142bf89c30e561d8435c80d923a2103415391fb11820bcc4508d7104390276395809c81c72ee41dc8a22818b02b400a803b018a180c3b881691e0903160568c8d073a00540718306815b0054062851d1f7a031400a80ad0a3a49cc0878019007605140d2ccb319821eb46584145818a069400a412d8e8a4a043ad814f0afa0c048a98560818b2994056c0c50be6031400a803b025a00648fa851d078606940c886a3028a272c056864c834b47d43bc90e900324a043ad83010343453c8a992b0825b03143518015007606840968f3b1fd61cac2b789671bb504b63518191025a051438b41a1818a005401d8feb0ee23cbc0b4c5ef039904b65dd8771176d031600a80c5025a16ac1288a30825b0054062812d0146147411f40a38e7e028a096c0c5002a1a8c01d812d00320474668809f028904b6351803b047e3cbc3cd8145030603fc0fc839f0e7e1e3c9c185d91bc5031600a80c50a3a3ef400a80c524e605a43ea811b023a00ec8fa83c321d20ca40968743091605cc0304169818a00548fa877721d249cc19487230efa1f5408d81690c3a069c077802d080e48720b4c015018a047401d91f5078604b63a786a30e32236c4528169168a2b049fe8cc8823b4a0413a83010eb503c62088538818b1c9c00a803b01e20694390851904d2466c2c0811d025a03148e88331081a069c6428f3b118247ec4508d7110f2070a078c01503420cc40d28519038a466c713812d01e20ce4148826f04820dc42e883a6834b00540d083310d4600ec7de89cb030649ac1e588f501fe17040fc81a508d506860d085ab17e906860d0801505420a9e39085190fae0ce2150c6a3002a00ec4e585690e4e1c640dc874f11b6229447885b50a5218546bc92c3081a14f428687a5067a0a820d0c6a3002a00ec7de89cb0efa1d3c38c81831e5e053c03381b9111e10fc13f867322a611aa0b4c74f0d461c6446d887f00ce2902071c331103648a448e80e30b5a486c2e6847b0341028e39085190a9e0d22040c6a924e1005600a898b09d9005638c80150cde13b41c290e90bba30640408c0d01461d4c47b88dd0786220c45383571122043c0b480b2802b2afc27680150ac61d3c03f87190d4616ac478883521d2005c54c8aab0146499c1e181c104f20d5c4b180d08543500c5db42998c2a22944588c632585036630b88af1162228c45d88cd01b247ea14bc2250c9905162088144850b0c2c288427d8b0a10f20f4c1e9045d09d600c87c084df189469e42698ae60c0a12bc01d142d09563ab849683630f1c0d841c98f3a07220b9c62102e508f62a38824843f188c32540878a36021a0f8c7311bc107a61a582e683031a5c0c04149877e05220edc5a9068d072e5328cbe81c7038c491404d861635ba024c04d009210ba06ec0dd0395073639085170e8a053c7038dd505da10dc43941cb9b5e19c458641c98a0616b45474137826e193a0e2c5cd08f6380a0e1c21d03732b241c38bbe836b32143a880f9191a20aa0d4c9e5178503e639f83bf07b603e44bd419b8e9a238c47088bb1ae2066c01041a588760f5a0a2c719028a238c3a686eb171d051643e814483370ebc3b089c3130632343ec82f2832720ac3a6875111c62f0443e8a2b22fe2b7a0c2c3871641060e797856d1e7505d67978f3b047e280c9ca40c5950e4a548e883fb018905ce1998dd282cb24641c3819682bb483417641518b464a6a026cb35009a206a0a3c16f02d607340a841458dea22d209bd30904820b7208fc8530dc103be1228dd317a22fa40a5914c8147028c00c825b0ac61d3c08f80f3070a19bc0778c1b1832209c0408b2f08222c9208fc0190ac603cc0778767002e047c4a381de823f096c4138a7915321d3c38c8765107e235c6e781ca81df22443bc8dea816b1aa436740a3814602d407784cb0032035c17189b710be29c433e82570e220c84389876511e223e441f8d710b8203cc0df8ccf0a1e1e14866861718f20e541cb827902e2165c08f87750d16366208fc5ad0b2d03be05a80191a1102d6077801905a6) (ReplayFast.packedGroup 6 0x3cec000801303ea16e41e3858500b2026c27b805b835e2f6c2c8848680b300ec0e5809d1bae3cba009cf3b026a000401d858500b61acc2db84f70016004c0c18f2f0e9a143c47188a310fa0944010807d203e021c20681750a6e01641a280f4810f116c8ee407d84660824421401380161acc2c28421010e004c03e81ad04824c1409b405b8b0a3cec01d81cb002a212c04e821b039a3cbc2da817f02c221cc103805b047e1d3c03e840d03720fdc4c28a5b21c901f640981ed0dce0e2202dc73f11360f841bb405991824fe41878613109e33da00dc2ad0dce1512009c5b502c1000601d8013003600048878feb058e3cbc359809b0ae2016403e823f26c61efc286809b03120a742be84f9151249d422586d880b3000401d8013221e0b1c02d857d00b1016e359801b01fa1b2c05d813703ce227a000c01300b6000405e40bb803649ac5f783330c9d01f6359807d10ba179c3cc84ef04c500067f581151e5e15c4168803b0afa03fc27c800103c202ec11f87271c3a17048c181cf023d02f6009805b022a1acc00d857d01fe01644be80bb11de04dc16f8bef039e215202dc03b058e00542bb8058802700ec00986b1017a0f1c06e805b058d037605e80131fd63cec2b7803b026a1d3447088871ae22cf411f87850b8a0f2c4e789bc817b004c3648feb1e7615bc01d81350e9a23ac44e88e1110e35c4471887d11460d6405e848102823cbc16884890a1e059411f8c050b8a28cc3d38e1d0a2a014406d81bd01ba04f20b2c03b1fd63cec2b781350e9a238c45180bd09f21ac4551414180763fac79d856f026a1d3447188a31c0a02f60e58165002a1a8c10d82a880273fac79d856f026a00ec05e86b302820f1c04d801302524b1c076821b030208746424141807604d47f58f3b0ade02f43a688e310fa228c38d814102d63cbc16882872522122415483450c5e249c10280c5174d050601d874d11c6228c0a08c850c2e249c2d281b5033505ae01d81351fd63cec2b780bd0b0617d404381c112e102f63a688e311460b1c6eb8015043617cc42582a8813f006404f4021847e1d3c3a688e90f5e3cbc38181cb11c61c6c0a08c850c2e02f45f388d5130a0cf407a802081c30f2c47f85c10c1e4a94923828322bd026638d871306421c4443988d50872106c30b840b08ea3212005c0990846002a064c8cf06f501de35181a480b3053c0e6878300b221cc467889e800315f40a7801b0d62000403e885d0bce03fc064885301c201dc16f816b242a4fb206ec1f309cd016e04d801380263cec7f58f2f0e56016c3a640c18e8603743ff82d1002600ec79d8feb1e5e1cac3a688e310fa4e549218287081a030411f89cb0b8a1ecc4c2834314c6065c5e040c1877e1acc4bd83db0a4a16c414088f30132030206ec2d1002600ec79d8feb1e5e3234395874d11c621f414393c501ba064c0b98333041e1ff2168c9d9070e22320a0c141070e24fa167d3eb15c21eb44a542cb83221acc10d803b1e763fac797872b0302143c2d0874d190a238c43e82cb078e026c3df42cb80760a1c32680c51919023e01d82a7011e0b1e0e58feb0ee23cba15bc17d24d102f634e86b901790abe0a585088553193496182f285430fac339429b8b4e3312148ccc907ee330a12ac82b0c9a0d1412a4287807a1a741438bc281bb00f40c8874d11d62274471887d11462394646882b11f6064c3a9840d05222eac2728bb301ba149c0164291868a31b4637848918d50a1e5168cdb0bd2333213ac71b0d2a236c328861510fe1542137c5bf012e269a134c5bf012e254212dc4750059095e00c8aee81fb026c1e386ab0b7e03b436582c7258e06bc1418287136203f418e933526fa12d210ec4770d5647dc24f87391aa605ec143870083f305f439c41e388ea106c3118d22826304c427d835a83a7236c4a0869483a34f0c96d82910059004e009838709e504c635592db0d120a3c09841cd805636ea058c753076222d2011c17d0b66498c4bf8022806300c405881cd03bd02c60588563003213b2088c6a5022102c601880b1002e13b487491d50dca04ac06288430461071612c892e81eb27fc2d48bdc816300c40e2801708ee02c45468a87081a15a49b188e31146213c30993f9085902c600b81c50e4e1d3c018807f085a02cc07a85a90d3a20ac2b681bf2526147c058933124c9071601884e5002e0714276807f07860a6c04980b3037e16a43d6810f04ae0d5c1158844838b005c01884771c0216c43a7825b00fe028c0e28385140e36145648ac503a229ea0e2c031002e028c03f81c50b4a307a0e2cb2f0d4a00c400b825b08ee38043a7871b11ba229c0e241d18b4a1a944aa41cd87ea005a0e2cc23165e4ff454c41c38e361a9411290c6832f0e7435d924705e5024e23b85b10d56147c97191db24ca075c0c584b101261784064418b8d561784277408388ce020a0b4d0f7123613ec89940dd8132108c48d40c588ee13142eb870f0745028e23b84fc8063051406284ed002a1a8c05180310cd619bc0cb80dd04520f0c11581df085a211423e8e0081bb00c438c89f703be10b406e807b128e497c46d81bf16ea132c43484af0165037601880190e9e1d4c0e880dd157a1b9492f40a3818a13b400a821b002e01fc1b38169014603d411586ad065649a414491d501fa133a0b4c0190ac6)) (q (ReplayFast.packedGroup 6 0x3f453641419b3e03f46ca413f960216944ef413d894601ac00a413b960216845754137a7c624da09ac56b03b504ce000822f0262302454a8b2b0616088418c90168263000408fc22f0f0e0c6402a9016822b043c29f41099c0a1bda081c74324be02bc23440ff8d4603fa043c3b70d4a021a04ac2790d720252064c3290192068a07fc41101b903f634e866d0e5e1aec14c88cd0daa09940e240f78e5e1cc457940f597e21a52017c6bd0ec20ebc01792c9012903be5f0871b106622d448192f71b7a3c3440140e5883a35ac6b4899b1ac903864f89265241a075c12e837881372804667405b89ee07d404d805a81bb1c6c87288db068a229443f81788183062c24340bd98f2027468040a98e6a1aec05440bb8686122466e40a98b8a234a04fc2b1083a104469a8e1318fd027619883db245102663a78d08811f040c67d408b96f24392043c74f0035014611280131046005200dc225002b1c6c0e940138d4a07ba005c6a5076e0a5a000c0010026002c3ad895b0ef200649408301077a0682009c00b061a000400580131e5e00ec7f585710b4200541ce8493011e006a00ac0010016004c7978feb0b4215c400a803b0926006c352864d00a2004200dc18514f50056000800b002600ec18682c680270454887838f0e8a338c00a400b810e447400580010026006c04582b30146255a045c00b010e004c00d8077223a000401d871b0116027c379874f09ee026405488dd114e02742b68b47251a4d0c66c840d21ed02765a2928d013a332a054c099036615b45a2809d19964a3445188cb14a23474666409d968a088435580a308ee333490e829081332b042b68ac281170064000803b0e9a238c451809d013200ec3a688e31146000404585a913c206549a1926f1455022e01d874d11c6228c0008b4527fa06549a18cc91996103430e891b21ee022c072913324e5027656089f713a62b443a792508117246c04592da8123069c05380ee803701dc88e83290032000401d81910e9a238c470887d1ae2221c048875f0d4a2d145a48b4716aa12242e2850f0036043c70e855506a6078409d898e812300ec3a688e311460004048803d013302645f3863f0c9a10341d78acb02d2446a04cc71b043608848748b39040a2782048c01913ee2764415864d13961d4c10d90e91579021e009800b000200ec79d81831e5e1cac0438091013200ec0008f2f0e5602443a688e3114608bc2498b2115162f9c31f8639190a103430986ab0d8e161441d831b01522f0a048c74d11c6228c1c38a4b14f61a949cb85f70a620952043cf3b0e5600ec00981830e9a238c43e8f2f00023fac2d084890122021c04cc6a51641021e01d80010026060c7978feb0b423cec395874d11c621f42448091272a1034451800b09262f9c043864d190a1d0c30e839d00221aac3ff813081230e1c1a2834314f6023e352864c810f4b0c4b28a190c9901460fc8090803700ec3c285c507960b1402840139c0a002e000803b0016004c00d911d1f7a005410d882700ee021c04786f31b0e20ec14540879f7a005410d88270e36021c379809f0e9e43943f880990ada1044659409994422d146588d2b1add023e3918be70c9a0ebc2188aca810f005410d85130c99006e005803b003501f635d939f0c92228426d8d71136608e200dcf3b039602747974013800200ec009911d00ee06444138015146a1d3410d864d033a238a009c03b058d002e2658013045e00060058001078647d41149201009e0ca4391811b17e601f401a801a80ef006408440358b6e161427b841b00ee021a010c6b3043e0b0410b401b803600ec0009201078647d4114807d17e6046c88e80210016086c027810f06521c8c2c2807700ca00644b793e5132e027c01a828a80ef1d0c05384a8806b4e944548883114222b46b8874f27ca006401a8275059e284c2a8916b1a4a266a00dc6ad003500860058001078647d41149201009e1bf2005c00b0d661ab4010400b80020f0c8fa8077059200645f9800b0c8e16c4239879f0db612c2005c001240204bc88e8a350016008203bc0012402046c88e83c323ea08a4027801917e601f403b86470b6203dc30484730f3e0f646b1859480fb046c02783290e4621ac33f40778036008600083c32402046c8fa8229009e0ca439186d10076000400c83c323ea086c900812f00421c9c087867f03222f9c3d88ade8043334467587711981006e00083c32402046c8fa8229009e1c02005c001240204bc08d83c323ea013c2748bf306521c8c68681910032447410d810f007611f426282cf00ee1932000c00b1ace0002005c01b00b2002a00dc00b0d620004152823f1e7600ec7f5856f0b8a23fc1e5808f00761cac3a688e1110e1d0c287923b00a210ac09d8176801701f479d872b000200ec2c280bb0d6616dc27b800b027e08fc3a7801b03063cbc3a6850f11c6238404c88a3110e02f46428021192a47ea05ec03b0b0a3ab439587430c3a038438a908d139e1dfc859401b884205842328245003502ee79d80010076072c04e808f854e3cba03ec03b1e761cac7f5856f0e9a238444388e310fa000403e808f05963cbc06080ed194e1222047c5bb0b0644a4548850d084e09140998557227101f601d8001058e023c009cdd700290006000830d0002004c02cc6b103ed001e36e80068027) (q (ReplayFast.packedGroup 6 0x1ac417586dd0fe5008e00985b50b0a00045178c030e9e1a7470281cb0b56008c00a882321cd008e000833e803700045178013045e1e1c5a980230b0a006c528804103960214567827304c209dc78b8f1313763aca00dcb530d4a28bc601823f0e9e006c352823f0e9e16d470780510b56072a011c0011a0a0414098401b999e044c2d4801a8027004c0008bc48027004c0008023159e0004111866d0cc609dc6828cfb10ba0dac0cc9347108e32140ee83db024208dc1178b5318f21b8413d9093038e3afa011c0130002020c040823f0e9e3fac035801300021c6c37f8023013a228443d81610446198c67d9247190a1a5c342840d1276026c66780bb11e1008e03580810782004c000800d02c219b433182e919f61aa43a1925f09a61ffc14788850bd6008a040c0130002020c0008de7047e1d3c7f5806b00261bfc3988081010e341463c83251bae026c667850f0ad624840e584f90db210341ae862911b1021e009866d02c1020611f86ff0e6200046f3874f00d6004c38d878716a61a941d581610cc609cc63c8cfb064a040c64286171c2609ec40b81c3114a22fc04d81291e7901ae009800101060204198823f0e9e00045178feb0b4a300c009871b0dfe022c0b0866319f6021c642869711b621fc153806b1201022e2e287310e9e169438d878716a61a9447c83cb159e19b41398d05038635bc13c81cb1c6a0e9a040c01300020204041c1610cc6359c67d40818002004c5178feb0dfe0cfc0408acf0cc60a9c67d40799ace3682009c001178a025400980790e7e44ac1f1885d0d623774056407980263fac04a8001047e1d3c03c83c7011632140478331016222b404e86ff0b6605f41d6808323b502c634b871b11424e948fd822306821034478893b027502766b880ec811f3fac0008de7190a185c34b8acf18f2088c6c386391052168c04d88a1021e072c3908d71115a0bdc28c886d011e1f5c905408b80f2004c0458331056d022e03c823f0e9e004c04a80011bce022c8878093039643f407f8cce81171bfc0008de700f208fc0098095159e31e4111808b0d46072c27c8477090d022e000898d13123fac2e287310e9e0254364871b0116333c04d856b0a1e23e4469933b12420df41e783d101b621ba045cfeb00260f1c04a81290116168c0e58477193e0302045c74f011501e60098feb0002300c51785a500f205d4043c331000228bc601823f248e48a4043912d2016233c00e80c51669021e91483cb0b4a1c6c37f8a150b8a23e435180c5039501e67f58001145e16946018175000228bc601823f0e9e004c7f58095067e01e409e86a30396020404986fe810331e405e8cce80f3000404a833f145e300c11f8feb00f21a8c0e587210a32027203cc5a50e9e0592009c001178a02540098079012a004c040800116a602c4642885d0d5206ec3cc873f0f1e1354442912b07c6021c2c88267024a04642d9847d0b1a463c439853b0ee606ba058c001159e02c463c408790ba1e6439f8086802702547f5808100022d4c3c38b7f047e0374006801301361aa43a786a523761a5448180ed0dfe44b45f88947261103b615e878481bb08fc7f5808100022d4c3c380dd190a1d642d080ed0dfe443c04d40eda74a228441a8d710c2e1a943c28c7904f620a43f683d1022e0ad206ec23f012a00045bf801301361d3c0008b530d4a1e1c34a8615020633ea009c23f1fd602040008b530f0e2dfc88781290dfe171407c87310b7a1d3c352871b2376004c02888f9111210342b483cb139e4972058d28d04f6228441a81072031021e354912b0f1e06ec1f182670b22463c0b3408180022d4c3c38b7f012a02040438079047d021e7f58a2f0b4a1a943a780870026045409e4081812a3fac0008a2f0b4a1e1c5bf8d87190a1aa45a986a5045e0f24058873f0f322174040878f037604f46e08587254102c600080951fd628bc2d28b530d4a1e1c5bf867d027a02c43b5867d0f0e439400a840d021e4a3a05ec325026902c60848583026e19f43c380b1042a217a058c015021e4a5204ec477109e27c470087110e12057204ac001178a04cc000809d0162037404d80dd071a3fac00080ed0682333c04a8801017a1b3405d4095800203b41a083311a0a0f1c11f817d24d20eb404a8c8481db0e340008d050d3a05841118d87190a02f43568289047e1d3c07a40dd9fd61c8488785bd02521bfc07680dd0b4621940e540ed800234141e38341159e20f47f5823f0f3e1cc42e28df7083e321206ec0011a0a1a7438d883d02d502c604e8133000205a404d8de71a0a1a740588d87190a1ab463c8ccf0ea6005434a90e7021e1854206841119f6072c94e8283036102c611180b10ea62aea058cde71a0a1a7410d822315d602c406e80ed0822072a0b4cdd7013903e62d18df1039502c638d8aeb15760ec4058876501ba232c416840d08222b744bc8c3f258d027609980011fd634146018a2f0b4a03e40b98169047e02740bacc85067e361a0b4c69d18061d3c0b441738002341434e89ad0002300c0b4c33f027903e67f58001145e1694682869d180604cc38d816902d60a9c07c416b877e3fac11f879f0e9e29bc45a81cb1196148c5e38305190a070435682890edd05a60008a2f180626b42d2869d02c2088c0b2c015022a43920b0c001159d05060a085a514ee) (ReplayFast.packedGroup 6 0xd6384888a805f06a4682401b84fe0a82007c0010092001e6798001800e00640078001023a1d0433f4001800e006c0009201023604ac010cbf300560182000c01b0e86003c00383290002008400f802f0f3a00d488d895b12da2f441bb820d02a6055c2a984f50bf100d6263802f805e007c88e87c50e86015401a895b12da083432a4035906600645f0821b223a0ca4391871b077a00d45ab89b711e2237445688a70356039402083550742247c7098b60808320cc38d88dd035643946c3809f172100d63bc876d0eee21043a185850a0a13fc27b90b70c0e12ac86f858d084621c2017c7430c3a00bc1a6895b0ca900be3a183290c3a0d443bb921d08f60cdc2e84021800e006c19480190e4643a402c92728037001c007804100ca00040038019001e00bc020802117c24804097811b04562fcc1e1821b223a0ca43918da1139a00d40288a391a024e944508d71115a006a010d201025e2fcc10d911d00320084071867d14720194028cda110b20142020c02f000e447400780190e46000400f8041069a04ac09780d1041a016c00a8805085216b428185850f3a01ac8f8860680d716143e6405b843610c43e28da100aa0c642bd8e81109e01464db90e50d2a18549e94041800e0064007832906a2010400084c70029008e10380228083001c19483510eda1ddc8ea802f223a003c00c80010082014402d80c300de44d423690c880b7006488e91d506520d440208777057e016c384868a80b70ca48ad80c880a300040038019001e447401791d506520d44020877706322b3c5498b8280831de43bb867d0f8a086c10391c9119e176c01180530e1e184c3848da10af6150c34a80e1136d00be0078007003200048fa90e924e61ddc3b68779078600bc00a8041018601445b4850302a61c7a028c241004501063bc876d00de440c5b4402f800e49cc08d91f50ef243a488e800f00821c2c01786371c2e11ec068828d0ba100be003802f0faa49cc08d84e923ea1ddc194868f0432111444086c0805f001c3ea9273023613a401791f4808349cc08d91f50eee1f548748329003201041bb837b02964534267404189d200be3bb85da802b368400a40238f3a092c17c806e802b015418c8022801f001c00c8723001e48041e191f5045608a400a810117e6053c940875b0cfe110449e8edf2505006e4e48d08802b001c00783c323ea08a41159201011a016c003800f078647d410d9201021e00641948001223a2fcc09784a3002a038c6808d8719f600bc68440158946086c33e8a3900361a8c2728cbe801f001c88e8051002a01ac3a1800f0436210403d8041077a47544ad812b12d1010600084a30f8a001c00c871b0cfa040c0208b5310661d9463c881d06da384a03dc01500a201ac0078743166d003e0008007223a1f1400c871b23ea43a428e807b0cfa01045a984a310662b3c3b28c7904e609b4007406b80a2016e0008acf0cc633ea028c007003201ac00f805125021d6c33f82070012256c06883bd01010146035801f04360004003911d0f8a005402884a31b0e016c02083bd12da082492f8d0080830004020405b800e4474000806b00a2128c10d87c50032016c8ea810f16a61a9404c801a80b71f14251805a80a3086c88e80190652442409783510ef2014403cc10d00f90146178867d0f8a0142035c007003243a40968007223a000428e84a324e6046c087801921d219f43ea87c5002a0ca43918acf16a61a94110801b1b0e1d0c04881a71a02034420180b480b719f4028cb530d4a1f4a020c1031a0100560038001002a053c03c804107862fcc8fa8521111e19fa020d2810eb60c040a787450652006439180550632256c3bb83bd22a602bc8af8041048a2bf42af80d11c5e1f52020c88b0081005600a8007223a001c0289201078647d41158229011a001c00c80011a12341456780fd19f50146003801906521c8c00087c50af6014410d884100b61d0c035834d009e04bc9e780a70946361c04185930d223402041cd870cfa439468092db0f4101ae000857b00a2016c3a1821b0f8a001c00c832923aa19f403590bf00fa01140408bd103b207ec0b785830caa128c4854081848e0dbc8a3407d82b608c2035c0070652475400080550632014402d874304060ddc90691c9015e012c7998f57207e417c7e28393031e287202dc05104360c6400080550af61f1400380191d021f4c09f814114210146003801906521c8c874927300a2016608d87d501220182028c00723ea1ddc93990e9000200640288705226604bc18c8055223241dc34d87c5094601641e593091fda0a7c109868b172e2e443d480ee80a30004003801921d247d43bb831900aa31e402880af00b3495c5674051a0be40fc1c98fc5241a45e4020c68b0047251483c401b8e361a5446d86f90c2a21fc6b089e70a69004e3568b64800f004c1288001178a004c0008007254e341408280010026001c9538d050d3a08fc3a7801b220a333c01181cb0b4e104407f807d06820d0c67d863f0ba622a437f88830a1e03c2011c3c70b0a16e402d401b8002004c953811e800f004c00d8059000e005600083aa800f004c2c2801b000228bc601823f0e9e008c66785a901fe072c2db86b3002a34143ce800716d100562d481130e9e000434e833f0029008e00d8001047e004c0118d050f3a)))) (q (q (ReplayFast.packedGroup 6 0x1b0c67e865b00eb113c59340578066002423f8139004630ac19d805700da0e2a02bc82f10621f6c3fa814300ae07aa037c4bf097a1ecc614403d801200f2035c9b910b61eb4417838a809f3f5c12f8eba809b40c412f8ee8809700cc0cf90e923aa013c02592a30529012e8ea90e9009e00cc0cf800900964a8c00b404b959e30a4253815508fd00ce0048023109a0f9c02490e9005200cc01ec45504e6098481340398e9e1aec35c8a29199233dc38e84e90fde07445a6804d197100ce024802307ce0cac32b80f300622b3a014c3bd05ea001a013c2fb27b1002601c8b7500461bec030819f05fa009c10393fb225e0024320905d1dd2423c06a8033078608ac9528845002e2c5c0148b1f0cf61afc4a4840120f6485c8404033804600e45ba86fb00c2067c17e8027225e41748218a7b05463cdc02591c8804f008c01c8b750df601840cf82fd16da2fb4037807f00d63ba4019917b05f20074013802b04222e4c1e182cd2186440c01e9188806700cc821820120ba3c84113824e80d71bec5f6802300722dd4030819f05fa01ac7908075049202e453d83c305aa1f7446f835680eb00740158b93078629ea035d17b05f203a400e802b062e0f0c5c9403996ea008c37d8061033e01ac897917b05f201bc00e8027005608441358b9307860b3486183170ff6440c01e80e9007101be37d802301e62fb480d803101ad01b601880f280d701ac036806f04da0994839406f80124054139901e80db3b841398eee80d709c4135827720e644bc80f406187ce44c4874403da28643a40c3400d801a01b41ac80170135003601e806b0d5601d4037829d001a1f7c12b806d00c20e0c04d407580d601bc14e803d001a01b4035895f0c0a11dc3558763079a0c8c34685c104f2234441b926680db0004036406f80d6026c03785a100e70004059406fa1de00f4000809b002e27bc9e183a4801b07e4006406d8886306a035cbcd053632d2030cbb70b422eea02fc74f0e360a1202dc01524bd016600080f2800f0cac00340578b8a3924602405387e20da2028c00109d9012600086fa8083098413b8ecc8077034c03940358002008e00c86fa803700040184015802a1abc27c826f279d00569e7804f009615049e7804b009e0114104827905264bcc0579051002a02e4063849b0ed61db43ce84490dc224c40b8886d003615a42be8e5b10ea2e0c07981bf047a00940118aba804b077c0a287030165006e00a93cf009e4bcc10482930f3a012c22490510936031c022805308c2006c5b1855b0f05006e9e7804500a600543b5804f0eda21b4498817125e608243ce9051093643ec0578279170608bc88e835110d2006c54b8a071575006e01180f303be158c0a280b30822006a011c75305c643f442f850b0eca20fc1cc839b064e218a010d02d04be3b9a00dd09720fa1dfc84c4015a5e6414435486de801f030c05b831c800f0fb417d819e800300046b380068003001c00780010cd219fc940802b23ea43a45f98019004100060038745001e000488e86690cfe1d6c015820f24e62fcc18c80151b422d2c02f829e800f003c003801b223a00643918023021e04ac0978049098e140c2c2880500da16b40af8b688047003c003801b00320ca48ea835306a24804011824700120204101814b0216496a011c74306ee008685d8e1a8037003c00c800f0036046c09580070042003c00d812f021e4474003832900020c6401a80490b0a008c5e881550075008e007811b000e04ac075401b801e0064007832924020d4c420911d0002001c3a18023003600944b4858506320114563803b80c2129a012c00f223a008c00d832906a20d4c003824700120abc282827c8037000490091d5017e28ec5898cf3007626a44ab801a8047003c900832906a6001c1a8877900f1001e007911d000d006e03b882a800f003c00c80410046001c900810f00ca0122003c023001e00640008025021e001c01d801a806b2c2c01d8034809300045898cf3007633d466a87ad198d0096000800f1696282c011804100320ca48ea835306a202fc3bb876d0ef20094679803b00ee0aac5138cc70b5220ac02b86a7014632da011c041001e006419491090a3a04bc1a892010eee1db43bc80250b02008c8cd80a117d201d42818706804b21040008b4b017e28ec679803b144e338467a8cd50b4a15bc2e280250f4e015c35384db148a32da020c00f003200046d080412402043c09780070037289c67a8cd50036331a020c00f1b420064000831900b20144020810f025600d48e48b8302c601aa020c051043600045a583191b4200648ea80bf0092016c2c2804100d71154030c2ab19e501065788b0b15c615b405f8da113b62c345858ae3161203dc2d4804080b7000400c91d5017e0124028801f239200240298585071101261718a0b00323684589804900ee06444ab882a80a300045a583191b4200648fa92730faa1db40878051006a495c984829f014a447c27f403595e2276c5868b0b15c6006e2d487ac802b47d43bb927321d20c646d0801906521c8c000856902ae068c01a837b05da006c1e5930922ee1a2c14f801517122e044648b8480a349cc087800114160064589805112ae036202cc4cb001d01466c88da31b6218046bd8dad12d621ea024cd911b4636c46bd8dad0af602a2020c6a109e1) (ReplayFast.packedGroup 6 0x3b4c007838500020052001c01900223b4c00783850002000c00ac15523aa0f9c06b9032800700640088ed3001e0e1400080531ef60f9c1de832b23aa43a41058bff0256046c0b18003005a219c0a690390a9a3372009c57d173610fc71280a68023003c1c280071a0a19b402c400d801a00ec01a8b831d7a001c00783850096000418c8bc501be035a006cb831d7a003c1c2804b000200845e2400780920064391800f070a000400685850a061e740098ccf00220ef419591d521d229a42d688c50ef622dc095804116d22ffc00a8d0102be164400384248027131c2194011801e0e140248019001a16143ce80110002035c1f392a70b5a01945b481e114a2003c1c28cf316a6088402b850f0a5228bc0008cbf00c6104449a80851e32043c79a801f1082011c0a3401183920036007838519e61c6c02480191a121ccc3a78723000233a42658ccf001a0f140938bed0cae347c539821b06420cbc06b801119f6048c11d86150cc63d340098cdd0afa40c4297852d0c75004e28785c50b9100463868713117a10fc21c80571bfa07fa006c049001e0e1467484cb001a333c00c8d090e6633cc0008a2f004a31e48ea90e914d2043c095811b002233ec0538b9b00ae143c2e2856b179e45a2008c32b077a28bc00c8d090e9e198c0098b530292038c680869700210096024800f070a33a4265800d199e006468487330e9e33cc1e683b5004a33742be851f005233ec331801300862d4c65f85b10126340434b895480531c6c4a389af1a02170478d4025879a0c9c38d87330a1e17143c2856b007a07c2010c01907ce2134014400f801e0084000801700d630840938bed000a008c07d83a50456002a010c04b000201445d2401b87860c6200ac2c3279d004e1dd806e802327cc45788b31176241c509400b82f613a40094005800a0064028400580a20044000804d0e4e00c40058723078a347c5f6865700e60f9c389870d065e00542b4806d0e9615c40658c6f000a006c481910d0b8226bc2ae8123086e0fe41d28dfd00422a0a00dc0010062195c1908bed0436005c451880f0c7e1d8434986a3072a0e5c033827902e2433c03a8658802b005402b801100e600340268727000a006c02e8a550d3a49ea00dc0010062195c00b86a9128e009427c81e304d221da00ac011000201cc018865717da003402680170a1e0014299888311d64d8c0ef8a55127208ac02d4005800200c432b832d065e005c206841100ce1aac00284f904ad002e00580118002375c018400b80360a74017805100161c9c000801100e6015c027801717da347c32b850f0436016c19080150702077c3ae400b80160132017c00100ee004602e866b001600c400686a5053a01343a78727002220ac01783c51a3e195c5f68127063201cc1f380cb03d2086c9e28bfb0f6d00be7f58849121d004602e866b002e00c414e83b7076600bc008894312a61dc40fc8bb480ef005c018829d128e00541d98051005f347c5038792802b002c02680170d5200c4352829d005e2fb40ef801504361d3c00b800d01e900be005804d0e9e00347f5890f037215c46ef400b80f201dc00c8001005e00c403d890f221e244403e856f14ca168c005407d800200c400c807700f200bc03d8df1121d01ee2d08571001501e603b80190002005c017807903720fd4000807b006101e600c802f000200c403b807900f729943b88dd7121d01e60008031003237c4006890f0e5200bc0008031002e01dc2b8874d11c61bc403c402f8002005c00c86610cd606e4408802e800b16fc3558005096a025c12d4079803207e45d3407780323faa00dc189003501d63b5876d126101be30a8663022101b600090b480d7000403640678002051202ec0010859015e00081be809f000403f404d8002158a025c00116d9010e38d806680831e7415d403d8b92240c316922a80770104775825f206500ce27081508047049c5f683c503ea16e447e8088801f00046144009819a033c7f04003824e00cc011804b001e0bf400180431dd1000e01980090046012c00782fd2062017401e905d05ca03540018fe715322b4449289d308fe0d94097920d15823f1c2d481b700761ed43dd87bd10b61fdc41081eb0622171c26f8908807b003c0198009009a054c01e404d80d200cc00480230096003c17e903106763f9c026807f02da48348c4404da2ce243480d829d05de2672001c0d505ca054c8ff8f9300063f1a021c0330012055401ec47f1531003e02580330012008c007804d007a013c0a9847f024e039c0188c28807b0024019800f009a012c011812703c2129c055803d1da209ac802916702da3c8c906818d1f7500f6129835f04be303476292f31db60e4c75c920d02d9003e0198009001e40c4130908c801f057c00780571ff5003e021803d024e046c019800902aa11fc0258c0d04c209b480292f320460e4c7dd8187001e430c1148c2910ae005a02bc0330012055423f8043007a049c502806f00ae03340f280db183e2c9c7a184f713a1015e02580330012055423f8c0d004630ac1e883cf025e306c093813912c22574087833b00ea3eac03584c900ad01d625d806b1f5501be0aa800900ea036c0378faa80eb01d4852406f809600cc004815508fe30340118c2b07a20f3c0978c1b024e04e44b0895d021e0cec035806f00ae)) (q (ReplayFast.packedGroup 4 0xd4030819f000e003c1c28011049a005694e80139a0a342406b8c7916a641146804011809200040018b75006a01840cf800f070a081c1a980d70006081c0088049078600d40008061001a001c007838500aa26aa008c04907860f1401a8001000601840068b75001e0e143d5815516a601c41b0892b001a00040018b75207a0994804400d8092000c0038001225e45ec00e802b00362e4a004ccbf00be2d4a001c007001e000c130825906be0024006831920bd0036003800304c2094c007835f001200341b18259000200445c18f8902aa004c116801923aa0f9a009c00304c20964007836300223e24003825306be00240068b83008a08ec1c2800103fa004c67d4011800e002418c400da4ae214480e82fb07d10026007800306be094c13080070012495c42880272039002614e800f00060d8c1af825904c2012c000800d05720b045c1905f1f123ccc0ac815500123d5c01b92cd1f890036024800f00060d8c12c8261000200641e1800d004229cc5c181551f1100361e18019001e000c1af8261000e0e14029803b02aa0d44388909108b221a44a24003800601a4006400380920044003800f070a000400c8003002a014c1f381d50c6a0cac8ea90e92052195c81d821b023604ac09780191a0a342402a803914d6159200ac0190022) (q (ReplayFast.packedGroup 3 0xc4002802300a1001e07d822b001621da001c049000600040088123002a090c00387110c3e03441a84007801e0e1401a80111a121ccc000800316ea0124030819f0cfa001c6828123001a004c96d92a5001233cc65f82350a160154517871b0cda00cc0118ce88027086c0cf80d71a1234146808cf30cda45aa006c00f070a00d400880151a12001c682800301720004024812316ea01840cf800d06ae2fb40958a2f001200fc0094009a5b64a940048cf2802b012400180010fce3b8c12440118002000c5ba8049006a01840cf8723000e003c1c2877707860044389870d002a4932008c04907861ddc000800316ea) (ReplayFast.packedGroup 0 0xc567805900120004002801700620f1c0288657024e001c1ab40098002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34287 : (runProg 6 (evenMask 217) (s34287,get4 s34287 0) p34287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h96 h100 h109 h114 h116 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7490,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4950 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z5410 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z6106,Z2489,Z2489⟩⟩,⟨⟨Z247,Z3712,Z7778,Z247⟩,⟨Z1051,(R Z5064 u84 84),Z1051,Z1051⟩,⟨Z1924,Z5542,Z1924,Z1924⟩,⟨Z2743,(R Z6527 u116 116),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z422 65),Z3881,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R (R Z5176 u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2072,(R (R (R Z5648 u32 32) u96 96) u124 124),Z2072,Z2072⟩,⟨(R u121 Z2949 121),Z6919,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4454 u32 32) u96 96),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u28 Z1396 28),(R Z5298 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u76 Z2281 76),Z5808,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3232 u64 64),Z7233,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,Z7567,(R u65 Z25 65)⟩,⟨Z877,(R (R Z4981 u32 32) u96 96),Z877,Z877⟩,⟨(R u100 Z1749 100),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2548 121),Z6170,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3775,(R Z7825 u116 116),(R Z296 u69 69)⟩,⟨Z1078,(R Z5095 u84 84),Z1078,Z1078⟩,⟨Z1960,(R (R Z5575 u114 114) u124 124),Z1960,Z1960⟩,⟨(R u62 Z2787 62),(R Z6670 u119 119),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z473,(R Z4126 u84 84),Z473,Z473⟩,⟨Z1235,(R (R Z5195 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z5736 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6965,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z680,(R Z4566 u114 114),Z680,Z680⟩,⟨Z1485,(R Z5321 u114 114),Z1485,Z1485⟩,⟨(R u62 Z2360 62),(R Z5854 u114 114),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3318,(R Z7276 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,Z7655,(R u65 Z62 65)⟩,⟨Z954,Z5011,Z954,Z954⟩,⟨Z1805,Z5469,Z1805,Z1805⟩,⟨Z2613,Z6322,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),Z3808,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R (R (R Z5117 u32 32) u84 84) u96 96),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R (R Z5607 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2840,Z6795,Z2840,Z2840⟩⟩,⟨⟨(R Z517 u12 12),Z4249,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1299 28),(R Z5233 u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2186,Z5757,Z2186,Z2186⟩,⟨(R u121 Z3058 121),Z7031,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4687 u114 114) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1536 126),(R (R Z5348 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z5899,Z2401,Z2401⟩,⟨Z3372,Z7337,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3668,Z7713,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z979 28),(R Z5040 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5501 u124 124),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2668,Z6390,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z362 71),Z3858,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5150 u84 84),Z1129,Z1129⟩,⟨Z2044,(R (R (R Z5632 u32 32) u96 96) u114 114),Z2044,Z2044⟩,⟨(R (R Z2927 u116 116) u119 119),Z6835,(R (R Z2927 u116 116) u119 119),(R (R Z2927 u116 116) u119 119)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4319 u32 32) u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1347 28),(R Z5266 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2238,(R Z5781 u124 124),Z2238,Z2238⟩,⟨(R u62 Z3192 62),(R Z7186 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z758,(R (R Z4924 u32 32) u96 96),Z758,Z758⟩,⟨Z1597,Z5381,Z1597,Z1597⟩,⟨(R u109 Z2440 109),Z6046,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3428,(R Z7442 u116 116),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3519,Z7503,(R u1 Z10 1)⟩,⟨(R u65 Z843 65),Z4956,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5415 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2502,Z6118,Z2502,Z2502⟩⟩,⟨⟨Z270,Z3718,(R Z7789 u116 116),Z270⟩,⟨Z1058,(R (R Z5071 u84 84) u124 124),Z1058,Z1058⟩,⟨Z1935,Z5548,Z1935,Z1935⟩,⟨(R (R Z2766 u119 119) u125 125),(R Z6594 u116 116),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z3885,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1189,(R (R Z5180 u84 84) u114 114),Z1189,Z1189⟩,⟨Z2076,(R (R (R Z5652 u32 32) u96 96) u124 124),Z2076,Z2076⟩,⟨(R u121 Z2955 121),(R Z6930 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z652,(R (R (R Z4461 u32 32) u96 96) u124 124),Z652,Z652⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R Z5302 u114 114),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u109 Z2325 109),(R Z5814 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3244,(R Z7246 u116 116),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R Z7586 u116 116),(R u65 Z32 65)⟩,⟨Z895,(R (R Z4986 u32 32) u96 96),Z895,Z895⟩,⟨(R Z1763 u114 114),(R (R (R Z5441 u32 32) u96 96) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2561,Z6202,Z2561,Z2561⟩⟩,⟨⟨(R u7 Z305 7),Z3782,(R (R Z7832 u116 116) u119 119),(R u7 Z305 7)⟩,⟨Z1084,(R (R Z5100 u84 84) u124 124),Z1084,Z1084⟩,⟨Z1968,(R Z5582 u124 124),Z1968,Z1968⟩,⟨(R u126 Z2800 126),(R Z6686 u119 119),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4170 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1265 121),Z5204,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,(R (R Z5741 u114 114) u124 124),Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z6977,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z699,(R Z4582 u124 124),Z699,Z699⟩,⟨(R Z1496 u125 125),Z5330,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2367 62),(R (R Z5858 u114 114) u124 124),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3326,(R Z7286 u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R Z7671 u116 116),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),Z5017,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1846 100),Z5474,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2632,Z6338,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3826,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1114,(R (R (R Z5122 u32 32) u84 84) u96 96),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z6806,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4262 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1319,(R (R Z5240 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2190,Z5769,Z2190,Z2190⟩,⟨(R u28 Z3081 28),Z7079,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z725 7),Z4710,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1547 u96 96),Z5363,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2423 u45 45),Z5974,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3382,(R Z7368 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z7718,Z141⟩,⟨Z983,(R Z5046 u114 114),Z983,Z983⟩,⟨(R Z1893 u45 45),(R (R Z5510 u32 32) u96 96),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2675,Z6402,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z366 71),Z3862,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5154 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u36 36),(R (R (R Z5636 u32 32) u96 96) u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2933 57),Z6852,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4411,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1360,(R Z5271 u114 114),Z1360,Z1360⟩,⟨Z2242,(R Z5786 u124 124),Z2242,Z2242⟩,⟨(R u126 Z3201 126),Z7193,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4932,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1602 u96 96),(R Z5397 u114 114),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2446,Z6066,Z2446,Z2446⟩,⟨Z3445,(R Z7459 u116 116),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,Z7513,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z4966 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5421,Z1729,Z1729⟩,⟨Z2506,Z6142,Z2506,Z2506⟩⟩,⟨⟨Z288,Z3753,(R (R Z7796 u116 116) u119 119),Z288⟩,⟨Z1067,(R Z5083 u84 84),Z1067,Z1067⟩,⟨Z1945,(R Z5557 u124 124),Z1945,Z1945⟩,⟨(R (R Z2771 u119 119) u125 125),Z6618,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z447,Z4086,Z447,Z447⟩,⟨(R Z1207 u32 32),(R (R Z5185 u84 84) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2091 57),Z5713,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),(R Z6944 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,(R (R Z4467 u32 32) u96 96),Z663,Z663⟩,⟨Z1458,(R Z5308 u124 124),Z1458,Z1458⟩,⟨(R u109 Z2336 109),(R (R Z5841 u114 114) u124 124),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R (R Z3259 u119 119) u125 125),Z7260,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3583,Z7601,(R u1 Z37 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4990 u32 32) u96 96),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1790 u36 36),Z5457,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2572,Z6262,Z2572,Z2572⟩⟩,⟨⟨(R u7 Z315 7),Z3787,(R Z7845 u119 119),(R u7 Z315 7)⟩,⟨Z1098,(R Z5108 u84 84),Z1098,Z1098⟩,⟨Z1974,(R (R Z5598 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u126 Z2813 126),(R (R Z6710 u116 116) u119 119),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z483,Z4211,Z483,Z483⟩,⟨(R u121 Z1274 121),Z5211,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2154,(R Z5745 u124 124),Z2154,Z2154⟩,⟨(R u57 Z3030 57),Z6986,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z703,(R Z4651 u114 114),Z703,Z703⟩,⟨(R u62 Z1507 62),Z5337,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z5862 u114 114) u124 124),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3337,Z7298,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7676 u116 116),(R u65 Z70 65)⟩,⟨Z971,Z5022,Z971,Z971⟩,⟨(R u100 Z1853 100),Z5480,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2659,Z6354,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z338 7),Z3830,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1119,(R (R (R Z5126 u32 32) u84 84) u96 96),Z1119,Z1119⟩,⟨(R u71 Z2012 71),(R (R Z5616 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2897,Z6814,Z2897,Z2897⟩⟩,⟨⟨Z545,Z4286,Z545,Z545⟩,⟨(R Z1337 u92 92),(R (R Z5244 u32 32) u96 96),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2207,Z5773,Z2207,Z2207⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7112,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4906 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1569,(R Z5371 u124 124),Z1569,Z1569⟩,⟨(R u109 Z2431 109),Z6010,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3388,(R (R Z7397 u116 116) u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3690,(R Z7726 u119 119),(R (R Z165 u12 12) u36 36)⟩,⟨(R u28 Z987 28),(R Z5052 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1900,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1900,Z1900⟩,⟨Z2684,Z6434,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z370 71),Z3873,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R (R Z5159 u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2061 100),(R (R (R Z5640 u32 32) u96 96) u114 114),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2941 57),(R (R Z6883 u116 116) u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z599,(R (R Z4434 u32 32) u96 96),Z599,Z599⟩,⟨Z1385,Z5276,Z1385,Z1385⟩,⟨Z2254,Z5799,Z2254,Z2254⟩,⟨(R u126 Z3205 126),(R Z7200 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z791 76),Z4937,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1663 1),(R Z5401 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6079,Z2459,Z2459⟩,⟨Z3458,Z7470,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z7533,(R u65 Z19 65)⟩,⟨Z859,Z4974,Z859,Z859⟩,⟨(R Z1735 u36 36),(R (R Z5432 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2518 57),Z6154,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z292,Z3759,(R (R Z7817 u116 116) u119 119),Z292⟩,⟨(R Z1074 u69 69),(R (R (R Z5089 u32 32) u84 84) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1953,(R Z5570 u124 124),Z1953,Z1953⟩,⟨(R u62 Z2780 62),(R Z6650 u119 119),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u76 Z467 76),Z4106,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5189 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5720,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6950,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z676,(R Z4547 u124 124),Z676,Z676⟩,⟨Z1471,(R (R Z5314 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5848 u124 124),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R u126 Z3292 126),Z7268,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R Z7630 u116 116),(R u1 Z41 1)⟩,⟨Z921,Z5007,Z921,Z921⟩,⟨(R u100 Z1794 100),Z5464,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2582,Z6294,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z321 71),Z3801,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R Z5112 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2827,Z6775,Z2827,Z2827⟩⟩,⟨⟨Z491,Z4233,Z491,Z491⟩,⟨(R u121 Z1280 121),(R (R Z5222 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2161,(R Z5750 u124 124),Z2161,Z2161⟩,⟨(R u57 Z3034 57),(R Z7025 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4679 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1519 62),(R (R Z5343 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2390 126),(R Z5869 u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,Z7326,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,Z7698,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z975 28),Z5028,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z1862 100),(R Z5495 u114 114),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2663 u116 116),Z6378,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3839,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1125,(R Z5143 u84 84),Z1125,Z1125⟩,⟨(R Z2024 u119 119),(R (R Z5621 u32 32) u96 96),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2920,Z6823,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z577 76),(R Z4306 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1341,(R Z5262 u114 114),Z1341,Z1341⟩,⟨Z2222,(R (R Z5777 u114 114) u124 124),Z2222,Z2222⟩,⟨(R u62 Z3183 62),Z7164,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4914 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,Z5377,Z1591,Z1591⟩,⟨Z2435,(R Z6026 u119 119),Z2435,Z2435⟩,⟨Z3417,Z7428,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3696,(R (R Z7732 u116 116) u119 119),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5058 u84 84),Z1023,Z1023⟩,⟨(R u109 Z1908 109),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2720,Z6462,Z2720,Z2720⟩⟩,⟨⟨(R u1 Z398 1),Z3877,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5164 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2068 100),(R (R Z5644 u32 32) u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2945 57),Z6903,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,(R (R (R Z4446 u32 32) u96 96) u114 114),Z631,Z631⟩,⟨(R Z1390 u92 92),(R Z5283 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2273 100),(R Z5804 u114 114),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3209 126),Z7223,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z802 76),Z4945,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1689 65),(R Z5405 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2475 u64 64),(R Z6094 u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3489,(R Z7482 u119 119),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7495,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4952,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5412,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2490,Z6110,Z2490,Z2490⟩⟩,⟨⟨Z265,Z3713,(R Z7780 u116 116),Z265⟩,⟨Z1053,(R Z5066 u84 84),Z1053,Z1053⟩,⟨Z1925,Z5544,Z1925,Z1925⟩,⟨Z2744,Z6570,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z424 65),Z3882,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1177 u119 119),(R Z5177 u84 84),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u100 Z2073 100),(R (R Z5649 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2951 121),Z6920,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4455 u32 32) u96 96),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1398 28),(R Z5299 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z5809 u124 124),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R Z3233 u64 64),(R Z7236 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3563,Z7574,(R u65 Z26 65)⟩,⟨Z879,(R (R Z4982 u32 32) u96 96),Z879,Z879⟩,⟨(R u100 Z1751 100),(R (R Z5438 u32 32) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2550 121),Z6174,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3776,(R Z7826 u119 119),(R Z297 u69 69)⟩,⟨Z1079,(R (R Z5096 u84 84) u114 114),Z1079,Z1079⟩,⟨Z1963,(R Z5576 u114 114),Z1963,Z1963⟩,⟨(R u62 Z2789 62),Z6674,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z476,(R (R (R Z4138 u32 32) u84 84) u96 96),Z476,Z476⟩,⟨(R u57 Z1239 57),Z5198,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z5738 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6967,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z683,Z4574,Z683,Z683⟩,⟨Z1487,Z5323,Z1487,Z1487⟩,⟨(R u62 Z2362 62),(R (R Z5855 u114 114) u124 124),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3319,Z7279,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,Z7656,(R u65 Z63 65)⟩,⟨Z956,Z5014,Z956,Z956⟩,⟨Z1808,Z5470,Z1808,Z1808⟩,⟨Z2619,Z6326,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z330 71),Z3809,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1109,(R (R (R Z5118 u32 32) u84 84) u96 96),Z1109,Z1109⟩,⟨(R u7 Z1992 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,Z6800,Z2842,Z2842⟩⟩,⟨⟨(R Z518 u12 12),Z4251,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1300 28),(R (R Z5236 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2187,Z5758,Z2187,Z2187⟩,⟨(R u121 Z3059 121),(R Z7032 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4690 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1544 126),(R (R Z5349 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2406,Z5958,Z2406,Z2406⟩,⟨Z3373,Z7348,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,Z7714,(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R Z5043 u114 114),Z980,Z980⟩,⟨(R (R u100 Z1869 100) u116 116),Z5503,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2670,(R Z6394 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z363 71),Z3859,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R (R Z5151 u84 84) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2046,(R (R Z5633 u32 32) u96 96),Z2046,Z2046⟩,⟨(R Z2928 u119 119),(R Z6837 u116 116),(R Z2928 u119 119),(R Z2928 u119 119)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4370 u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1349 28),Z5267,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2239,Z5783,Z2239,Z2239⟩,⟨(R u62 Z3193 62),(R Z7187 u119 119),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z762,Z4926,Z762,Z762⟩,⟨Z1598,Z5383,Z1598,Z1598⟩,⟨(R u109 Z2441 109),Z6050,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3430,(R Z7443 u119 119),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,Z7506,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4959,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5417 u124 124),Z1706,Z1706⟩,⟨Z2503,Z6122,Z2503,Z2503⟩⟩,⟨⟨Z284,Z3719,(R Z7790 u119 119),Z284⟩,⟨Z1060,(R (R (R Z5075 u32 32) u84 84) u96 96),Z1060,Z1060⟩,⟨Z1936,(R Z5549 u124 124),Z1936,Z1936⟩,⟨(R (R Z2767 u119 119) u125 125),Z6602,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4055,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1195,(R (R (R Z5181 u84 84) u114 114) u124 124),Z1195,Z1195⟩,⟨Z2080,Z5710,Z2080,Z2080⟩,⟨(R u121 Z2956 121),(R Z6931 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z653,(R (R (R Z4462 u32 32) u96 96) u124 124),Z653,Z653⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z5304,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨(R u109 Z2330 109),(R Z5838 u114 114),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3247,(R Z7247 u119 119),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,(R Z7587 u119 119),(R u65 Z33 65)⟩,⟨Z907,(R (R Z4987 u32 32) u96 96),Z907,Z907⟩,⟨Z1765,(R (R Z5442 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2563,(R Z6226 u116 116),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z306 7),Z3783,Z7837,(R u7 Z306 7)⟩,⟨Z1087,(R (R (R Z5102 u32 32) u84 84) u96 96),Z1087,Z1087⟩,⟨Z1971,Z5583,Z1971,Z1971⟩,⟨(R u126 Z2806 126),Z6690,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4195,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1268 121),(R Z5206 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2138,(R Z5742 u114 114),Z2138,Z2138⟩,⟨(R u57 Z3021 57),Z6979,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z700,Z4594,Z700,Z700⟩,⟨(R Z1497 u125 125),Z5333,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2368 62),(R Z5859 u114 114),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3328,(R Z7288 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,Z7673,(R u65 Z67 65)⟩,⟨(R Z966 u84 84),Z5018,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1848 100),(R Z5475 u114 114),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2634,(R Z6342 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z335 7),Z3827,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1115,(R (R (R Z5123 u32 32) u84 84) u96 96),Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R (R Z5613 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2884,Z6807,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4263 u32 32) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1322,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1322,Z1322⟩,⟨Z2194,Z5770,Z2194,Z2194⟩,⟨(R u28 Z3091 28),Z7089,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z733 71),Z4711,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,Z5366,Z1553,Z1553⟩,⟨(R u109 Z2428 109),Z5978,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3384,(R Z7381 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3677,Z7723,(R Z162 u12 12)⟩,⟨(R u28 Z984 28),Z5047,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1894,(R (R Z5511 u32 32) u96 96),Z1894,Z1894⟩,⟨Z2677,Z6418,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z367 71),Z3863,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R (R Z5155 u84 84) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2057 100),(R (R Z5637 u32 32) u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2938 57),(R Z6854 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4427 u32 32) u96 96),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1378,Z5272,Z1378,Z1378⟩,⟨Z2243,(R Z5788 u124 124),Z2243,Z2243⟩,⟨(R u126 Z3202 126),Z7194,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4933,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1603 u96 96),Z5398,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2452,Z6070,Z2452,Z2452⟩,⟨Z3451,Z7463,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,Z7516,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z4969,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1730,Z5424,Z1730,Z1730⟩,⟨Z2507,Z6146,Z2507,Z2507⟩⟩,⟨⟨Z289,Z3754,Z7809,Z289⟩,⟨(R Z1070 u69 69),(R Z5085 u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1948,Z5558,Z1948,Z1948⟩,⟨Z2772,(R Z6622 u116 116),Z2772,Z2772⟩⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,⟨Z1212,(R Z5186 u84 84),Z1212,Z1212⟩,⟨(R u57 Z2093 57),Z5714,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),Z6946,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z664,(R Z4531 u114 114),Z664,Z664⟩,⟨Z1461,Z5309,Z1461,Z1461⟩,⟨(R u109 Z2339 109),(R Z5842 u114 114),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R Z3260 u125 125),Z7261,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R Z7603 u116 116),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u114 114),Z5002,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1791,(R Z5458 u114 114),Z1791,Z1791⟩,⟨Z2576,Z6274,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z317 7),Z3789,(R (R Z7851 u116 116) u119 119),(R u7 Z317 7)⟩,⟨Z1100,(R (R Z5109 u84 84) u114 114),Z1100,Z1100⟩,⟨Z1975,(R (R Z5599 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u126 Z2818 126),Z6717,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z484,Z4215,Z484,Z484⟩,⟨(R u121 Z1276 121),Z5212,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,Z5747,Z2157,Z2157⟩,⟨(R u57 Z3031 57),(R Z6990 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z704,Z4658,Z704,Z704⟩,⟨(R u62 Z1509 62),(R Z5338 u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z5864 u124 124),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3341,(R Z7305 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R Z7683 u116 116),(R u65 Z71 65)⟩,⟨(R u28 Z972 28),Z5024,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1855 100),(R Z5488 u114 114),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2660 u116 116) u119 119),Z6366,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z339 7),Z3833,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,(R Z5138 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R (R Z5618 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2899 u64 64),(R Z6816 u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4290 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1338 u92 92),(R (R (R Z5245 u32 32) u96 96) u124 124),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2210,(R Z5774 u114 114),Z2210,Z2210⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7119,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1572,Z5373,Z1572,Z1572⟩,⟨Z2432,Z6014,Z2432,Z2432⟩,⟨Z3390,Z7405,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3691,(R Z7728 u116 116),(R (R Z166 u12 12) u36 36)⟩,⟨(R u28 Z988 28),Z5053,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u109 Z1902 109),(R (R Z5516 u32 32) u96 96),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2687 u36 36),(R Z6442 u116 116),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5160 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2062 100),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2942 57),Z6888,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4435 u32 32) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1387,Z5278,Z1387,Z1387⟩,⟨Z2269,(R Z5800 u124 124),Z2269,Z2269⟩,⟨(R u126 Z3206 126),(R Z7201 u119 119),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4939 u32 32) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1666 1),Z5402,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z6082,Z2461,Z2461⟩,⟨Z3469,(R Z7472 u116 116),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,Z7535,(R u65 Z21 65)⟩,⟨Z864,Z4975,Z864,Z864⟩,⟨(R u100 Z1739 100),(R (R Z5433 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2522 57),Z6158,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z293,Z3760,Z7819,Z293⟩,⟨(R Z1075 u69 69),(R Z5091 u84 84),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1954,(R Z5572 u114 114),Z1954,Z1954⟩,⟨(R u62 Z2781 62),Z6654,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z469 76),Z4107,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1231 u84 84),(R (R Z5190 u84 84) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2117 121),(R Z5723 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6953,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z677,Z4554,Z677,Z677⟩,⟨Z1472,Z5316,Z1472,Z1472⟩,⟨(R (R u109 Z2346 109) u125 125),Z5849,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u126 Z3293 126),(R Z7270 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,(R (R Z7632 u116 116) u119 119),(R u1 Z42 1)⟩,⟨Z926,Z5008,Z926,Z926⟩,⟨(R u100 Z1796 100),Z5466,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2584,Z6298,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z322 71),Z3803,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1104,(R (R Z5113 u84 84) u124 124),Z1104,Z1104⟩,⟨(R u7 Z1984 7),(R (R Z5604 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2830,Z6789,Z2830,Z2830⟩⟩,⟨⟨Z493,Z4239,Z493,Z493⟩,⟨Z1288,(R Z5229 u114 114),Z1288,Z1288⟩,⟨Z2162,(R Z5752 u124 124),Z2162,Z2162⟩,⟨(R u121 Z3055 121),(R Z7026 u119 119),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4682 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1520 62),(R (R Z5345 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2391 126),Z5870,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3355,Z7328,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,Z7700,(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,(R Z5036 u114 114),Z976,Z976⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5496 u114 114),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R Z2664 u116 116) u119 119),Z6379,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z343 7),Z3840,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1126,(R Z5145 u84 84),Z1126,Z1126⟩,⟨Z2030,(R (R Z5622 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2924,Z6825,Z2924,Z2924⟩⟩,⟨⟨(R u76 Z579 76),Z4310,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1342 28),Z5263,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2233,(R Z5778 u114 114),Z2233,Z2233⟩,⟨(R u62 Z3189 62),(R Z7166 u119 119),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4915 u84 84) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1592,Z5378,Z1592,Z1592⟩,⟨Z2437,Z6030,Z2437,Z2437⟩,⟨Z3422,Z7437,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3707,Z7772,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R (R (R Z5060 u32 32) u84 84) u96 96),Z1032,Z1032⟩,⟨(R u109 Z1911 109),(R (R Z5520 u32 32) u96 96),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2735,Z6470,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),Z3878,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R (R Z5172 u84 84) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2069 100),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2946 57),Z6905,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1391 u92 92),Z5294,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u76 Z2275 76),(R (R Z5805 u114 114) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7225 u116 116),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R Z808 u96 96),(R Z4946 u114 114),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1692 65),(R (R Z5406 u114 114) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2477 u64 64),(R Z6095 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3491,(R Z7484 u116 116),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z7497,(R u1 Z6 1)⟩,⟨(R u1 Z828 1),(R (R Z4953 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1701 65),(R Z5413 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2500,Z6111,Z2500,Z2500⟩⟩,⟨⟨Z267,Z3715,Z7783,Z267⟩,⟨Z1054,(R (R Z5067 u84 84) u114 114),Z1054,Z1054⟩,⟨Z1926,(R Z5545 u114 114),Z1926,Z1926⟩,⟨Z2755,Z6582,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z427 65),Z3883,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R (R Z5178 u84 84) u114 114),Z1182,Z1182⟩,⟨(R u100 Z2074 100),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2952 121),Z6925,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4458 u32 32) u96 96),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 Z1403 28),(R Z5300 u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5810,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R Z3234 u64 64),Z7241,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,Z7582,(R u65 Z27 65)⟩,⟨Z882,(R (R Z4984 u32 32) u96 96),Z882,Z882⟩,⟨(R u100 Z1753 100),(R (R Z5439 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2551 121),Z6178,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3778,(R Z7828 u116 116),(R Z298 u69 69)⟩,⟨Z1081,(R Z5097 u84 84),Z1081,Z1081⟩,⟨Z1965,(R Z5579 u124 124),Z1965,Z1965⟩,⟨(R u62 Z2790 62),Z6678,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1242 57),Z5199,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5739 u114 114),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3018,Z6974,Z3018,Z3018⟩⟩,⟨⟨Z689,Z4575,Z689,Z689⟩,⟨Z1490,(R Z5325 u124 124),Z1490,Z1490⟩,⟨(R u62 Z2364 62),(R Z5856 u114 114),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3323,(R Z7281 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3611,(R Z7659 u119 119),(R u65 Z64 65)⟩,⟨Z958,(R Z5015 u114 114),Z958,Z958⟩,⟨Z1817,(R Z5471 u124 124),Z1817,Z1817⟩,⟨Z2620,Z6330,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z331 71),Z3823,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1110,(R (R (R Z5120 u32 32) u84 84) u96 96),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R (R Z5610 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,Z6802,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z520 76),Z4254,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u28 Z1302 28),(R (R Z5237 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2188,(R Z5759 u124 124),Z2188,Z2188⟩,⟨(R u121 Z3060 121),(R (R Z7036 u116 116) u119 119),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4691 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1545 126),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2407,Z5962,Z2407,Z2407⟩,⟨Z3375,(R Z7351 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3671,(R Z7716 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z981 28),(R Z5044 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5506 u124 124),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2671,(R Z6395 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z364 71),Z3860,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z5152 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u36 36),(R (R Z5634 u32 32) u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2929 u116 116) u119 119),(R Z6838 u119 119),(R (R Z2929 u116 116) u119 119),(R (R Z2929 u116 116) u119 119)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4371 u32 32) u96 96),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1350 28),Z5268,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2240,(R Z5784 u124 124),Z2240,Z2240⟩,⟨(R (R u62 Z3194 62) u64 64),Z7190,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z773,Z4927,Z773,Z773⟩,⟨(R Z1600 u96 96),Z5386,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u109 Z2443 109),Z6054,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3441,Z7454,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3522,Z7509,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z4960 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R (R Z5418 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2504,Z6134,Z2504,Z2504⟩⟩,⟨⟨Z286,Z3722,(R Z7792 u116 116),Z286⟩,⟨Z1062,(R Z5078 u84 84),Z1062,Z1062⟩,⟨Z1937,Z5550,Z1937,Z1937⟩,⟨(R (R Z2769 u119 119) u125 125),Z6610,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨Z436,(R (R Z4070 u32 32) u96 96),Z436,Z436⟩,⟨Z1205,(R (R Z5182 u84 84) u114 114),Z1205,Z1205⟩,⟨Z2083,(R Z5711 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z6934,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z654,(R (R (R Z4463 u32 32) u96 96) u124 124),Z654,Z654⟩,⟨Z1447,(R Z5305 u124 124),Z1447,Z1447⟩,⟨(R u109 Z2332 109),(R Z5839 u114 114),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3256,Z7258,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3570,Z7597,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z911 u84 84),(R (R Z4988 u32 32) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1787 u36 36),Z5454,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2566,Z6234,Z2566,Z2566⟩⟩,⟨⟨(R u7 Z308 7),Z3784,(R Z7839 u119 119),(R u7 Z308 7)⟩,⟨Z1088,(R Z5104 u84 84),Z1088,Z1088⟩,⟨Z1972,(R Z5584 u124 124),Z1972,Z1972⟩,⟨(R u126 Z2807 126),(R Z6694 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4199,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1270 121),Z5207,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,Z5743,Z2140,Z2140⟩,⟨(R u57 Z3022 57),(R Z6980 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z701,(R Z4614 u124 124),Z701,Z701⟩,⟨(R Z1498 u125 125),(R Z5334 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z5860 u114 114) u124 124),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3333,(R Z7289 u119 119),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,Z7674,(R u65 Z68 65)⟩,⟨(R Z967 u84 84),(R Z5019 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1849 100),Z5476,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2635,(R Z6346 u119 119),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z336 7),Z3828,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1116,(R (R (R Z5124 u32 32) u84 84) u96 96),Z1116,Z1116⟩,⟨(R u71 Z2007 71),(R (R Z5614 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,Z6809,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z526 76),Z4274,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1331,(R (R Z5242 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2196,Z5771,Z2196,Z2196⟩,⟨(R Z3092 u64 64),Z7098,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4715 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1566,(R Z5367 u114 114),Z1566,Z1566⟩,⟨(R u109 Z2429 109),Z5998,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3385,(R Z7390 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3679,Z7724,(R (R Z163 u12 12) u36 36)⟩,⟨(R u28 Z985 28),(R Z5049 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1897 u45 45),(R (R Z5512 u32 32) u96 96),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2679,Z6422,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z368 71),Z3866,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5156 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R (R (R Z5638 u32 32) u96 96) u114 114),Z2058,Z2058⟩,⟨(R u57 Z2939 57),Z6874,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z4430 u32 32) u96 96),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1381,Z5273,Z1381,Z1381⟩,⟨Z2245,(R Z5796 u114 114),Z2245,Z2245⟩,⟨(R u126 Z3203 126),Z7195,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4935 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1604 u96 96),Z5399,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2454,Z6074,Z2454,Z2454⟩,⟨Z3454,Z7464,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,Z7518,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4972,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1731,(R Z5425 u114 114),Z1731,Z1731⟩,⟨(R u57 Z2509 57),Z6150,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z290,Z3755,Z7812,Z290⟩,⟨(R Z1072 u69 69),(R (R Z5086 u84 84) u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1949,(R Z5566 u114 114),Z1949,Z1949⟩,⟨(R u62 Z2774 62),(R Z6626 u119 119),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4098 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1224,(R Z5187 u84 84),Z1224,Z1224⟩,⟨(R u57 Z2099 57),(R Z5715 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6947,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z669,Z4539,Z669,Z669⟩,⟨Z1469,(R Z5310 u124 124),Z1469,Z1469⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5845 u124 124),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7263 u116 116),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7623,(R u1 Z39 1)⟩,⟨(R Z915 u114 114),Z5005,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u100 Z1792 100),Z5459,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2579,Z6278,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z319 71),Z3795,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1101,(R Z5110 u84 84),Z1101,Z1101⟩,⟨Z1976,(R (R Z5601 u32 32) u96 96),Z1976,Z1976⟩,⟨(R Z2821 u114 114),Z6727,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z485,Z4227,Z485,Z485⟩,⟨(R u121 Z1277 121),(R Z5216 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2159,(R Z5748 u124 124),Z2159,Z2159⟩,⟨(R u57 Z3032 57),Z7001,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z705,Z4659,Z705,Z705⟩,⟨(R u62 Z1510 62),(R (R Z5341 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2386 126),(R Z5866 u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z7308,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3647,(R Z7684 u119 119),Z87⟩,⟨Z973,Z5025,Z973,Z973⟩,⟨(R u100 Z1857 100),(R Z5492 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2661 u116 116) u119 119),Z6370,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z340 7),Z3835,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1123,(R Z5139 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2900 u64 64),(R Z6817 u119 119),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4298,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1339,(R (R Z5246 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2212,(R Z5775 u114 114),Z2212,Z2212⟩,⟨(R u62 Z3181 62),Z7123,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4910 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1574 u32 32),Z5375,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2433,Z6018,Z2433,Z2433⟩,⟨Z3413,Z7417,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3692,(R Z7729 u119 119),(R u100 (R u76 Z182 76) 100)⟩,⟨Z989,(R Z5054 u124 124),Z989,Z989⟩,⟨Z1903,(R (R Z5517 u32 32) u96 96),Z1903,Z1903⟩,⟨(R Z2691 u36 36),(R Z6443 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5162 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2064,(R (R (R Z5642 u32 32) u96 96) u114 114),Z2064,Z2064⟩,⟨(R u57 Z2943 57),Z6889,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z628,(R (R Z4442 u32 32) u96 96),Z628,Z628⟩,⟨(R Z1388 u92 92),(R Z5279 u114 114),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2270 100),(R Z5802 u114 114),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3207 126),Z7203,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z797 76),Z4941,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1672 1),(R Z5403 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z6086,Z2463,Z2463⟩,⟨Z3471,Z7475,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R Z7537 u116 116),(R u65 Z22 65)⟩,⟨Z873,(R Z4977 u124 124),Z873,Z873⟩,⟨(R u100 Z1740 100),(R (R Z5434 u32 32) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2544 121),Z6159,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3762,(R Z7821 u116 116),(R Z294 u69 69)⟩,⟨Z1076,(R Z5092 u84 84),Z1076,Z1076⟩,⟨Z1956,(R Z5573 u114 114),Z1956,Z1956⟩,⟨(R u62 Z2783 62),Z6662,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4111,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5191 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),(R Z5732 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6957 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z678,Z4562,Z678,Z678⟩,⟨Z1476,Z5317,Z1476,Z1476⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5850 u124 124),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R u126 Z3304 126),Z7273,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z7634,(R u1 Z43 1)⟩,⟨Z938,Z5009,Z938,Z938⟩,⟨(R u100 Z1797 100),(R Z5467 u114 114),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2585,Z6302,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z327 71),Z3805,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R Z5114 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1986 7),(R (R Z5605 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,Z6793,Z2836,Z2836⟩⟩,⟨⟨(R Z514 u12 12),Z4243,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1290 28),Z5230,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2183,(R Z5755 u114 114),Z2183,Z2183⟩,⟨(R u121 Z3056 121),Z7027,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4683 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1533 126),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2393 126),(R Z5871 u124 124),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3357,Z7332,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,Z7701,(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z5037,Z977,Z977⟩,⟨(R u100 Z1866 100),(R (R Z5497 u114 114) u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2665 u119 119),Z6382,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u7 Z344 7),Z3841,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1127,(R (R Z5146 u84 84) u124 124),Z1127,Z1127⟩,⟨Z2033,(R (R (R Z5623 u32 32) u96 96) u124 124),Z2033,Z2033⟩,⟨(R (R Z2925 u116 116) u119 119),Z6830,(R (R Z2925 u116 116) u119 119),(R (R Z2925 u116 116) u119 119)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4317 u32 32) u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1344 28),Z5264,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2236,Z5779,Z2236,Z2236⟩,⟨(R u62 Z3190 62),Z7173,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4916 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1594,Z5379,Z1594,Z1594⟩,⟨(R u109 Z2438 109),Z6038,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3425,Z7439,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3708,(R Z7774 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5062 u84 84),Z1044,Z1044⟩,⟨(R u109 Z1914 109),Z5538,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2740,Z6474,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z418 65),Z3879,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5173 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2070,(R (R Z5646 u32 32) u96 96),Z2070,Z2070⟩,⟨(R u57 Z2947 57),Z6906,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4450 u32 32) u96 96),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1392 u92 92),(R Z5296 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5806 u114 114),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3211,Z7227,Z3211,Z3211⟩⟩,⟨⟨Z811,Z4948,Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5407 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2480 u64 64),(R Z6098 u119 119),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3493,(R Z7485 u119 119),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R Z7499 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z4955,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5414,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2501,Z6114,Z2501,Z2501⟩⟩,⟨⟨Z268,Z3716,Z7787,Z268⟩,⟨Z1056,(R Z5069 u84 84),Z1056,Z1056⟩,⟨Z1931,Z5547,Z1931,Z1931⟩,⟨Z2764,Z6586,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z428 65),Z3884,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1186,(R (R Z5179 u84 84) u114 114),Z1186,Z1186⟩,⟨(R u100 Z2075 100),(R (R Z5651 u32 32) u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2953 121),Z6926,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4459 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 Z1409 28),(R (R Z5301 u114 114) u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u109 Z2323 109),(R Z5812 u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),Z7243,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7584,(R u65 Z31 65)⟩,⟨Z885,(R (R (R Z4985 u32 32) u96 96) u114 114),Z885,Z885⟩,⟨Z1756,(R (R Z5440 u32 32) u96 96),Z1756,Z1756⟩,⟨(R Z2556 u114 114),Z6198,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 Z302 7),Z3780,(R Z7829 u119 119),(R u7 Z302 7)⟩,⟨Z1082,(R Z5098 u84 84),Z1082,Z1082⟩,⟨Z1966,Z5581,Z1966,Z1966⟩,⟨(R u62 Z2792 62),(R Z6682 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4167 u84 84) u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1248 57),(R Z5202 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5740 u114 114),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3019 57),Z6976,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z692,Z4579,Z692,Z692⟩,⟨(R Z1495 u125 125),(R (R Z5327 u32 32) u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2365 62),(R Z5857 u114 114),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3325,(R Z7285 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z7669,(R u65 Z65 65)⟩,⟨Z961,Z5016,Z961,Z961⟩,⟨(R u100 Z1845 100),Z5472,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2623,Z6334,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),Z3824,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1112,(R (R (R (R Z5121 u32 32) u84 84) u96 96) u114 114),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R (R (R Z5611 u32 32) u96 96) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2850,(R Z6804 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4261 u32 32) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1313,(R (R Z5238 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2189,(R Z5768 u114 114),Z2189,Z2189⟩,⟨(R Z3069 u124 124),Z7077,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨(R u7 Z723 7),Z4694,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1546 126),(R (R Z5351 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2409,Z5970,Z2409,Z2409⟩,⟨Z3378,Z7366,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3674,(R Z7717 u119 119),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R Z5045 u114 114) u124 124),Z982,Z982⟩,⟨Z1871,(R Z5508 u124 124),Z1871,Z1871⟩,⟨Z2673,(R Z6398 u119 119),Z2673,Z2673⟩⟩,⟨⟨(R u71 Z365 71),Z3861,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5153 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u36 36),(R (R Z5635 u32 32) u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2930 u116 116),Z6848,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4399 u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1353,Z5270,Z1353,Z1353⟩,⟨Z2241,Z5785,Z2241,Z2241⟩,⟨(R u126 Z3200 126),Z7191,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z4931 u114 114),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1601 u96 96),(R Z5388 u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2444,Z6055,Z2444,Z2444⟩,⟨Z3443,Z7457,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,(R Z7510 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4964 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1717,Z5420,Z1717,Z1717⟩,⟨Z2505,Z6138,Z2505,Z2505⟩⟩,⟨⟨Z287,Z3752,(R Z7793 u119 119),Z287⟩,⟨Z1064,(R (R Z5082 u84 84) u114 114),Z1064,Z1064⟩,⟨Z1942,Z5552,Z1942,Z1942⟩,⟨(R Z2770 u125 125),Z6614,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z440,Z4082,Z440,Z440⟩,⟨(R Z1206 u32 32),(R Z5184 u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2086 57),Z5712,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),Z6942,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,(R (R Z4466 u32 32) u96 96),Z657,Z657⟩,⟨Z1449,Z5307,Z1449,Z1449⟩,⟨(R u109 Z2334 109),(R Z5840 u114 114),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R (R Z3258 u119 119) u125 125),Z7259,(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3581,Z7599,(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u114 114),(R (R (R Z4989 u32 32) u96 96) u124 124),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R Z1788 u36 36),Z5455,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2570,Z6238,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z310 7),Z3786,(R Z7844 u116 116),(R u7 Z310 7)⟩,⟨Z1093,(R Z5105 u84 84),Z1093,Z1093⟩,⟨Z1973,(R Z5586 u124 124),Z1973,Z1973⟩,⟨(R u126 Z2812 126),(R Z6702 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4203 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1271 121),(R (R Z5209 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z5744,Z2151,Z2151⟩,⟨(R u57 Z3029 57),Z6983,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z702,(R Z4650 u114 114),Z702,Z702⟩,⟨Z1500,Z5336,Z1500,Z1500⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5861 u114 114),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3335,(R (R Z7292 u116 116) u119 119),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7675,(R u65 Z69 65)⟩,⟨(R Z968 u84 84),Z5020,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1851 100),(R Z5479 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2655,Z6350,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),Z3829,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,Z6812,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z529 76),Z4278,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1336 u92 92),(R (R Z5243 u32 32) u96 96),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2198,(R Z5772 u124 124),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7101,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4718,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1568,Z5369,Z1568,Z1568⟩,⟨(R u109 Z2430 109),Z6002,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3386,(R Z7393 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3689,(R Z7725 u116 116),(R Z164 u36 36)⟩,⟨Z986,Z5051,Z986,Z986⟩,⟨(R u109 Z1899 109),(R (R Z5514 u32 32) u96 96),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2681,Z6426,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z369 71),Z3868,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5158 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2059,(R (R (R Z5639 u32 32) u96 96) u114 114),Z2059,Z2059⟩,⟨(R u57 Z2940 57),(R Z6879 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z4431 u32 32) u96 96),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1384,(R Z5275 u124 124),Z1384,Z1384⟩,⟨Z2248,Z5798,Z2248,Z2248⟩,⟨(R u126 Z3204 126),Z7198,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z788,Z4936,Z788,Z788⟩,⟨Z1659,Z5400,Z1659,Z1659⟩,⟨Z2455,Z6078,Z2455,Z2455⟩,⟨Z3456,Z7465,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R Z7520 u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z4973 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1734 u36 36),(R Z5429 u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2512 57),Z6151,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z291,Z3756,(R Z7815 u116 116),Z291⟩,⟨(R Z1073 u69 69),(R Z5088 u84 84),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1952,Z5568,Z1952,Z1952⟩,⟨(R u62 Z2777 62),(R Z6646 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4099 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5188 u84 84) u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2112 121),Z5716,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2965,Z6948,Z2965,Z2965⟩⟩,⟨⟨Z675,Z4543,Z675,Z675⟩,⟨Z1470,(R Z5312 u124 124),Z1470,Z1470⟩,⟨(R (R u109 Z2344 109) u125 125),Z5847,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z7264 u119 119),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R Z7628 u116 116),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z5006 u114 114),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u100 Z1793 100),(R Z5462 u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2581,(R Z6286 u116 116),Z2581,Z2581⟩⟩,⟨⟨(R u71 Z320 71),Z3799,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1102,(R Z5111 u84 84),Z1102,Z1102⟩,⟨Z1977,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1977,Z1977⟩,⟨Z2826,Z6767,Z2826,Z2826⟩⟩,⟨⟨Z486,(R Z4231 u114 114),Z486,Z486⟩,⟨(R u121 Z1279 121),Z5218,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2160,Z5749,Z2160,Z2160⟩,⟨(R u57 Z3033 57),Z7005,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4678 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1518 62),(R (R Z5342 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2388 126),(R Z5868 u124 124),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,Z7314,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z7697,Z88⟩,⟨Z974,(R Z5027 u124 124),Z974,Z974⟩,⟨(R u100 Z1859 100),(R Z5494 u114 114),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2662 u116 116) u119 119),Z6374,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z341 7),Z3837,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1124,(R Z5141 u84 84),Z1124,Z1124⟩,⟨(R u71 Z2021 71),(R (R Z5620 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2904 u64 64),Z6818,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4302,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1340 u92 92),Z5258,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2213,(R Z5776 u114 114),Z2213,Z2213⟩,⟨(R u62 Z3182 62),(R Z7126 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4911 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1590,(R Z5376 u114 114),Z1590,Z1590⟩,⟨Z2434,(R Z6022 u116 116),Z2434,Z2434⟩,⟨Z3415,Z7419,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3694,(R Z7730 u116 116),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u28 Z990 28),(R Z5056 u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u109 Z1905 109),(R (R Z5518 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2719,(R Z6446 u119 119),Z2719,Z2719⟩⟩,⟨⟨(R u1 Z392 1),Z3876,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R (R Z5163 u84 84) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2067 100),(R (R Z5643 u32 32) u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2944 57),Z6902,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4443 u32 32) u96 96),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1389 u92 92),Z5281,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u76 Z2272 76),(R Z5803 u114 114),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3208 126),Z7204,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z799,Z4942,Z799,Z799⟩,⟨(R u1 Z1677 1),(R Z5404 u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2472,Z6090,Z2472,Z2472⟩,⟨Z3472,(R Z7481 u116 116),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R Z7562 u116 116),(R u65 Z23 65)⟩,⟨Z875,(R (R Z4980 u32 32) u96 96),Z875,Z875⟩,⟨Z1743,(R (R Z5436 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z6166 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3763,(R Z7822 u119 119),(R Z295 u69 69)⟩,⟨Z1077,(R Z5093 u84 84),Z1077,Z1077⟩,⟨Z1957,(R Z5574 u114 114),Z1957,Z1957⟩,⟨(R u62 Z2786 62),(R Z6666 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z472,(R Z4123 u84 84),Z472,Z472⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5192 u84 84) u124 124),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5734,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6960,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z679,Z4563,Z679,Z679⟩,⟨Z1484,Z5318,Z1484,Z1484⟩,⟨Z2348,(R Z5852 u124 124),Z2348,Z2348⟩,⟨(R (R Z3315 u96 96) u124 124),Z7274,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R Z7641 u116 116),(R u1 Z45 1)⟩,⟨Z940,(R Z5010 u124 124),Z940,Z940⟩,⟨(R u100 Z1799 100),Z5468,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2586,Z6318,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z328 71),Z3806,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1107,(R (R (R Z5116 u32 32) u84 84) u96 96),Z1107,Z1107⟩,⟨(R u7 Z1987 7),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2839,Z6794,Z2839,Z2839⟩⟩,⟨⟨(R Z515 u12 12),(R Z4247 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1293,Z5231,Z1293,Z1293⟩,⟨Z2185,Z5756,Z2185,Z2185⟩,⟨(R u121 Z3057 121),(R Z7029 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4685 u114 114) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1535 126),(R (R Z5347 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2394 126),(R Z5872 u124 124),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3359,Z7336,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R Z7703 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z978 28),Z5038,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5498 u114 114),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2667,Z6386,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z361 71),Z3854,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1128,(R Z5148 u84 84),Z1128,Z1128⟩,⟨Z2038,(R (R Z5624 u32 32) u96 96),Z2038,Z2038⟩,⟨(R (R Z2926 u116 116) u119 119),Z6833,(R (R Z2926 u116 116) u119 119),(R (R Z2926 u116 116) u119 119)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4318 u32 32) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1346 28),Z5265,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2237,Z5780,Z2237,Z2237⟩,⟨(R u62 Z3191 62),Z7179,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z754,(R (R Z4919 u84 84) u124 124),Z754,Z754⟩,⟨Z1595,(R Z5380 u124 124),Z1595,Z1595⟩,⟨(R u109 Z2439 109),Z6042,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3427,Z7440,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3710,Z7777,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z5063 u84 84),Z1046,Z1046⟩,⟨(R Z1920 u69 69),(R Z5540 u124 124),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2741,Z6478,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z421 65),Z3880,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z5174 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R (R Z5647 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u57 Z2948 57),(R Z6916 u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z637,(R (R Z4451 u32 32) u96 96),Z637,Z637⟩,⟨Z1393,Z5297,Z1393,Z1393⟩,⟨(R u100 Z2279 100),Z5807,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3231,Z7229,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z814 1),Z4949,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5408,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z6102,Z2487,Z2487⟩,⟨Z3495,(R (R Z7488 u116 116) u119 119),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34287 ok34287)
